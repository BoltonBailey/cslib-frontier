/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Interactive.AuxZK
import CslibFrontier.Crypto.Computational.Commitment
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.EfficientSimulators

/-!
# Tests for auxiliary-input zero knowledge and product composition of interactive reductions

This test module exercises `CslibFrontier.Computability.Interactive.AuxZK`:

1. **Auxiliary-input zero knowledge** (`PerfectHVZK`, `AuxHVZK`, `PerfectAuxHVZK`,
   `Reduction.UnboundedAuxZK`, `EfficientAuxHVZK`, `ComputationalHVZK`, `ComputationalAuxHVZK`):
   * Positive instances on `sendWitness (fun x w => w = x)`, `Sumcheck.round`, and Naor's PRG bit
     commitment reduction over a randomized CRS `setup` (`computationalHVZK_naorCommitReduction`),
     including statistical malicious-verifier zero knowledge (`Reduction.UnboundedAuxZK`, unbounded
     simulator and verifier) and its specialization to `AuxHVZK` via
     `Reduction.UnboundedAuxZK.auxHVZK`, lifting from `HVZK` / `PerfectHVZK` / `EfficientHVZK` /
     `ComputationalHVZK`, and the statistical-to-computational bridges.
   * Separations showing `sendWitnessDL` satisfies `0`-error `Reduction.UnboundedAuxZK` via an
     unbounded discrete-logarithm simulator while failing `EfficientAuxHVZK` under the
     discrete-logarithm assumption (`not_efficientAuxHVZK_sendWitnessDL`), and witness-sending
     reductions fail `AuxHVZK`, `ComputationalHVZK`, and `ComputationalAuxHVZK` across deterministic
     and arbitrary randomized `setup` distributions (`not_auxHVZK_sendWitness_twoWitness`,
     `not_computationalHVZK_sendWitness_setup`, `not_computationalAuxHVZK_sendWitness_setup`).
2. **Product (AND) and disjunctive (OR) relations and product composition** (`relProd`, `relDisj`,
   `Verifier.seqProd`, `Reduction.seqProd`):
   * Completeness (`Reduction.Complete.seqProd_zero`), soundness (`Verifier.Sound.seqProd`),
     straight-line knowledge soundness (`Verifier.KnowledgeSound.seqProd`), and `HVZK` /
     `PerfectHVZK` / `AuxHVZK` / `PerfectAuxHVZK` preservation (`Reduction.HVZK.seqProd`,
     `Reduction.PerfectHVZK.seqProd`, `Reduction.AuxHVZK.seqProd`,
     `Reduction.PerfectAuxHVZK.seqProd`) on concrete product reductions (`sendWitness` products and
     two-instance `Sumcheck.round` products).
-/

namespace CslibFrontierTests.InteractiveReduction

open Cslib Cslib.Interactive Spec Probability Turing.MultiTapeTM Crypto
open CslibFrontierTests.InteractiveKnowledgeSound
open CslibFrontierTests.UnboundedSimulators
open CslibFrontierTests.EfficientSimulators
open scoped ENNReal NNReal

/-! ### Part 1: Auxiliary-input zero knowledge and malicious-verifier ZK -/

/-- The equality relation `w = x` on bit words. -/
abbrev eqRel (x w : List Bool) : Prop := w = x

/-- `sendWitness eqRel` is perfectly HVZK: on valid `(x, w)` with `w = x`, the honest transcript is
deterministically `(x, ())`. -/
theorem perfectHVZK_sendWitness_eqRel :
    (sendWitness eqRel).PerfectHVZK eqRel (fun x => pure (x, ())) := by
  intro x w hxw
  rw [Reduction.honestTranscript, sendWitness_transcript, hxw, ProbComp.eval_pure]

/-- Lifting `perfectHVZK_sendWitness_eqRel` yields `PerfectAuxHVZK` for any auxiliary input type
`Aux`. -/
example {Aux : Type} :
    (sendWitness eqRel).PerfectAuxHVZK eqRel (fun x (_ : Aux) => pure (x, ())) :=
  perfectHVZK_sendWitness_eqRel.perfectAuxHVZK

/-- Lifting `perfectHVZK_sendWitness_eqRel` yields `0`-error `AuxHVZK` for any auxiliary input type
`Aux`. -/
example {Aux : Type} :
    (sendWitness eqRel).AuxHVZK eqRel (fun x (_ : Aux) => pure (x, ())) (fun _ _ => 0) :=
  perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK

/-- Malicious-verifier simulator for `sendWitness eqRel`: run `Vstar x z` in the plain model and
feed the statement `x` as the prover's message. -/
noncomputable def simMaliciousSendWitness {Aux View : Type}
    (Vstar : List Bool → Aux →
      ProbOracleComp OracleSpec.empty
        (VerifierStrategy (ProbOracleComp OracleSpec.empty) (witnessSpec (List Bool)) View))
    (x : List Bool) (z : Aux) : ProbComp View :=
  closeProgram do
    let v ← Vstar x z
    let v' ← v x
    v'

/-- `sendWitness eqRel` satisfies statistical malicious-verifier auxiliary-input zero knowledge
(`Reduction.UnboundedAuxZK`, unbounded simulator and verifier) with error `0`. -/
theorem unboundedAuxZK_sendWitness_eqRel {Aux View : Type} :
    (sendWitness eqRel).UnboundedAuxZK eqRel
      (simMaliciousSendWitness (Aux := Aux) (View := View)) (fun _ _ => 0) := by
  intro Vstar x w z hxw
  rw [simMaliciousSendWitness, eval_closeProgram, Reduction.viewOf, hxw]
  have heq :
      (plainLaw do
        let p ← (sendWitness eqRel).prover x x
        let v ← Vstar x z
        let r ← runAgainst (witnessSpec (List Bool)) p v
        return r.2.2) =
      (plainLaw do
        let v ← Vstar x z
        let v' ← v x
        v') := by
    simp [sendWitness, runAgainst, plainLaw_bind]
  rw [heq]
  exact CloseTo.refl _

/-- Specializing `unboundedAuxZK_sendWitness_eqRel` via `Reduction.UnboundedAuxZK.auxHVZK`
recovers `AuxHVZK` against the honest verifier. -/
example {Aux : Type} :
    (sendWitness eqRel).AuxHVZK eqRel
      (simMaliciousSendWitness
        (fun _ (_ : Aux) =>
          pure (honestVerifierStrategy (witnessSpec (List Bool))
            (sendWitness eqRel).verifier.samplers)))
      (fun _ _ => 0) :=
  (unboundedAuxZK_sendWitness_eqRel (Aux := Aux)).auxHVZK

/-- **Negative test for `AuxHVZK`**: `sendWitness (fun _ _ => True)` reveals the witness bit, so no
auxiliary-input simulator can be `ε`-close to both honest transcripts when `2 * ε () z₀ < 1`. -/
theorem not_auxHVZK_sendWitness_twoWitness {Aux : Type} (z₀ : Aux)
    (Sim : Unit → Aux → ProbComp (Transcript (witnessSpec Bool)))
    {ε : Unit → Aux → ℝ≥0∞} (hε : 2 * ε () z₀ < 1) :
    ¬ (sendWitness fun (_ : Unit) (_ : Bool) => True).AuxHVZK (fun _ _ => True) Sim ε :=
  fun h => not_sendWitness_hvzk (fun x => Sim x z₀) hε (h.hvzk z₀ fun _ => le_rfl)

/-! ### Efficient and computational auxiliary-input HVZK -/

/-- `sendWitness eqRel` is efficiently HVZK with zero simulation and realization error. -/
theorem efficientHVZK_sendWitness_eqRel :
    Reduction.EfficientHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding (fun _ x => pure (x, ())) (fun _ => 0) (fun _ => 0) where
  hvzk _ := perfectHVZK_sendWitness_eqRel.hvzk
  realized := ⟨fun p => pure p.2, (ComputableInPolyTime.snd _ _).isPPTOn, fun _ x => by
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    exact CloseTo.refl (PMF.pure x)⟩

/-- Lifting `efficientHVZK_sendWitness_eqRel` yields `EfficientAuxHVZK` for any encoded auxiliary
input family `encAux`. -/
theorem efficientAuxHVZK_sendWitness_eqRel {AuxI : ℕ → Type} (encAux : ∀ n, AuxI n ↪ List Bool) :
    Reduction.EfficientAuxHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding encAux (fun _ x _ => pure (x, ()))
      (fun _ => 0) (fun _ => 0) :=
  efficientHVZK_sendWitness_eqRel.efficientAuxHVZK encAux

private theorem admissible_eqRel (setup : ℕ → PMF ℕ) :
    wordEncoding.HasAdmissibleInputs (fun _ => eqRel) (fun _ => encBits) setup :=
  .of_support (fun _ => 0) (.const _) fun _ _ _ => ⟨[], [], rfl, le_rfl, le_rfl⟩

/-- `efficientHVZK_sendWitness_eqRel` implies `ComputationalHVZK` for every parameter
distribution `setup`. -/
theorem exists_computationalHVZK_sendWitness_eqRel (setup : ℕ → PMF ℕ) :
    ∃ program, Reduction.ComputationalHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding (fun _ => encBits) setup program :=
  efficientHVZK_sendWitness_eqRel.exists_computationalHVZK_zero setup (admissible_eqRel setup)

/-- Lifting `ComputationalHVZK` yields `ComputationalAuxHVZK` for every parameter distribution
`setup`. -/
theorem exists_computationalAuxHVZK_sendWitness_eqRel (setup : ℕ → PMF ℕ) :
    ∃ program, Reduction.ComputationalAuxHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding (fun _ => encBits) setup program := by
  obtain ⟨program, hcomp⟩ := exists_computationalHVZK_sendWitness_eqRel setup
  exact ⟨_, hcomp.computationalAuxHVZK⟩

/-- Noisy strict-PPT simulator that perturbs the honest transcript `(x, ())` to `(false :: x, ())`
with probability `1 / 2 ^ i` (whenever `i` fair bits are all `true`). -/
private noncomputable def noisyEqSim (i : ℕ) (x : List Bool) : ProbComp (List Bool × Unit) :=
  (fun bs => (if bs == List.replicate i true then false :: x else x, ())) <$> BitString.sampleList i

private noncomputable def noisyEqSimWord (p : ℕ × List Bool) : ProbComp (List Bool) :=
  (fun bs => if bs == List.replicate p.1 true then false :: p.2 else p.2) <$>
    BitString.sampleList p.1

private theorem isPPTOn_noisyEqSimWord :
    IsPPTOn (encProd encUnary encBits) encBits noisyEqSimWord := by
  have hbits : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => BitString.sampleList p.1) :=
    isPPTOn_sampleList.preprocess (prepare := Prod.fst) (by fun_prop)
  exact hbits.map_with (by realize_ppt)

private theorem simulatorRealizedBy_noisyEqSim :
    SimulatorRealizedBy wordEncoding noisyEqSim noisyEqSimWord (fun _ => 0) := fun i x => by
  rw [noisyEqSim, noisyEqSimWord, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
  exact CloseTo.refl _

private theorem hvzk_noisyEqSim (i : ℕ) :
    (sendWitness eqRel).HVZK eqRel (noisyEqSim i) ((1 : ℝ≥0∞) / 2 ^ i) := by
  intro x w hxw
  rw [sendWitness_transcript, hxw]
  refine CloseTo.symm (closeTo_pure_iff.mpr ?_)
  rw [noisyEqSim, ProbComp.eval_map, BitString.eval_sampleList, PMF.toOuterMeasure_map_apply]
  refine ((BitString.uniformList i).toOuterMeasure.mono
    (s₂ := {List.replicate i true}) fun bs hbs => ?_).trans ?_
  · rw [Set.mem_preimage, Set.mem_compl_singleton_iff] at hbs
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hbs (by simp [beq_false_of_ne hne])
  · exact (PMF.toOuterMeasure_apply_singleton _ _).trans_le
      (BitString.uniformList_apply_le i (List.replicate i true))

private theorem efficientHVZK_noisyEqSim :
    Reduction.EfficientHVZK (fun _ : ℕ => sendWitness eqRel) (fun _ => eqRel)
      wordEncoding noisyEqSim (fun i => (1 : ℝ≥0∞) / 2 ^ i) (fun _ => 0) where
  hvzk := hvzk_noisyEqSim
  realized := ⟨noisyEqSimWord, isPPTOn_noisyEqSimWord, simulatorRealizedBy_noisyEqSim⟩

private theorem hnegl_noisyEqSim_pure :
    ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ n, ∀ i ∈ (PMF.pure n).support, (1 : ℝ≥0∞) / 2 ^ i + 0 ≤ η n :=
  ⟨fun n => (1 : ℝ≥0) / 2 ^ n, negligible_inv_two_pow_of_le (fun _ => le_rfl), fun n i hi => by
    rw [PMF.mem_support_pure_iff] at hi
    subst hi
    simp⟩

/-- Non-collapse witness for `ComputationalHVZK` and `ComputationalAuxHVZK` (#12583):
`noisyEqSimWord` satisfies both notions over `setup n = PMF.pure n` (with strictly positive
negligible error `1 / 2 ^ n`) while its transcript distribution differs from the honest transcript
at every `(i, x, z)`. -/
theorem exists_computationalAuxHVZK_nonzero_error :
    Reduction.ComputationalHVZK (fun _ : ℕ => sendWitness eqRel) (fun _ => eqRel)
      wordEncoding (fun _ => encBits) PMF.pure noisyEqSimWord ∧
    (∃ program, Reduction.ComputationalAuxHVZK (fun _ : ℕ => sendWitness eqRel) (fun _ => eqRel)
      wordEncoding (fun _ => encBits) PMF.pure program ∧
      ∀ i x z, ProbComp.eval (program (i, x, z)) ≠
        ((sendWitness eqRel).honestTranscript x x).map (wordEncoding.transcript i)) := by
  have hchvzk : Reduction.ComputationalHVZK (fun _ : ℕ => sendWitness eqRel) (fun _ => eqRel)
      wordEncoding (fun _ => encBits) PMF.pure noisyEqSimWord :=
    simulatorRealizedBy_noisyEqSim.computationalHVZK (setup := PMF.pure)
      hvzk_noisyEqSim isPPTOn_noisyEqSimWord (admissible_eqRel PMF.pure) hnegl_noisyEqSim_pure
  refine ⟨hchvzk, _, hchvzk.computationalAuxHVZK, fun i x _ heq => ?_⟩
  have hmem : false :: x ∈ (ProbComp.eval (noisyEqSimWord (i, x))).support := by
    rw [noisyEqSimWord, ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff]
    exact ⟨List.replicate i true, BitString.mem_support_uniformList_iff.mpr (by simp), by simp⟩
  rw [heq, Reduction.honestTranscript, sendWitness_transcript, PMF.pure_map,
    PMF.support_pure, Set.mem_singleton_iff] at hmem
  exact Nat.succ_ne_self x.length (congrArg List.length hmem)

/-- `Reduction.EfficientAuxHVZK.exists_computationalAuxHVZK` instantiates with strictly positive
negligible error `1 / 2 ^ n` over `PMF.pure`. -/
example :
    ∃ program, Reduction.ComputationalAuxHVZK (fun _ : ℕ => sendWitness eqRel) (fun _ => eqRel)
      wordEncoding (fun _ => encBits) PMF.pure program :=
  (efficientHVZK_noisyEqSim.efficientAuxHVZK (fun _ => encBits)).exists_computationalAuxHVZK
    (admissible_eqRel PMF.pure) hnegl_noisyEqSim_pure

/-- Paired `(secParam, sysParam)` word encoding on `I = ℕ × List Bool` with
`enc.index = encProd encUnary encBits`. -/
private def pairedWordEncoding :
    Interactive.Encoding (ℕ × List Bool) (fun _ => witnessSpec (List Bool)) (fun _ => List Bool)
      where
  index := encProd encUnary encBits
  statement _ := encBits
  transcript _ := messageEncoding encBits

private noncomputable def pairedNoisyEqSimWord
    (p : (ℕ × List Bool) × List Bool × List Bool) : ProbComp (List Bool) :=
  noisyEqSimWord (p.1.1, p.2.1)

/-- The named paired simulator is secure over every system-parameter distribution, yet the
event of seeing a false bit prepended to the public statement has strictly greater mass in
simulation. This holds even at the valid empty auxiliary input. -/
theorem exists_computationalAuxHVZK_paired_nonzero_error
    (paramSetup : ℕ → PMF (List Bool)) :
    Reduction.ComputationalAuxHVZK (fun _ : ℕ × List Bool => sendWitness eqRel)
      (fun _ => eqRel) pairedWordEncoding (fun _ => encBits)
      (fun n => (paramSetup n).map (n, ·)) pairedNoisyEqSimWord ∧
    ∀ i x z, (((sendWitness eqRel).honestTranscript x x).map
      (pairedWordEncoding.transcript i)) (false :: x) <
        ProbComp.eval (pairedNoisyEqSimWord (i, x, z)) (false :: x) := by
  constructor
  · let setup (n : ℕ) := (paramSetup n).map (n, ·)
    let sim := fun p : (ℕ × List Bool) × List Bool => noisyEqSimWord (p.1.1, p.2)
    have hppt : IsPPTOn (encProd pairedWordEncoding.index encBits) encBits sim :=
      isPPTOn_noisyEqSimWord.preprocess
        (prepare := fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2)) (by fun_prop)
    have hreal : SimulatorRealizedBy pairedWordEncoding (fun i => noisyEqSim i.1)
        sim (fun _ => 0) := fun i x => simulatorRealizedBy_noisyEqSim i.1 x
    have hc : Reduction.ComputationalHVZK (fun _ : ℕ × List Bool => sendWitness eqRel)
        (fun _ => eqRel) pairedWordEncoding (fun _ => encBits) setup sim := by
      refine hreal.computationalHVZK (ε := fun i => 1 / 2 ^ i.1)
        (fun i => hvzk_noisyEqSim i.1) hppt
        (.of_support (fun _ => 0) (.const _) fun _ _ _ => ⟨[], [], rfl, le_rfl, le_rfl⟩)
        ⟨fun n => (1 : ℝ≥0) / 2 ^ n, negligible_inv_two_pow_of_le (fun _ => le_rfl),
          fun n i hi => ?_⟩
      change i ∈ ((paramSetup n).map (n, ·)).support at hi
      rw [PMF.support_map, Set.mem_image] at hi
      rcases hi with ⟨_, _, rfl⟩
      simp
    exact hc.computationalAuxHVZK
  · intro i x z
    have hmem : false :: x ∈ (ProbComp.eval (pairedNoisyEqSimWord (i, x, z))).support := by
      rw [pairedNoisyEqSimWord, noisyEqSimWord, ProbComp.eval_map, BitString.eval_sampleList,
        PMF.mem_support_map_iff]
      exact ⟨List.replicate i.1 true, BitString.mem_support_uniformList_iff.mpr (by simp), by simp⟩
    have hzero : (((sendWitness eqRel).honestTranscript x x).map
        (pairedWordEncoding.transcript i)) (false :: x) = 0 := by
      rw [PMF.apply_eq_zero_iff, Reduction.honestTranscript, sendWitness_transcript, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff]
      exact fun h => Nat.succ_ne_self x.length (congrArg List.length h)
    rw [hzero]
    exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hmem)

private theorem one_le_advantage_pure_true_add_false (q : Game) :
    1 ≤ Game.advantage (PMF.pure true) q + Game.advantage (PMF.pure false) q := by
  have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    rw [Game.advantage, Game.succProbability, Game.succProbability]
    simp [PMF.pure_apply]
  have htri := Game.advantage_triangle (PMF.pure true) q (PMF.pure false)
  rw [h1, Game.advantage_comm q] at htri
  exact htri

/-- Encoding of the witness-revealing two-witness Boolean protocol over an arbitrary index type `I`
with index encoding `encIdx : I ↪ List Bool`. -/
private def idxBoolEncoding {I : Type} (encIdx : I ↪ List Bool) :
    Interactive.Encoding I (fun _ => witnessSpec Bool) (fun _ => Unit) where
  index := encIdx
  statement _ := encUnit
  transcript _ := messageEncoding encBool

/-- **Failing (`¬ ComputationalAuxHVZK`) witness over arbitrary randomized `setup`**:
for any parameter distribution `setup : ℕ → PMF I`, the witness-sending reduction
`sendWitness (fun (_ : Unit) (_ : Bool) => True)` fails `ComputationalAuxHVZK` for every simulator
program `program`. -/
theorem not_computationalAuxHVZK_sendWitness_setup {I : Type} (encIdx : I ↪ List Bool)
    (setup : ℕ → PMF I) (z₀ : List Bool)
    (program : I × List Bool × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalAuxHVZK
        (fun _ : I => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun _ _ _ => True) (idxBoolEncoding encIdx) (fun _ => encBool) setup program := by
  intro h
  let mkAdv (w : Bool) : HVZKAdversary I (fun _ => Unit) (fun _ => Bool) Unit :=
    { choose := fun _ _ _ => pure (some ((), w), ())
      guess := fun _ _ _ _ τw => pure (τw == encBool true) }
  have hPPT (w : Bool) : (mkAdv w).IsPPT (idxBoolEncoding encIdx) (fun _ => encBool) encUnit := by
    constructor
    · refine ((show ComputableInPolyTime
          (fun _ : ℕ × I × List Bool => (some (encUnit (), encBool w), ()))
          (idxBoolEncoding encIdx).encChooserInput (encChooserOutput encUnit) by
        fun_prop).isPPTOn).congr fun _ => rfl
    · exact (show ComputableInPolyTime
          (fun q : (ℕ × Unit) × (I × List Bool) × List Bool =>
            q.2.2 == encBool true)
          ((idxBoolEncoding encIdx).encGuessInput encUnit) encBool by
        fun_prop).isPPTOn
  have htrue := h.indistinguishable encUnit (fun _ => z₀.length) (.const _)
    (fun _ => z₀) (fun _ => le_rfl) (mkAdv true) (hPPT true)
  have hfalse := h.indistinguishable encUnit (fun _ => z₀.length) (.const _)
    (fun _ => z₀) (fun _ => le_rfl) (mkAdv false) (hPPT false)
  refine not_negligible_const (c := 1) one_ne_zero (negligible_of_le (htrue.add hfalse) fun n => ?_)
  have hreal (w : Bool) : Reduction.chvzkRealGame
      (fun _ : I => sendWitness fun (_ : Unit) (_ : Bool) => True)
      (fun _ _ _ => True) (idxBoolEncoding encIdx) setup (fun _ => z₀) (mkAdv w) n =
      PMF.pure (encBool w == encBool true) := by
    simp only [Reduction.chvzkRealGame, mkAdv, ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte,
      Reduction.honestTranscript]
    refine (PMF.bind_congr_on_support _ _ _ fun i _ => ?_).trans (PMF.bind_const _ _)
    rw [sendWitness_transcript, PMF.pure_map, PMF.pure_bind]
    rfl
  have hsim_eq : Reduction.cauxhvzkSimGame (fun _ (_ : Unit) (_ : Bool) => True)
      (idxBoolEncoding encIdx) setup program (fun _ => z₀) (mkAdv false) n =
      Reduction.cauxhvzkSimGame (fun _ (_ : Unit) (_ : Bool) => True)
      (idxBoolEncoding encIdx) setup program (fun _ => z₀) (mkAdv true) n := by
    simp only [Reduction.cauxhvzkSimGame, mkAdv, ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte]
  dsimp only [Pi.add_apply]
  rw [hreal true, hreal false, hsim_eq]
  simp only [beq_self_eq_true, show (encBool false == encBool true) = false by decide]
  exact one_le_advantage_pure_true_add_false _

/-- **Failing (`¬ ComputationalHVZK`) witness over arbitrary randomized `setup`**:
corollary of `not_computationalAuxHVZK_sendWitness_setup` via `computationalAuxHVZK`. -/
theorem not_computationalHVZK_sendWitness_setup {I : Type} (encIdx : I ↪ List Bool)
    (setup : ℕ → PMF I) (program : I × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalHVZK
        (fun _ : I => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun _ _ _ => True) (idxBoolEncoding encIdx) (fun _ => encBool) setup program :=
  fun h => not_computationalAuxHVZK_sendWitness_setup encIdx setup [] _ h.computationalAuxHVZK

/-- Singleton-index encoding (`I = Unit`, `enc.index = encUnit`) for the witness-revealing
two-witness Boolean protocol `sendWitness (fun (_ : Unit) (_ : Bool) => True)`. -/
private abbrev unitBoolEncoding :
    Interactive.Encoding Unit (fun _ => witnessSpec Bool) (fun _ => Unit) :=
  idxBoolEncoding encUnit

/-- **Failing (`¬ ComputationalAuxHVZK`) witness on singleton index `I = Unit`**. -/
theorem not_computationalAuxHVZK_sendWitness_unit (z₀ : List Bool)
    (program : Unit × List Bool × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalAuxHVZK
        (fun _ : Unit => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun _ _ _ => True) unitBoolEncoding (fun _ => encBool) (fun _ => PMF.pure ()) program :=
  not_computationalAuxHVZK_sendWitness_setup encUnit (fun _ => PMF.pure ()) z₀ program

/-- **Failing (`¬ ComputationalHVZK`) witness on singleton index `I = Unit`**. -/
theorem not_computationalHVZK_sendWitness_unit
    (program : Unit × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalHVZK
        (fun _ : Unit => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun _ _ _ => True) unitBoolEncoding (fun _ => encBool) (fun _ => PMF.pure ()) program :=
  not_computationalHVZK_sendWitness_setup encUnit (fun _ => PMF.pure ()) program

/-- Unary-indexed encoding (`I = ℕ`, `enc.index = encUnary`) for a Boolean witness-revealing
protocol whose relation may be empty at `n = 0`. -/
private def natBoolEncoding :
    Interactive.Encoding ℕ (fun _ => witnessSpec Bool) (fun _ => Unit) where
  index := encUnary
  statement _ := encUnit
  transcript _ := messageEncoding encBool

-- Even a total relation has no admissible family when the only statement exceeds every cap.
private def paddedBoolEncoding :
    Interactive.Encoding ℕ (fun _ => witnessSpec Bool) (fun _ => Unit) where
  index := encUnary
  statement i := ⟨fun _ => List.replicate (2 ^ i) false, fun _ _ _ => Subsingleton.elim _ _⟩
  transcript _ := messageEncoding encBool

example (program : ℕ × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalHVZK
      (fun _ : ℕ => sendWitness fun (_ : Unit) (_ : Bool) => True)
      (fun _ _ _ => True) paddedBoolEncoding (fun _ => encBool) PMF.pure program := by
  classical
  intro h
  obtain ⟨b, hb, event, hvalid, hmass⟩ := h.admissible
  apply hmass
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  filter_upwards [hb.eventually_lt_two_pow] with n hn
  have hnone : n ∉ event n := by
    intro hmem
    obtain ⟨x, _, _, hx, _⟩ := hvalid n n hmem
    change (List.replicate (2 ^ n) false).length ≤ b n at hx
    exact hn.not_ge (by simpa using hx)
  simp [PMF.toOuterMeasure_pure_apply, hnone]

-- Even a total relation with unit statements has no admissible family when every valid witness
-- exceeds every polynomial cap under `encW`.
private def paddedBoolWitEnc (i : ℕ) : Bool ↪ List Bool :=
  ⟨fun b => b :: List.replicate (2 ^ i) false, fun _ _ h => (List.cons.inj h).1⟩

example (program : ℕ × List Bool → ProbComp (List Bool))
    (auxProgram : ℕ × List Bool × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalHVZK
        (fun _ : ℕ => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun _ _ _ => True) natBoolEncoding paddedBoolWitEnc PMF.pure program ∧
    ¬ Reduction.ComputationalAuxHVZK
        (fun _ : ℕ => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun _ _ _ => True) natBoolEncoding paddedBoolWitEnc PMF.pure auxProgram := by
  classical
  have hnot : ¬ natBoolEncoding.HasAdmissibleInputs (fun _ _ _ => True)
      paddedBoolWitEnc PMF.pure := by
    rintro ⟨b, hb, event, hvalid, hmass⟩
    apply hmass
    refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
    filter_upwards [hb.eventually_lt_two_pow] with n hn
    have hnone : n ∉ event n := by
      intro hmem
      obtain ⟨_, w, _, _, hw⟩ := hvalid n n hmem
      change (w :: List.replicate (2 ^ n) false).length ≤ b n at hw
      simp only [List.length_cons, List.length_replicate] at hw
      omega
    simp [PMF.toOuterMeasure_pure_apply, hnone]
  exact ⟨fun h => hnot h.admissible, fun h => hnot h.admissible⟩

/-- **Failing (`¬ ComputationalAuxHVZK`) boundary witness with an empty supported index (`n = 0`)**:
when `rel n _ _ := 1 ≤ n` (empty at `n = 0`, total for all `n ≥ 1`) over `setup = PMF.pure`,
abstention at `n = 0` prevents vacuity and still refutes witness-revealing `sendWitness` for every
simulator `program`. -/
theorem not_computationalAuxHVZK_sendWitness_empty_zero
    (program : ℕ × List Bool × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalAuxHVZK
        (fun _ : ℕ => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun n _ _ => 1 ≤ n) natBoolEncoding (fun _ => encBool) PMF.pure program := by
  intro h
  let mkAdv (w : Bool) : HVZKAdversary ℕ (fun _ => Unit) (fun _ => Bool) Unit :=
    { choose := fun _ i _ => pure (if 1 ≤ i then some ((), w) else none, ())
      guess := fun _ _ _ _ τw => pure (τw == encBool true) }
  have hPPT (w : Bool) : (mkAdv w).IsPPT natBoolEncoding (fun _ => encBool) encUnit := by
    constructor
    · refine ((show ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool =>
            (if 1 ≤ p.2.1 then some (encUnit (), encBool w) else none, ()))
          natBoolEncoding.encChooserInput (encChooserOutput encUnit) by
        fun_prop).isPPTOn).congr fun ⟨n, i, adv⟩ => congrArg ProbComp.eval ?_
      by_cases hi : 1 ≤ i <;> simp [mkAdv, hi, natBoolEncoding]
    · exact (show ComputableInPolyTime
          (fun q : (ℕ × Unit) × (ℕ × List Bool) × List Bool =>
            q.2.2 == encBool true)
          (natBoolEncoding.encGuessInput encUnit) encBool by
        fun_prop).isPPTOn
  have htrue := h.indistinguishable encUnit (fun _ => 0) (.const 0)
    (fun _ => []) (fun _ => le_rfl) (mkAdv true) (hPPT true)
  have hfalse := h.indistinguishable encUnit (fun _ => 0) (.const 0)
    (fun _ => []) (fun _ => le_rfl) (mkAdv false) (hPPT false)
  have h0 := ((htrue.add hfalse) 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h0
  let n : ℕ := max N 1
  have hlt := hN n (le_max_left N 1)
  have hn1 : 1 ≤ n := le_max_right N 1
  simp only [pow_zero, one_mul, Pi.add_apply] at hlt
  refine not_le_of_gt hlt ?_
  simp only [Reduction.chvzkRealGame, Reduction.cauxhvzkSimGame, mkAdv, PMF.pure_bind,
    ProbComp.eval_pure, ite_eq_left hn1, Reduction.honestTranscript]
  rw [sendWitness_transcript, sendWitness_transcript, PMF.pure_map, PMF.pure_map, PMF.pure_bind,
    PMF.pure_bind]
  change 1 ≤ Game.advantage (PMF.pure (encBool true == encBool true)) _ +
    Game.advantage (PMF.pure (encBool false == encBool true)) _
  simp only [beq_self_eq_true, show (encBool false == encBool true) = false by decide]
  exact one_le_advantage_pure_true_add_false _

/-- **Failing (`¬ ComputationalHVZK`) boundary witness with an empty supported index (`n = 0`)**:
corollary of `not_computationalAuxHVZK_sendWitness_empty_zero`. -/
theorem not_computationalHVZK_sendWitness_empty_zero
    (program : ℕ × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalHVZK
        (fun _ : ℕ => sendWitness fun (_ : Unit) (_ : Bool) => True)
        (fun n _ _ => 1 ≤ n) natBoolEncoding (fun _ => encBool) PMF.pure program :=
  fun h => not_computationalAuxHVZK_sendWitness_empty_zero _ h.computationalAuxHVZK

/-- Unary-indexed encoding (`I = ℕ`, `enc.index = encUnary`) for a bitstring witness-revealing
protocol whose transcripts carry `List Bool` words directly. -/
private def natListEncoding :
    Interactive.Encoding ℕ (fun _ => witnessSpec (List Bool)) (fun _ => Unit) where
  index := encUnary
  statement _ := encUnit
  transcript _ := messageEncoding encBits

/-- **Failing (`¬ ComputationalAuxHVZK`) witness against growing pre-setup advice**:
with pre-setup auxiliary advice fixed to `List Bool` (`advice n = List.replicate n true`, passed
directly to `program` in `cauxhvzkSimGame`), a witness-leaking protocol still fails against a
uniform strict-PPT adversary forwarding `advice n` in its saved state and testing `τw == state`. -/
theorem not_computationalAuxHVZK_sendWitness_auxDistinguisher
    (program : ℕ × List Bool × List Bool → ProbComp (List Bool)) :
    ¬ Reduction.ComputationalAuxHVZK
        (fun _ : ℕ => sendWitness fun (_ : Unit) (_ : List Bool) => True)
        (fun n _ w => w.length = n) natListEncoding (fun _ => encBits) PMF.pure program := by
  intro h
  let mkAdv (bit : Bool) : HVZKAdversary ℕ (fun _ => Unit) (fun _ => List Bool) (List Bool) :=
    { choose := fun _ i adv => pure (some ((), List.replicate i bit), adv)
      guess := fun _ state _ _ τw => pure (τw == state) }
  have hPPT (bit : Bool) : (mkAdv bit).IsPPT natListEncoding (fun _ => encBits) encBits := by
    constructor
    · refine ((show ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool =>
            (some (encUnit (), List.replicate p.2.1 bit), p.2.2))
          natListEncoding.encChooserInput (encChooserOutput encBits) by
        fun_prop).isPPTOn).congr fun _ => rfl
    · exact (show ComputableInPolyTime
          (fun q : (ℕ × List Bool) × (ℕ × List Bool) × List Bool =>
            q.2.2 == q.1.2)
          (natListEncoding.encGuessInput encBits) encBool by
        fun_prop).isPPTOn
  have htrue := h.indistinguishable encBits id .id
    (fun n => List.replicate n true) (fun _ => by simp) (mkAdv true) (hPPT true)
  have hfalse := h.indistinguishable encBits id .id
    (fun n => List.replicate n true) (fun _ => by simp) (mkAdv false) (hPPT false)
  have h0 := ((htrue.add hfalse) 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h0
  let n : ℕ := max N 1
  have hlt := hN n (le_max_left N 1)
  have hn1 : 1 ≤ n := le_max_right N 1
  have hlenT : (List.replicate n true).length = n := List.length_replicate
  have hlenF : (List.replicate n false).length = n := List.length_replicate
  have hne : List.replicate n false ≠ List.replicate n true := by
    intro heq
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, hm⟩
    rw [hm, List.replicate_succ, List.replicate_succ] at heq
    exact Bool.false_ne_true (List.cons.inj heq).1
  simp only [pow_zero, one_mul, Pi.add_apply] at hlt
  refine not_le_of_gt hlt ?_
  simp only [Reduction.chvzkRealGame, Reduction.cauxhvzkSimGame, mkAdv, PMF.pure_bind,
    ProbComp.eval_pure, ite_eq_left hlenT, ite_eq_left hlenF, Reduction.honestTranscript]
  rw [sendWitness_transcript, sendWitness_transcript, PMF.pure_map, PMF.pure_map, PMF.pure_bind,
    PMF.pure_bind]
  change 1 ≤ Game.advantage (PMF.pure (List.replicate n true == List.replicate n true)) _ +
    Game.advantage (PMF.pure (List.replicate n false == List.replicate n true)) _
  simp only [beq_self_eq_true, beq_false_of_ne hne]
  exact one_le_advantage_pure_true_add_false _

/-- One-message Naor PRG bit-commitment reduction indexed by `(n, pk) : ℕ × List Bool`:
on witness bit `w : Bool`, the prover samples `seed ← BitString.sampleList n` and sends
`naorCommit generator pk w seed`; the verifier checks `c.length = length n`. -/
noncomputable def naorCommitReduction (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (i : ℕ × List Bool) :
    Reduction OracleSpec.empty OracleSpec.empty (witnessSpec (List Bool)) Unit Bool Unit Unit where
  prover _ w := pure (show ProbOracleComp OracleSpec.empty (List Bool × (Unit × Unit)) from do
    let seed ← ProbOracleComp.sample (BitString.sampleList i.1)
    return (naorCommit generator i.2 w seed, ((), ())))
  verifier :=
    { samplers := ()
      decide := fun _ _ => do
        let c : List Bool ← OracleComp.query
          (spec := OracleSpec.empty ⊕ₒ msgSpec (witnessSpec (List Bool))) (.inr (.inl ()))
        return if c.length = length i.1 then some () else none }

/-- Word encoding for `naorCommitReduction`: paired `(1^n, pk)` index, `Unit` statement, and raw
bit-word commitment transcript. -/
def naorCommitEncoding :
    Interactive.Encoding (ℕ × List Bool) (fun _ => witnessSpec (List Bool)) (fun _ => Unit) where
  index := encProd encUnary encBits
  statement _ := encUnit
  transcript _ := messageEncoding encBits

private theorem honestTranscript_naorCommitReduction (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (i : ℕ × List Bool) (w : Bool) :
    ((naorCommitReduction generator length i).honestTranscript () w).map
        (naorCommitEncoding.transcript i) =
      (generatorEnsemble generator i.1).map (naorCommit id i.2 w) := by
  rw [Reduction.honestTranscript, Reduction.run, World.plain_eval_execute, PMF.map_comp,
    PMF.map_comp]
  simp only [naorCommitReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
    generatorEnsemble, PMF.map_comp, Function.comp_def, naorCommitEncoding, messageEncoding]
  rfl

private noncomputable def naorCommitTest {σ : Type} (length : ℕ → ℕ)
    (A : HVZKAdversary (ℕ × List Bool) (fun _ => Unit) (fun _ => Bool) σ) :
    (ℕ × List Bool) × List Bool → ProbComp Bool := fun ⟨⟨n, adv⟩, pad⟩ => do
  let pk ← BitString.sampleList (length n)
  let (opt, state) ← A.choose n (n, pk) adv
  match opt with
  | some (_, w) => A.guess n state (n, pk) (encUnit ()) (naorCommit id pk w pad)
  | none => pure false

private theorem isPPTOn_naorCommitTest {σ : Type} {length : ℕ → ℕ}
    (hlen : ComputableInPolyTime length encUnary encUnary)
    {encσ : σ ↪ List Bool}
    {A : HVZKAdversary (ℕ × List Bool) (fun _ => Unit) (fun _ => Bool) σ}
    (hA : A.IsPPT naorCommitEncoding (fun _ => encBool) encσ) :
    IsPPTOn encAdvisedInput encBool (naorCommitTest length A) := by
  let encT0 := encAdvisedInput
  let encT1 := encProd encT0 encBits
  let encOutC := encChooserOutput encσ
  let encT2 := encProd encT1 encOutC
  have hpk : IsPPTOn encT0 encBits
      (fun p : (ℕ × List Bool) × List Bool => BitString.sampleList (length p.1.1)) :=
    isPPTOn_sampleList.preprocess (prepare := fun p : (ℕ × List Bool) × List Bool => length p.1.1)
      (hlen.comp (by fun_prop))
  have hchoose : IsPPTOn encT1 encOutC
      (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        (Prod.map (Option.map fun ⟨x, w⟩ => (encUnit x, encBool w)) id) <$>
          A.choose q.1.1.1 (q.1.1.1, q.2) q.1.1.2) :=
    hA.choose.preprocess
      (prepare := fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        (q.1.1.1, (q.1.1.1, q.2), q.1.1.2))
      (by fun_prop)
  let DecIn : Type := ((((ℕ × List Bool) × List Bool) × List Bool) ×
    Option (List Bool × List Bool) × σ) × (List Bool × List Bool)
  have hguess : IsPPTOn (encProd encT2 (encProd encBits encBits)) encBool
      (fun r : DecIn =>
        A.guess r.1.1.1.1.1 r.1.2.2 (r.1.1.1.1.1, r.1.1.2) r.2.1
          (naorCommit id r.1.1.2 (r.2.2 == encBool true) r.1.1.1.2)) :=
    hA.guess.preprocess
      (prepare := fun r : DecIn =>
        ((r.1.1.1.1.1, r.1.2.2), ((r.1.1.1.1.1, r.1.1.2), r.2.1),
          naorCommit id r.1.1.2 (r.2.2 == encBool true) r.1.1.1.2))
      (by fun_prop)
  have hrun : IsPPTOn encT0 encBool fun p =>
      BitString.sampleList (length p.1.1) >>= fun pk =>
        ((Prod.map (Option.map fun ⟨x, w⟩ => (encUnit x, encBool w)) id) <$>
          A.choose p.1.1 (p.1.1, pk) p.1.2) >>= fun out =>
          out.1.elim (pure false) fun pair =>
            A.guess p.1.1 out.2 (p.1.1, pk) pair.1
              (naorCommit id pk (pair.2 == encBool true) p.2) :=
    hpk.bind_with (hchoose.bind_with
      (IsPPTOn.optionElim (encA := encProd encBits encBits)
        (by fun_prop) (by ppt) hguess))
  refine hrun.congr fun ⟨⟨n, adv⟩, pad⟩ => congrArg ProbComp.eval ?_
  simp only [naorCommitTest, bind_map_left]
  refine bind_congr fun pk => bind_congr fun ⟨opt, state⟩ => ?_
  rcases opt with _ | ⟨⟨⟩, _ | _⟩ <;> rfl

/-- **Positive computational-only HVZK witness over a randomized `setup`**:
from any `NonuniformPRG generator length`, `naorCommitReduction generator length` satisfies
`Reduction.ComputationalHVZK` (and hence `ComputationalAuxHVZK` via `computationalAuxHVZK`) over
the randomized CRS distribution `setup n = (BitString.uniformList (length n)).map (n, ·)` with
uniform simulator `fun p => BitString.sampleList (length p.1.1)`. -/
theorem computationalHVZK_naorCommitReduction
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : NonuniformPRG generator length) :
    Reduction.ComputationalHVZK (naorCommitReduction generator length)
      (fun _ _ _ => True) naorCommitEncoding (fun _ => encBool)
      (fun n => (BitString.uniformList (length n)).map (n, ·))
      (fun p => BitString.sampleList (length p.1.1)) where
  admissible := .of_support (fun _ => 1) (.const 1) fun _ _ _ =>
    ⟨(), false, trivial, Nat.zero_le _, le_rfl⟩
  ppt := isPPTOn_sampleList.preprocess
    (prepare := fun p : (ℕ × List Bool) × List Bool => length p.1.1)
    (hG.toPRG.polyTime_length.comp
      (show ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
        (encProd naorCommitEncoding.index encBits) encUnary by fun_prop))
  indistinguishable encσ b hb advice hadvice A hA := by
    let test := naorCommitTest length A
    have hprg := hG.secure advice (hb.mono (Filter.Eventually.of_forall hadvice)) test
      (isPPTOn_naorCommitTest hG.toPRG.polyTime_length hA)
    refine negligible_of_le hprg fun n => le_of_eq ?_
    have hdist (D : PMF (List Bool)) (conv : ℕ × List Bool → Unit → Bool → PMF (List Bool))
        (hconv : ∀ pk w, conv (n, pk) () w = D.map (naorCommit id pk w)) :
        distinguishingGame D (fun pad => test ((n, advice n), pad)) =
        ((BitString.uniformList (length n)).map (n, ·)).bind fun i =>
          (ProbComp.eval (A.choose n i (advice n))).bind fun ⟨opt, state⟩ =>
            opt.elim (PMF.pure false) fun ⟨x, w⟩ =>
              (conv i x w).bind fun τw =>
                ProbComp.eval (A.guess n state i (naorCommitEncoding.statement i x) τw) := by
      dsimp only [test, naorCommitTest]
      rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
      simp only [Function.comp_def, ProbComp.eval_bind, BitString.eval_sampleList]
      rw [PMF.bind_comm D]
      refine PMF.bind_congr_on_support _ _ _ fun pk _ => ?_
      rw [PMF.bind_comm D]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨opt, state⟩ _ => ?_
      rcases opt with _ | ⟨⟨⟩, w⟩
      · simp [PMF.bind_const]
      · simp [hconv pk w, PMF.bind_map, Function.comp_def, naorCommitEncoding]
    have hreal_eq := hdist (generatorEnsemble generator n)
      (fun i x w => ((naorCommitReduction generator length i).honestTranscript x w).map
        (naorCommitEncoding.transcript i))
      (fun pk w => honestTranscript_naorCommitReduction generator length (n, pk) w)
    have hsim_eq := hdist (BitString.uniformList (length n))
      (fun i _ _ => ProbComp.eval (BitString.sampleList (length i.1)))
      (fun pk w => by rw [BitString.eval_sampleList, uniformList_map_naorCommit_id])
    dsimp only
    rw [hreal_eq, hsim_eq]
    congr 1 <;>
    · dsimp only [Reduction.chvzkRealGame, Reduction.chvzkSimGame]
      refine PMF.bind_congr_on_support _ _ _ fun i _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨opt, state⟩ _ => ?_
      rcases opt with _ | ⟨x, w⟩ <;> simp

/-- **Unbounded malicious-verifier ZK holds even when sending the discrete-logarithm witness**:
because `Reduction.UnboundedAuxZK` places no efficiency constraint on `Sim`, `sendWitnessDL` is
`0`-error `UnboundedAuxZK` at every index (in contrast to `not_efficientAuxHVZK_sendWitnessDL`). -/
example {F : PrimeOrderGroupFamily} (i : ℕ × F.Desc) {Aux View : Type} :
    (sendWitnessDL F i).UnboundedAuxZK (dlStmtRel F i)
      (fun (Vstar : F.Carrier i.2 → Aux → ProbOracleComp OracleSpec.empty
          (VerifierStrategy (ProbOracleComp OracleSpec.empty)
            (witnessSpec (ZMod (F.order i.2))) View)) u z =>
        closeProgram do
          let v ← Vstar u z
          let v' ← v (dlRel_total i u).choose
          v') (fun _ _ => 0) := by
  intro Vstar u w z huw
  have hchoose : (dlRel_total i u).choose = w :=
    dlRel_unique i (dlRel_total i u).choose_spec huw
  dsimp only
  rw [hchoose, eval_closeProgram, Reduction.viewOf]
  have heq :
      (plainLaw do
        let p ← (sendWitnessDL F i).prover u w
        let v ← Vstar u z
        let r ← runAgainst (witnessSpec (ZMod (F.order i.2))) p v
        return r.2.2) =
      (plainLaw do
        let v ← Vstar u z
        let v' ← v w
        v') := by
    simp [sendWitnessDL, sendWitness, runAgainst, plainLaw_bind]
  rw [heq]
  exact CloseTo.refl _

/-- **Negative test for `EfficientAuxHVZK` under the discrete-logarithm assumption**: sending the
discrete-logarithm witness is not `EfficientAuxHVZK` with `ε i + δ i ≤ 1 / 2`, even for trivial
(`Unit`) auxiliary inputs. -/
theorem not_efficientAuxHVZK_sendWitnessDL {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup)
    (Sim : ∀ i : ℕ × F.Desc, F.Carrier i.2 → Unit →
      ProbComp (Transcript (witnessSpec (ZMod (F.order i.2)))))
    {ε δ : ℕ × F.Desc → ℝ≥0∞} (hεδ : ∀ i, ε i + δ i ≤ 1 / 2) :
    ¬ Reduction.EfficientAuxHVZK (sendWitnessDL F) (dlStmtRel F) (sendWitnessDLEncoding F)
      (fun _ => encUnit) Sim ε δ := by
  intro h
  refine not_efficientHVZK_sendWitnessDL hDL (fun i x => Sim i x ()) hεδ ?_
  refine ⟨fun i => (h.auxHVZK i).hvzk () fun _ => le_rfl, ?_⟩
  obtain ⟨program, hppt, hreal⟩ := h.realized
  refine ⟨fun p => program (p.1, p.2, encUnit ()), ?_, fun i x => hreal i x ()⟩
  exact hppt.preprocess
    (prepare := fun p : (ℕ × F.Desc) × List Bool => (p.1, p.2, encUnit ())) (by fun_prop)

/-! ### Part 2: Product (AND) and disjunctive (OR) relations and `seqProd` -/

/-- Product of two `sendWitness` reductions over `s₁ ++ s₂`. -/
noncomputable abbrev sendWitnessProd {X₁ W₁ X₂ W₂ : Type}
    (rel₁ : X₁ → W₁ → Prop) (rel₂ : X₂ → W₂ → Prop)
    [∀ x₁ w₁, Decidable (rel₁ x₁ w₁)] [∀ x₂ w₂, Decidable (rel₂ x₂ w₂)] :
    Reduction OracleSpec.empty OracleSpec.empty
      (witnessSpec W₁ ++ witnessSpec W₂) (X₁ × X₂) (W₁ × W₂) (Unit × Unit) (Unit × Unit) :=
  (sendWitness rel₁).seqProd (sendWitness rel₂)

section ProductTests

variable {X₁ W₁ X₂ W₂ : Type}
  (rel₁ : X₁ → W₁ → Prop) (rel₂ : X₂ → W₂ → Prop)
  [∀ x₁ w₁, Decidable (rel₁ x₁ w₁)] [∀ x₂ w₂, Decidable (rel₂ x₂ w₂)]

/-- `sendWitnessProd` is perfectly complete for `relProd rel₁ rel₂`. -/
theorem sendWitnessProd_complete :
    (sendWitnessProd rel₁ rel₂).Complete World.plain
      (relProd rel₁ rel₂) (relProd Accept Accept) 0 :=
  (sendWitness_complete rel₁).seqProd_zero (sendWitness_complete rel₂)

/-- The verifier of `sendWitnessProd` is straight-line knowledge sound with error `0` using the
product extractor `Verifier.extractSeqProd`. -/
theorem sendWitnessProd_knowledgeSound :
    (sendWitnessProd rel₁ rel₂).verifier.KnowledgeSound
      (relProd rel₁ rel₂) (relProd Accept Accept)
      (Verifier.extractSeqProd (fun _ (τ₁ : Transcript (witnessSpec W₁)) _ => τ₁.1)
        (fun _ (τ₂ : Transcript (witnessSpec W₂)) _ => τ₂.1)) 0 := by
  simpa using (sendWitness_knowledgeSound rel₁).seqProd (sendWitness_knowledgeSound rel₂)

/-- The verifier of `sendWitnessProd` has soundness error `0` for `language (relProd rel₁ rel₂)`. -/
theorem sendWitnessProd_sound :
    (sendWitnessProd rel₁ rel₂).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (relProd rel₁ rel₂)) (language (relProd Accept Accept)) 0 := by
  rw [language_relProd, language_relProd]
  simpa using (sound_of_knowledgeSound (sendWitness_knowledgeSound rel₁)).seqProd
    (sound_of_knowledgeSound (sendWitness_knowledgeSound rel₂))

end ProductTests

/-- Product of two `sendWitness eqRel` reductions is perfectly HVZK
(`Reduction.PerfectHVZK.seqProd`). -/
theorem perfectHVZK_sendWitnessProd_eqRel :
    (sendWitnessProd eqRel eqRel).PerfectHVZK (relProd eqRel eqRel)
      (simSeqProd (fun x => pure (x, ())) (fun x => pure (x, ()))) :=
  perfectHVZK_sendWitness_eqRel.seqProd perfectHVZK_sendWitness_eqRel

/-- Product of two `sendWitness eqRel` reductions is `0`-error HVZK (`Reduction.HVZK.seqProd`). -/
example :
    (sendWitnessProd eqRel eqRel).HVZK (relProd eqRel eqRel)
      (simSeqProd (fun x => pure (x, ())) (fun x => pure (x, ()))) 0 := by
  simpa using perfectHVZK_sendWitness_eqRel.hvzk.seqProd perfectHVZK_sendWitness_eqRel.hvzk

/-- Product of two `sendWitness eqRel` reductions is `PerfectAuxHVZK`
(`Reduction.PerfectAuxHVZK.seqProd`). -/
example {Aux : Type} :
    (sendWitnessProd eqRel eqRel).PerfectAuxHVZK (relProd eqRel eqRel)
      (auxSimSeqProd (fun x (_ : Aux) => pure (x, ())) (fun x (_ : Aux) => pure (x, ()))) :=
  perfectHVZK_sendWitness_eqRel.perfectAuxHVZK.seqProd
    perfectHVZK_sendWitness_eqRel.perfectAuxHVZK

/-- Product of two `sendWitness eqRel` reductions is `0`-error `AuxHVZK`
(`Reduction.AuxHVZK.seqProd`). -/
example {Aux : Type} :
    (sendWitnessProd eqRel eqRel).AuxHVZK (relProd eqRel eqRel)
      (auxSimSeqProd (fun x (_ : Aux) => pure (x, ())) (fun x (_ : Aux) => pure (x, ())))
      (fun _ _ => 0) := by
  simpa using
    (perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK (Aux := Aux)).seqProd
      (perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK (Aux := Aux))

/-! ### Product of two sumcheck rounds -/

section SumcheckProduct

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
  (d₁ d₂ : ℕ) (P₁ P₂ : MvPolynomial (Fin n) F)

/-- Perfect completeness of the product of two sumcheck rounds. -/
example (hP₁ : ∀ j, P₁.degreeOf j ≤ d₁) (hP₂ : ∀ j, P₂.degreeOf j ≤ d₂)
    {i : ℕ} (hi : i < n) :
    ((Sumcheck.round d₁ P₁ i).seqProd (Sumcheck.round d₂ P₂ i)).Complete World.plain
      (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i))
      (relProd (Sumcheck.rel P₁ (i + 1)) (Sumcheck.rel P₂ (i + 1))) 0 :=
  (Sumcheck.round_complete d₁ P₁ hP₁ hi).seqProd_zero (Sumcheck.round_complete d₂ P₂ hP₂ hi)

/-- Soundness of the product of two sumcheck rounds with degree bounds `d₁` and `d₂`, achieving
error `max (d₁ / |F|) (d₂ / |F|)`. -/
example (hP₁ : ∀ j, P₁.degreeOf j ≤ d₁) (hP₂ : ∀ j, P₂.degreeOf j ≤ d₂)
    {i : ℕ} (hi : i < n) :
    ((Sumcheck.round d₁ P₁ i).verifier.seqProd (Sumcheck.round d₂ P₂ i).verifier).Sound
      (oP := OracleSpec.empty) World.plain
      (language (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i)))
      (language (relProd (Sumcheck.rel P₁ (i + 1)) (Sumcheck.rel P₂ (i + 1))))
      (max ((d₁ : ℝ≥0∞) / Fintype.card F) ((d₂ : ℝ≥0∞) / Fintype.card F)) := by
  rw [language_relProd, language_relProd]
  have hs₁ : (Sumcheck.round d₁ P₁ i).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel P₁ i)) (language (Sumcheck.rel P₁ (i + 1)))
      ((d₁ : ℝ≥0∞) / Fintype.card F) := by
    simpa [PerChallenge.sum] using (Sumcheck.round_rbrSound d₁ P₁ hP₁ hi).sound
  have hs₂ : (Sumcheck.round d₂ P₂ i).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel P₂ i)) (language (Sumcheck.rel P₂ (i + 1)))
      ((d₂ : ℝ≥0∞) / Fintype.card F) := by
    simpa [PerChallenge.sum] using (Sumcheck.round_rbrSound d₂ P₂ hP₂ hi).sound
  exact hs₁.seqProd hs₂

/-- Auxiliary-input HVZK of the product of two sumcheck rounds. -/
example {Aux : Type} (i : ℕ) :
    ((Sumcheck.round d₁ P₁ i).seqProd (Sumcheck.round d₂ P₂ i)).AuxHVZK
      (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i))
      (auxSimSeqProd (fun x (_ : Aux) => roundSim P₁ i x) (fun x (_ : Aux) => roundSim P₂ i x))
      (fun _ _ => 0) := by
  simpa using
    ((sumcheck_round_hvzk d₁ P₁ i).auxHVZK (Aux := Aux)).seqProd
      ((sumcheck_round_hvzk d₂ P₂ i).auxHVZK (Aux := Aux))

end SumcheckProduct

end CslibFrontierTests.InteractiveReduction
