/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LWE.Module.Seeded
import CslibFrontier.Crypto.Computational.Quantum
import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.FinCases

/-! Usability clients for `CslibFrontier.Crypto.Computational.LWE.Module.Seeded`:
* source-shaped augmented Hashed Module-LWE / ML-KEM CBD client with separate secret and error
  widths (including `MLKEM.mlkem512`), both matrix orientations, and one shared short secret;
* positive uniform-mod-2 CBD ideality;
* checked fixtures detecting a transpose error and an incorrectly resampled secret;
* growing-width native quantum distinguisher (`UniformOracleCircuitFamily` consumed through
  `Cslib.Crypto.NativeQuantum.test` and `PMF.bind`) separating the zero-expander, zero-noise
  seeded law from the ideal product law with exact advantage `1 / 2`.

These tests do not identify independent ideal CBD draws with seeded PRF outputs or assert any
hardness or security reduction. -/

-- Test file contains only private helpers and unnamed checked examples.
set_option linter.privateModule false

namespace CslibFrontierTests.SeededModuleLWE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Quantum Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Source-shaped ML-KEM / augmented Hashed Module-LWE client -/

/-- The public seed and the independent extra row in the augmented hashed experiment
([Almeida et al.][AlmeidaEtAl2024], §4.1, Figure 2, pp. 8–9). -/
private structure PublicSeed (Seed : Type) (k n q : ℕ) where
  seed : Seed
  row : Fin k → Fin n → ZMod q

private noncomputable def publicSeedLaw {Seed : Type} (k n q : ℕ) [NeZero q]
    (seedLaw : PMF Seed) : PMF (PublicSeed Seed k n q) := do
  let seed ← seedLaw
  let row ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
  return ⟨seed, row⟩

private def augmentedMatrix {Seed : Type} {k n q : ℕ}
    (expand : Seed → Matrix (Fin k) (Fin k) (Fin n → ZMod q)) (transpose : Bool)
    (s : PublicSeed Seed k n q) : Matrix (Fin (k + 1)) (Fin k) (Fin n → ZMod q) :=
  Fin.cons s.row (if transpose then (expand s.seed).transpose else expand s.seed)

/-- Independent CBD secret and error widths remain separate parameters so ML-KEM-512's distinct
widths (`η₁ = 3`, `η₂ = 2`) are expressible. The first target coordinate is the extra scalar
product; the remaining coordinates are the module target. -/
private noncomputable def augmentedCBDLaw {Seed : Type} {k n q : ℕ} [NeZero q]
    (seedLaw : PMF Seed) (expand : Seed → Matrix (Fin k) (Fin k) (Fin n → ZMod q))
    (transpose : Bool) (secretWidth errorWidth : ℕ) :=
  ModuleLWE.seededSampleLaw (publicSeedLaw k n q seedLaw) (augmentedMatrix expand transpose)
    (ProbComp.eval (MLKEM.sampleVecCBD k n q secretWidth))
    (ProbComp.eval (MLKEM.sampleVecCBD (k + 1) n q errorWidth))

private theorem augmentedCBDLaw_eq {Seed : Type} {k n q : ℕ} [NeZero q]
    (seedLaw : PMF Seed) (expand : Seed → Matrix (Fin k) (Fin k) (Fin n → ZMod q))
    (transpose : Bool) (secretWidth errorWidth : ℕ) :
    augmentedCBDLaw seedLaw expand transpose secretWidth errorWidth = (do
      let seed ← seedLaw
      let row ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let secret ← ProbComp.eval (MLKEM.sampleVecCBD k n q secretWidth)
      let scalarError ← ProbComp.eval (MLKEM.samplePolyCBD n q errorWidth)
      let error ← ProbComp.eval (MLKEM.sampleVecCBD k n q errorWidth)
      return (⟨seed, row⟩,
        Fin.cons ((∑ j, negacyclicMul (row j) (secret j)) + scalarError)
          (ModuleLWE.sample (if transpose then (expand seed).transpose else expand seed)
            secret error))) := by
  have hs (sd : PublicSeed Seed k n q) (secret : Fin k → Fin n → ZMod q)
      (scalarError : Fin n → ZMod q) (error : Fin k → Fin n → ZMod q) :
      ModuleLWE.sample (augmentedMatrix expand transpose sd) secret
          (Fin.cons scalarError error) =
        Fin.cons ((∑ j, negacyclicMul (sd.row j) (secret j)) + scalarError)
          (ModuleLWE.sample (if transpose then (expand sd.seed).transpose else expand sd.seed)
            secret error) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [augmentedCBDLaw, ModuleLWE.seededSampleLaw, publicSeedLaw,
    MLKEM.sampleVecCBD, OracleComp.replicateFin_succ, ProbComp.eval_bind,
    ProbComp.eval_map, pmf_norm, Function.comp_def, hs]

-- ML-KEM-512's distinct CBD widths (`η₁ = 3`, `η₂ = 2`) directly instantiate the source-shaped
-- augmented joint `(v, u)` law with one shared short secret.
example {Seed : Type} (seedLaw : PMF Seed)
    (expand : Seed → Matrix (Fin MLKEM.mlkem512.k) (Fin MLKEM.mlkem512.k)
      (Fin MLKEM.mlkem512.n → ZMod MLKEM.mlkem512.q)) (transpose : Bool) :
    let _ : NeZero MLKEM.mlkem512.q := ⟨by decide⟩
    augmentedCBDLaw seedLaw expand transpose MLKEM.mlkem512.η₁ MLKEM.mlkem512.η₂ = (do
      let seed ← seedLaw
      let row ← PMF.uniformOfFintype
        (Fin MLKEM.mlkem512.k → Fin MLKEM.mlkem512.n → ZMod MLKEM.mlkem512.q)
      let secret ← ProbComp.eval
        (MLKEM.sampleVecCBD MLKEM.mlkem512.k MLKEM.mlkem512.n MLKEM.mlkem512.q 3)
      let scalarError ← ProbComp.eval
        (MLKEM.samplePolyCBD MLKEM.mlkem512.n MLKEM.mlkem512.q 2)
      let error ← ProbComp.eval
        (MLKEM.sampleVecCBD MLKEM.mlkem512.k MLKEM.mlkem512.n MLKEM.mlkem512.q 2)
      return (⟨seed, row⟩,
        Fin.cons ((∑ j, negacyclicMul (row j) (secret j)) + scalarError)
          (ModuleLWE.sample (if transpose then (expand seed).transpose else expand seed)
            secret error))) := by
  let _ : NeZero MLKEM.mlkem512.q := ⟨by decide⟩
  exact augmentedCBDLaw_eq seedLaw expand transpose 3 2

/-! ### Positive uniform-mod-2 CBD ideality -/

private theorem cbd_one_mod_two :
    (ProbComp.eval (ProbComp.sampleCenteredBinomial 1)).map (fun z : ℤ => (z : ZMod 2)) =
      PMF.uniformOfFintype (ZMod 2) := by
  rw [ProbComp.eval_sampleCenteredBinomial]
  simp only [BitString.uniformList_succ, BitString.uniformList_zero, pmf_norm]
  apply PMF.ext
  intro z
  simp only [PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, PMF.pure_apply]
  have hf : ([false].count true : ℤ) = 0 := rfl
  have ht : ([true].count true : ℤ) = 1 := rfl
  simp only [hf, ht]
  have hz : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hm : (-1 : ZMod 2) = 1 := rfl
  have hh : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by
    rw [← add_mul, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  rcases hz with rfl | rfl <;> norm_num
  · exact hh
  · rw [ite_eq_left hm.symm]
    exact hh

private theorem vecCBD_one_mod_two (k n : ℕ) :
    ProbComp.eval (MLKEM.sampleVecCBD k n 2 1) =
      PMF.uniformOfFintype (Fin k → Fin n → ZMod 2) := by
  have hpoly : ProbComp.eval (MLKEM.samplePolyCBD n 2 1) =
      PMF.uniformOfFintype (Fin n → ZMod 2) := by
    simp only [MLKEM.samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure]
    change (ProbComp.eval (OracleComp.replicateFin n (ProbComp.sampleCenteredBinomial 1))).map
      (fun coeffs i => (coeffs i : ZMod 2)) = _
    rw [← ProbComp.eval_replicateFin_map_coords, ProbComp.eval_replicateFin]
    simp only [ProbComp.eval_map]
    change (PMF.pi fun _ : Fin n =>
      (ProbComp.eval (ProbComp.sampleCenteredBinomial 1)).map (fun z : ℤ => (z : ZMod 2))) = _
    rw [cbd_one_mod_two, PMF.pi_uniformOfFintype]
  simp only [MLKEM.sampleVecCBD, ProbComp.eval_replicateFin, hpoly, PMF.pi_uniformOfFintype]

-- Positive uniform-mod-2 CBD example: CBD width 1 yields exact ideality for either orientation and
-- every secret width.
example {Seed : Type} {k n : ℕ} (seedLaw : PMF Seed)
    (expand : Seed → Matrix (Fin k) (Fin k) (Fin n → ZMod 2))
    (transpose : Bool) (secretWidth : ℕ) :
    augmentedCBDLaw seedLaw expand transpose secretWidth 1 = (do
      let sd ← publicSeedLaw k n 2 seedLaw
      let target ← PMF.uniformOfFintype (Fin (k + 1) → Fin n → ZMod 2)
      return (sd, target)) := by
  rw [augmentedCBDLaw, vecCBD_one_mod_two, ModuleLWE.seededSampleLaw_uniform_error]

/-! ### Regression fixtures: transpose error and resampled secret -/

private def nonSymmetricMatrix : Matrix (Fin 2) (Fin 2) (Fin 1 → ZMod 5) :=
  !![![0], ![1]; ![0], ![0]]

-- Fixture detecting a transpose error on the deterministic sample and the seeded sample law.
example : ModuleLWE.sample nonSymmetricMatrix ![![1], ![0]] 0 = ![![0], ![0]] ∧
    ModuleLWE.sample nonSymmetricMatrix.transpose ![![1], ![0]] 0 = ![![0], ![1]] := by
  decide

example :
    ModuleLWE.seededSampleLaw (PMF.pure (⟨(), 0⟩ : PublicSeed Unit 2 1 5))
      (augmentedMatrix (fun _ => nonSymmetricMatrix) false)
      (PMF.pure ![![1], ![0]]) (PMF.pure 0) ≠
    ModuleLWE.seededSampleLaw (PMF.pure (⟨(), 0⟩ : PublicSeed Unit 2 1 5))
      (augmentedMatrix (fun _ => nonSymmetricMatrix) true)
      (PMF.pure ![![1], ![0]]) (PMF.pure 0) := by
  simp only [ModuleLWE.seededSampleLaw_pure]
  intro h
  have hne :
      ModuleLWE.sample (augmentedMatrix (fun _ => nonSymmetricMatrix) false
          (⟨(), 0⟩ : PublicSeed Unit 2 1 5)) ![![1], ![0]] 0 ≠
        ModuleLWE.sample (augmentedMatrix (fun _ => nonSymmetricMatrix) true
          (⟨(), 0⟩ : PublicSeed Unit 2 1 5)) ![![1], ![0]] 0 := by
    decide
  have hp := congrArg (fun p => p (⟨(), 0⟩, ModuleLWE.sample
    (augmentedMatrix (fun _ => nonSymmetricMatrix) false ⟨(), 0⟩) ![![1], ![0]] 0)) h
  simp [PMF.pure_apply, hne] at hp

private noncomputable def bitSecretLaw : PMF (Fin 1 → Fin 1 → ZMod 2) :=
  (PMF.uniformOfFintype Bool).map (fun b : Bool => fun _ _ => if b then 1 else 0)

private noncomputable def correlatedLaw :=
  ModuleLWE.seededSampleLaw (PMF.pure (⟨(), 1⟩ : PublicSeed Unit 1 1 2))
    (augmentedMatrix (fun _ => 1) false) bitSecretLaw (PMF.pure 0)

private theorem correlatedTarget (b : Bool) :
    ModuleLWE.sample (augmentedMatrix (fun _ : Unit => 1) false
        (⟨(), 1⟩ : PublicSeed Unit 1 1 2)) (fun _ _ => if b then 1 else 0) 0 =
      fun _ _ => if b then 1 else 0 := by
  cases b <;> decide

-- Fixture detecting an incorrectly resampled secret: with one shared secret the scalar and vector
-- targets always agree, whereas resampling the secret drops agreement mass to `1 / 2`.
example : correlatedLaw.map (fun view => decide (view.2 0 0 = view.2 1 0)) =
    PMF.pure true := by
  simp only [correlatedLaw, ModuleLWE.seededSampleLaw, bitSecretLaw,
    pmf_norm, Function.comp_def, correlatedTarget, decide_true, PMF.bind_const]

example : ((do
    let first ← correlatedLaw
    let second ← correlatedLaw
    return decide (first.2 0 0 = second.2 1 0)) : Game) true = (2 : ℝ≥0∞)⁻¹ := by
  simp only [correlatedLaw, ModuleLWE.seededSampleLaw, bitSecretLaw,
    pmf_norm, Function.comp_def, correlatedTarget]
  norm_num [pmf_norm, PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

/-! ### Native growing-width quantum distinguisher client -/

private theorem vecCBD_zero (k n q : ℕ) :
    ProbComp.eval (MLKEM.sampleVecCBD k n q 0) = PMF.pure 0 := by
  have hp : ProbComp.eval (MLKEM.samplePolyCBD n q 0) = PMF.pure 0 := by
    simp only [MLKEM.samplePolyCBD, ProbComp.sampleCenteredBinomial_zero,
      OracleComp.replicateFin_eq_pi, ProbComp.eval_bind, ProbComp.eval_pi_pure,
      ProbComp.eval_pure, PMF.pure_bind, Int.cast_zero]
    rfl
  rw [MLKEM.sampleVecCBD, OracleComp.replicateFin_eq_pi]
  calc
    _ = ProbComp.eval (OracleComp.pi (fun _ : Fin k => (pure 0 : ProbComp (Fin n → ZMod q)))) :=
      ProbComp.eval_pi_congr fun _ => by simpa using hp
    _ = _ := by rw [ProbComp.eval_pi_pure]; rfl

private theorem phase_sq : Gate.ctrlPhase 1 * Gate.ctrlPhase 1 =
    Gate.hadamard * Gate.not * Gate.hadamard := by
  apply Subtype.ext
  have hs : (Gate.ctrlPhase 1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.diagonal (fun x => if x 0 then Complex.I else 1) := by
    ext y x
    by_cases h : y = x
    · subst y
      simpa [Matrix.diagonal_apply, Fin.forall_fin_one] using
        Gate.ctrlPhase_cond_apply 1 false x x
    · simpa [Matrix.diagonal_apply, h] using Gate.ctrlPhase_cond_apply 1 false y x
  rw [Submonoid.coe_mul, hs, Matrix.diagonal_mul_diagonal,
    Gate.hadamard_mul_not_mul_hadamard]
  congr 1
  funext x
  cases x 0 <;> simp

private theorem hadamard_phase_sq_hadamard :
    Gate.hadamard * (Gate.ctrlPhase 1 * Gate.ctrlPhase 1) * Gate.hadamard = Gate.not := by
  rw [phase_sq]
  simp only [← mul_assoc, Gate.hadamard_mul_self, one_mul]
  rw [mul_assoc, Gate.hadamard_mul_self, mul_one]

private theorem eval_phase_flip {m t : ℕ} (ht : t < m) (ψ : Qubits m) :
    (Circuit.ofPhaseCodes m
      [⟨false, ⟨true, t, []⟩⟩, ⟨true, ⟨false, t, []⟩⟩,
        ⟨true, ⟨false, t, []⟩⟩, ⟨false, ⟨true, t, []⟩⟩]).eval ψ =
      (Circuit.ofCodes m [⟨false, t, []⟩]).eval ψ := by
  let e : Fin 1 ↪ Fin m := ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩
  have hs : (PlacedGate.ctrlPhase false e).matrix = place e (Gate.ctrlPhase 1) := rfl
  simp only [Circuit.ofPhaseCodes, Circuit.ofCodes, List.filterMap_cons,
    PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, ht, ↓reduceDIte,
    List.filterMap_nil, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval]
  change unitaryEquiv (place e Gate.hadamard)
    (unitaryEquiv (PlacedGate.ctrlPhase false e).matrix
      (unitaryEquiv (PlacedGate.ctrlPhase false e).matrix
        (unitaryEquiv (place e Gate.hadamard) ψ))) = unitaryEquiv (place e Gate.not) ψ
  rw [hs, ← unitaryEquiv_mul, ← unitaryEquiv_mul, ← unitaryEquiv_mul,
    ← map_mul, ← map_mul, ← map_mul]
  rw [mul_assoc Gate.hadamard (Gate.ctrlPhase 1) (Gate.ctrlPhase 1),
    hadamard_phase_sq_hadamard]

/-- Phase interference `H S S H` on the first classical payload wire, followed by the existing
three-CNOT swap to output qubit `0`. -/
private abbrev description (n ℓ : ℕ) : OracleCircuitDescription where
  width := 2 * n + 1 + ℓ + 1
  queryWidth := 0
  responseWidth := 0
  quantumInputWidth := 0
  outputWidth := 1
  instructions :=
    [.gate ⟨false, ⟨true, 2 * n + 1, []⟩⟩, .gate ⟨true, ⟨false, 2 * n + 1, []⟩⟩,
      .gate ⟨true, ⟨false, 2 * n + 1, []⟩⟩, .gate ⟨false, ⟨true, 2 * n + 1, []⟩⟩] ++
      (GateCode.swapCodes (2 * n + 1)).map (fun g => .gate ⟨false, g⟩)

private theorem polyTime_description : ComputableInPolyTime
    (fun s : OracleInputSize => description s.securityParameter s.classicalInputLength)
    encOracleInputSize encOracleCircuitDescription := by
  dsimp only [description, GateCode.swapCodes, GateCode.swapWireCodes, List.map]
  fun_prop

private theorem wellFormed_description (n ℓ : ℕ) :
    (description n ℓ).WellFormed ⟨n, ℓ⟩ := by
  refine ⟨by dsimp only [description]; omega, by dsimp only [description]; omega,
    by dsimp only [description]; omega, ?_⟩
  intro g hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hg
  rcases hg with (rfl | rfl | rfl | rfl) | ⟨c, hc, rfl⟩
  · simp [OracleGateCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed]
  · simp [OracleGateCode.WellFormed, PhaseGateCode.WellFormed]
  · simp [OracleGateCode.WellFormed, PhaseGateCode.WellFormed]
  · simp [OracleGateCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed]
  · exact (GateCode.isClassical_swapCodes (N := 2 * n + 1 + ℓ + 1)
      (by omega) (by omega) c hc).2

private abbrev family : UniformOracleCircuitFamily :=
  ⟨description, by exact polyTime_description, by exact wellFormed_description⟩

example (n ℓ : ℕ) : (family.description n ℓ).width = 2 * n + ℓ + 2 ∧
    (family.description n ℓ).instructions.gateCount = 7 ∧
    (family.description n ℓ).instructions.queryCount = 0 := by
  refine ⟨?_, rfl, rfl⟩
  change 2 * n + 1 + ℓ + 1 = _
  omega

private theorem eval_description (n ℓ : ℕ) (H : (Fin 0 → Bool) → Fin 0 → Bool)
    (ψ : Qubits (2 * n + 1 + ℓ + 1)) :
    (OracleCircuit.toCircuit _ H (description n ℓ).instructions).eval ψ =
      (Circuit.ofCodes _ (⟨false, 2 * n + 1, []⟩ ::
        GateCode.swapCodes (2 * n + 1))).eval ψ := by
  have hc : (description n ℓ).instructions =
      ([⟨false, ⟨true, 2 * n + 1, []⟩⟩, ⟨true, ⟨false, 2 * n + 1, []⟩⟩,
        ⟨true, ⟨false, 2 * n + 1, []⟩⟩, ⟨false, ⟨true, 2 * n + 1, []⟩⟩] :
          List PhaseGateCode).map OracleGateCode.gate ++
      ((GateCode.swapCodes (2 * n + 1)).map (fun g => ⟨false, g⟩)).map OracleGateCode.gate := rfl
  rw [hc, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_map_gate,
    OracleCircuit.toCircuit_map_gate, Circuit.ofPhaseCodes_map, Circuit.eval_append,
    eval_phase_flip (by omega), ← Circuit.eval_append, ← Circuit.ofCodes_append]
  rfl

private theorem classical_description (n ℓ : ℕ) :
    GateCode.IsClassical (2 * n + 1 + ℓ + 1)
      (⟨false, 2 * n + 1, []⟩ :: GateCode.swapCodes (2 * n + 1)) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · exact GateCode.isClassical_swapCodes (by omega) (by omega) g hg

private theorem output_family (n : ℕ) (b : Bool) (rest : List Bool)
    (H : (Fin 0 → Bool) → Fin 0 → Bool) :
    family.output n (b :: rest) H (ket fun _ => false) (norm_ket _) = PMF.pure [!b] := by
  rw [UniformOracleCircuitFamily.output_eq]
  have hrun : family.run n (b :: rest) H (ket fun _ => false) =
      ket (GateCode.classicalRun
        (⟨false, 2 * n + 1, []⟩ :: GateCode.swapCodes (2 * n + 1))
        (inputState (2 * n + 1 + (b :: rest).length + 1)
          (encProd encUnary encBits (n, b :: rest)))) := by
    rw [UniformOracleCircuitFamily.run_apply, eval_description,
      UniformOracleCircuitFamily.initialState_ket]
    simp only [List.ofFn_zero, List.append_nil]
    exact Circuit.eval_ofCodes_ket (classical_description n (b :: rest).length) _
  simp only [hrun, measureOut_ket]
  apply congrArg PMF.pure
  change [GateCode.classicalRun _ _ ⟨0, by omega⟩] = [!b]
  apply congrArg List.singleton
  let y := GateCode.classicalRun
    (⟨false, 2 * n + 1, []⟩ :: GateCode.swapCodes (2 * n + 1))
    (inputState (2 * n + 1 + (b :: rest).length + 1)
      (encProd encUnary encBits (n, b :: rest)))
  change y ⟨0, _⟩ = !b
  rw [← readBit_of_lt y (by omega : 0 < 2 * n + 1 + (b :: rest).length + 1)]
  dsimp only [y]
  rw [GateCode.classicalRun_cons,
    GateCode.readBit_classicalRun_swapCodes (by omega) (by omega),
    GateCode.readBit_classicalStep]
  simp only [List.all_nil, Bool.and_true]
  rw [readBit_inputState (by simp)]
  simp [encProd_apply, encUnary_apply, encBits_apply]

private def targetBitEquiv : (Fin 1 → Fin 1 → ZMod 2) ≃ Bool :=
  (Equiv.funUnique (Fin 1) (Fin 1 → ZMod 2)).trans
    ((Equiv.funUnique (Fin 1) (ZMod 2)).trans finTwoEquiv)

private def challengeWord (view : Bool × (Fin 1 → Fin 1 → ZMod 2)) : List Bool :=
  [targetBitEquiv view.2, view.1]

example : Function.Injective challengeWord := by
  intro a b h
  have he : a.2 = b.2 ∧ a.1 = b.1 := by simpa [challengeWord] using h
  exact Prod.ext he.2 he.1

private theorem nativeTest_challengeWord (n : ℕ) (view : Bool × (Fin 1 → Fin 1 → ZMod 2)) :
    NativeQuantum.test family n (challengeWord view) = PMF.pure (!(targetBitEquiv view.2)) := by
  rw [NativeQuantum.test_eq, challengeWord, output_family, PMF.pure_map]
  rfl

private noncomputable def realLaw : PMF (Bool × (Fin 1 → Fin 1 → ZMod 2)) :=
  ModuleLWE.seededSampleLaw (PMF.uniformOfFintype Bool)
    (fun _ => (0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)))
    (PMF.pure 0) (PMF.pure 0)

-- The zero-noise law is also the actual ideal CBD sampler at width zero.
example : ModuleLWE.seededSampleLaw (PMF.uniformOfFintype Bool)
    (fun _ => (0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)))
    (ProbComp.eval (MLKEM.sampleVecCBD 1 1 2 0))
    (ProbComp.eval (MLKEM.sampleVecCBD 1 1 2 0)) = realLaw := by
  rw [vecCBD_zero]
  rfl

private noncomputable def idealLaw : PMF (Bool × (Fin 1 → Fin 1 → ZMod 2)) := do
  let seed ← PMF.uniformOfFintype Bool
  let target ← PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 2)
  return (seed, target)

-- Exact advantage `1 / 2` for every security parameter `n`, consuming `seededSampleLaw` and the
-- ideal product directly through `NativeQuantum.test` and ordinary `PMF.bind`.
example (n : ℕ) :
    Game.advantage
      (realLaw.bind (fun view => NativeQuantum.test family n (challengeWord view)))
      (idealLaw.bind (fun view => NativeQuantum.test family n (challengeWord view))) =
      (1 / 2 : ℝ≥0) := by
  have hreal :
      realLaw.bind (fun view => NativeQuantum.test family n (challengeWord view)) =
        PMF.pure true := by
    simp only [realLaw, ModuleLWE.seededSampleLaw_zero_expand, pmf_norm, nativeTest_challengeWord]
    change (PMF.uniformOfFintype Bool).bind (fun _ => PMF.pure true) = _
    exact PMF.bind_const _ _
  have hideal :
      idealLaw.bind (fun view => NativeQuantum.test family n (challengeWord view)) =
        PMF.uniformOfFintype Bool := by
    simp only [idealLaw, pmf_norm, nativeTest_challengeWord, PMF.bind_const]
    change (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 2)).map
      (targetBitEquiv.trans Bool.involutive_not.toPerm) = _
    exact PMF.uniformOfFintype_map_equiv _
  rw [hreal, hideal, Game.advantage_pure_true_left]
  norm_num [Game.failProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

end CslibFrontierTests.SeededModuleLWE
