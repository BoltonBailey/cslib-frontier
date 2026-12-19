/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.Plonk.Concrete
import CslibFrontier.Crypto.Protocols.Plonk.PermutationArgument
import CslibFrontierTests.Crypto.KZG
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses for PLONK Univariate PIOP and KZG Compilation

External-module tests for `CslibFrontier.Crypto.Protocols.Plonk` (compiled without `import all`):

1. **Concrete 2-gate circuit witness over `ZMod 13` (`testPairing`, `n = 4`, `ω = 5`, `tSrs = 12`,
   `τ = 2`)**: verifies `IsPrimitiveRoot 5 4`, injectivity of coset tags `k = ![1, 2, 4]`,
   nontrivial copy permutation `σ`, `PlonkSat C w`, a copy-only violation `PlonkGateSat C wBadCopy ∧
   ¬ PlonkCopySat C wBadCopy`, `plonkPIOP_complete`, and `plonkKZG_complete` at nonzero challenge
   `ch = ⟨1, 3, 3, 6⟩` (`β = 1 ≠ 0`).
2. **Concrete `< 1` soundness witness over `ZMod 37` (`n = 4`, `ω = 6`, `k = ![1, 2, 3]`)**:
   instantiates `plonkPIOP_sound_le` (`30 / 37 < 1`) and `plonkKZG_escape_prob_le` (`31 / 37 < 1`)
   on an unsatisfiable witness against a concrete 4-gate circuit.
3. **Concrete forged-opening trapdoor extraction and tampered-proof rejection**: constructs a
   verifying proof with forged `Z(0) = 1` against the zero polynomial commitment at `p = 13, τ = 2`
   and confirms that `plonkKZGExtract` extracts the shifted trapdoor `(0, 2⁻¹ • g₀)`, alongside a
   tampered proof rejected by `plonkKZGVerify`.
4. **Concrete `Game` completeness, soundness, asymptotic recovery, and sharpness witnesses
   (`Plonk.Concrete`)**: instantiates `Game.IndistinguishableWithin`, `Game.SuccWithin`,
   cheat-probability decompositions, asymptotic `Game.Indistinguishable` recovery, `n = 0` domain
   vacuity, small-field (`ZMod 13`, `ZMod 7`) PIOP sharpness, `ZMod 13` SRS-short and adaptive
   pre-batching refutations, and trapdoor-extraction non-vacuity.
5. **General `m = 4`-column permutation argument (`Plonk.PermutationArgument`) over `ZMod 17`**:
   completeness (`≤ 8 / 17 < 1`), adaptive soundness (`≤ 8 / 17 < 1`), colliding coset-shift
   forgery (`Game.advantage = 1`), and dropped boundary-check forgery (`Z ≡ 0`, `= 1`).
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.Protocols.PolynomialIOP Cslib.Crypto.Protocols.Plonk
open Cslib.Probability CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG
open scoped ENNReal NNReal

private abbrev p13 : PrimeDesc := ⟨13, by decide⟩
private abbrev p37 : PrimeDesc := ⟨37, by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem isPrimitiveRoot_5_zmod13 : IsPrimitiveRoot (5 : ZMod 13) 4 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (5 : ZMod 13) ^ (l % 4) = 1 := by
    have hpow : (5 : ZMod 13) ^ l = ((5 : ZMod 13) ^ 4) ^ (l / 4) * (5 : ZMod 13) ^ (l % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (5 : ZMod 13) ^ 4 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 4, (5 : ZMod 13) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 4, Nat.mod_lt l (by decide)⟩ hmod)

private theorem isPrimitiveRoot_6_zmod37 : IsPrimitiveRoot (6 : ZMod 37) 4 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (6 : ZMod 37) ^ (l % 4) = 1 := by
    have hpow : (6 : ZMod 37) ^ l = ((6 : ZMod 37) ^ 4) ^ (l / 4) * (6 : ZMod 37) ^ (l % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (6 : ZMod 37) ^ 4 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 4, (6 : ZMod 37) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 4, Nat.mod_lt l (by decide)⟩ hmod)

/-- Concrete 2-gate PLONK circuit `(x + y) * x = z` padded to `n = 4` over `ZMod 13` with
`ω = 5`, disjoint coset shifts `k = ![1, 2, 4]`, nontrivial copy permutation
`σ = swap (2, 0) (0, 1) * swap (0, 0) (1, 1)`, witness `x = 3, y = 4, z = 8`, nonzero challenge
`β = 1`, and a copy-only failing witness `wBadCopy`. -/
example :
    let ω : ZMod 13 := 5
    let k : Fin 3 → ZMod 13 := ![1, 2, 4]
    let σ : Equiv.Perm (Fin 3 × Fin 4) :=
      Equiv.swap (2, 0) (0, 1) * Equiv.swap (0, 0) (1, 1)
    let C : PlonkCircuit (ZMod 13) 4 :=
      { qL := ![1, 0, 0, 0], qR := ![1, 0, 0, 0], qO := ![-1, -1, 0, 0]
        qM := ![0, 1, 0, 0], qC := ![0, 0, 0, 0], σ := σ }
    let w : PlonkWitness (ZMod 13) 4 :=
      { a := ![3, 7, 0, 0], b := ![4, 3, 0, 0], c := ![7, 8, 0, 0] }
    let wBadCopy : PlonkWitness (ZMod 13) 4 :=
      { a := ![3, 2, 0, 0], b := ![4, 5, 0, 0], c := ![7, 10, 0, 0] }
    let srs := KZGSRS.setup testPairing p13 12 (2 : ZMod 13)
    let ch : GrandProdChallenges (ZMod 13) := ⟨1, 3, 3, 6⟩
    IsPrimitiveRoot ω 4 ∧ Function.Injective (tag (n := 4) k ω) ∧ C.σ (2, 0) ≠ (2, 0) ∧
      PlonkSat C w ∧ PlonkGateSat C wBadCopy ∧ ¬ PlonkCopySat C wBadCopy ∧
      ((X ^ 4 - 1) ∣
        plonkAggPoly C k ω (subgroupInterp 4 ω w.a) (subgroupInterp 4 ω w.b)
          (subgroupInterp 4 ω w.c) (plonkGrandProd k ω C.σ w ch.β ch.γ) ch.β ch.γ ch.α) ∧
      plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω (plonkKZGPreprocess srs C k ω)
        (plonkKZGProve srs C k ω w ch (fun _ => 1)) ch (fun _ => 1) = true := by
  intro ω k σ C w wBadCopy srs ch
  have hω : IsPrimitiveRoot ω 4 := isPrimitiveRoot_5_zmod13
  have hinj : Function.Injective (tag (n := 4) k ω) := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq (by decide)
  have hσ_nt : C.σ (2, 0) ≠ (2, 0) := by decide
  have hgate : PlonkGateSat C w := by decide
  have hcopy : PlonkCopySat C w := by decide
  have hbad_gate : PlonkGateSat C wBadCopy := by decide
  have hbad_copy : ¬ PlonkCopySat C wBadCopy := by decide
  have hden : ∀ p : Fin 3 × Fin 4, wireVal w p + ch.β * tag k ω (C.σ p) + ch.γ ≠ 0 := by decide
  have hpiop := (plonkPIOP_complete C k hω w hgate hcopy ch.β ch.γ ch.α hden).1
  have hkzg := plonkKZG_complete (P := testPairing) (desc := p13) (tSrs := 12) (by decide)
    (2 : ZMod 13) C k hω w hgate hcopy ch (fun _ => 1) hden
  exact ⟨hω, hinj, hσ_nt, ⟨hgate, hcopy⟩, hbad_gate, hbad_copy, hpiop, hkzg⟩

/-- Non-vacuous `< 1` soundness witness over `ZMod 37` (`n = 4`, `ω = 6`, `k = ![1, 2, 3]`):
the PIOP bound `30 / 37` and KZG escape bound `31 / 37` are both strictly less than `1`. -/
example :
    let ω : ZMod 37 := 6
    let k : Fin 3 → ZMod 37 := ![1, 2, 3]
    let C : PlonkCircuit (ZMod 37) 4 :=
      { qL := ![0, 0, 0, 0], qR := ![0, 0, 0, 0], qO := ![0, 0, 0, 0]
        qM := ![0, 0, 0, 0], qC := ![1, 0, 0, 0], σ := Equiv.refl _ }
    let srs := KZGSRS.setup testPairing p37 12 (2 : ZMod 37)
    let pf0 : PlonkKZGProof (ZMod 37) (ZMod 37) :=
      { comA := kzgCommit srs 0, comB := kzgCommit srs 0, comC := kzgCommit srs 0
        comZ := kzgCommit srs 0, comT := kzgCommit srs 0
        evalA := 0, evalB := 0, evalC := 0, evalZ := 0, evalT := 0
        evalQL := 0, evalQR := 0, evalQM := 0, evalQO := 0, evalQC := 0
        evalSσ := fun _ => 0, evalZω := 0, πζ := 0, πZω := 0 }
    (PMF.uniformOfFintype (GrandProdChallenges (ZMod 37))).toOuterMeasure
        {ch | plonkPIOPVerify C k ω 0 0 0 0 0 ch = true} < 1 ∧
      (PMF.uniformOfFintype (GrandProdChallenges (ZMod 37) × (Fin 13 → ZMod 37))).toOuterMeasure
        {x | plonkKZGEscape (P := testPairing) (desc := p37) (tSrs := 12) (2 : ZMod 37) C k ω
          0 0 0 (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => pf0) (fun _ _ => 0) x} < 1 := by
  intro ω k C srs pf0
  have hω : IsPrimitiveRoot ω 4 := isPrimitiveRoot_6_zmod37
  have hinj : Function.Injective (tag (n := 4) k ω) := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq (by decide)
  have hunsat : ¬ PlonkSat C
      ⟨fun i => (0 : (ZMod 37)[X]).eval (subgroupNodes 4 ω i),
        fun i => (0 : (ZMod 37)[X]).eval (subgroupNodes 4 ω i),
        fun i => (0 : (ZMod 37)[X]).eval (subgroupNodes 4 ω i)⟩ := by
    rintro ⟨hgate, _⟩
    have h0 := hgate 0
    simp [C] at h0
  have hpiop := plonkPIOP_sound_le C k hω hinj 0 0 0 (by simp) (by simp) (by simp)
    (fun _ _ => 0) (fun _ _ => by simp) (fun _ _ _ => 0) (fun _ _ _ => by simp) hunsat
  have hkzg := plonkKZG_escape_prob_le (P := testPairing) (desc := p37) (tSrs := 12) (by decide)
    (2 : ZMod 37) C k hω hinj 0 0 0 (by simp) (by simp) (by simp)
    (fun _ _ => 0) (fun _ _ => by simp) (fun _ _ _ => 0) (fun _ _ _ => by simp)
    (fun _ => pf0) (fun _ _ => 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hunsat
  have hlt30 : ((30 : ℕ) : ℝ≥0∞) / (37 : ℕ) < 1 :=
    (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 37))).mpr (by
      rw [one_mul]; exact_mod_cast (by decide : 30 < 37))
  have hlt31 : ((31 : ℕ) : ℝ≥0∞) / (37 : ℕ) < 1 :=
    (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 37))).mpr (by
      rw [one_mul]; exact_mod_cast (by decide : 31 < 37))
  exact ⟨lt_of_le_of_lt (by simpa [ZMod.card] using hpiop) hlt30,
    lt_of_le_of_lt (by simpa [p37] using hkzg) hlt31⟩

/-- Concrete forged-opening shifted-trapdoor extraction witness and tampered-proof rejection at
`p = 13, τ = 2`: forging `evalZω = 1` against `kzgCommit srs 0` at `ζ = 0` with
`πZω = -(2 : ZMod 13)⁻¹ • g₀` passes `plonkKZGVerify` and makes `plonkKZGExtract` return
`some (0, 2⁻¹ • g₀)`, while tampering `evalT := 1` causes `plonkKZGVerify` to reject. -/
example :
    let ω : ZMod 13 := 5
    let k : Fin 3 → ZMod 13 := ![1, 2, 4]
    let C : PlonkCircuit (ZMod 13) 4 :=
      { qL := fun _ => 0, qR := fun _ => 0, qO := fun _ => 0
        qM := fun _ => 0, qC := fun _ => 0, σ := Equiv.refl _ }
    let srs := KZGSRS.setup testPairing p13 12 (2 : ZMod 13)
    let g0 := testPairing.G₀.generator p13
    let pf : PlonkKZGProof (ZMod 13) (testPairing.G₀.Carrier p13) :=
      { comA := 0, comB := 0, comC := 0, comZ := 0, comT := 0
        evalA := 0, evalB := 0, evalC := 0, evalZ := 0, evalT := 0
        evalQL := 0, evalQR := 0, evalQM := 0, evalQO := 0, evalQC := 0
        evalSσ := fun _ => 0, evalZω := 1, πζ := 0, πZω := -(2 : ZMod 13)⁻¹ • g0 }
    let pfBad := { pf with evalT := 1 }
    plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω (plonkKZGPreprocess srs C k ω) pf
        ⟨0, 0, 0, 0⟩ (fun _ => 0) = true ∧
      plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω (plonkKZGPreprocess srs C k ω)
        pfBad ⟨0, 0, 0, 0⟩ (fun _ => 0) = false ∧
      ∃ z w, plonkKZGExtract srs C k ω 0 0 0 0 0 pf 0 (fun _ => 0) = some (z, w) ∧
        (2 : ZMod 13) ≠ z ∧ w = ((2 : ZMod 13) - z)⁻¹ • g0 ∧
        testPairing.pair p13 w (srs.g1Tau - z • testPairing.G₁.generator p13) =
          testPairing.GT.generator p13 := by
  intro ω k C srs g0 pf pfBad
  have hpair_forge :
      testPairing.pair p13 (-(1 : ZMod 13) • g0) (testPairing.G₁.generator p13) =
        testPairing.pair p13 (-(2 : ZMod 13)⁻¹ • g0)
          ((2 : ZMod 13) • testPairing.G₁.generator p13) := by
    have h1 : testPairing.pair p13 (-(1 : ZMod 13) • g0) (testPairing.G₁.generator p13) =
        (-1 : ZMod 13) • testPairing.GT.generator p13 := by
      simpa only [neg_smul, one_smul, mul_one] using
        testPairing.pair_smul_generator_smul_generator (d := p13) (-1 : ZMod 13) (1 : ZMod 13)
    have h2 : testPairing.pair p13 (-(2 : ZMod 13)⁻¹ • g0)
        ((2 : ZMod 13) • testPairing.G₁.generator p13) =
        (-(2 : ZMod 13)⁻¹ * 2) • testPairing.GT.generator p13 := by
      simpa only [neg_smul] using
        testPairing.pair_smul_generator_smul_generator (d := p13) (-(2 : ZMod 13)⁻¹) (2 : ZMod 13)
    have h3 : (-(2 : ZMod 13)⁻¹ * 2 : ZMod 13) = -1 := by
      rw [neg_mul, inv_mul_cancel₀ (by decide)]
    rw [h1, h2, h3]
  have hver : plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω
      (plonkKZGPreprocess srs C k ω) pf ⟨0, 0, 0, 0⟩ (fun _ => 0) = true := by
    rw [plonkKZGVerify_eq_true_iff]
    refine ⟨by simp [plonkKZGEvalCheck, pf], ?_, ?_⟩
    · rw [kzgVerifySingle_eq_true_iff]
      simp [pf]
    · rw [kzgVerifySingle_eq_true_iff]
      simpa only [pf, srs, KZGSRS.setup, zero_sub, mul_zero, zero_smul, sub_zero, one_smul,
        neg_smul] using hpair_forge
  have hrej : plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω
      (plonkKZGPreprocess srs C k ω) pfBad ⟨0, 0, 0, 0⟩ (fun _ => 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [plonkKZGVerify_eq_true_iff] at h
    have h0 : (0 : ZMod 13) = -1 := by simpa [plonkKZGEvalCheck, pfBad, pf] using h.1
    exact absurd h0 (by decide)
  refine ⟨hver, hrej, 0, (2 : ZMod 13)⁻¹ • g0, ?_, by decide, by simp, ?_⟩
  · have hopen0 : (kzgOpenSingle srs (0 : (ZMod 13)[X]) 0).proof = 0 := by
      simp [kzgOpenSingle, kzgQuotient, kzgCommit_zero]
    simp [plonkKZGExtract, pf, kzgExtractTrapdoor, hopen0]
  · simp only [srs, KZGSRS.setup, zero_smul, sub_zero]
    simpa only [g0, inv_mul_cancel₀ (by decide : (2 : ZMod 13) ≠ 0), one_smul] using
      testPairing.pair_smul_generator_smul_generator (d := p13) (2 : ZMod 13)⁻¹ (2 : ZMod 13)

private theorem tag_inj_37 :
    Function.Injective (tag (n := 4) ![1, 2, 3] (6 : ZMod 37)) := fun p q hpq => by
  fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq (by decide)

private theorem tsum_pure_inv_order (d : PrimeDesc) :
    (∑' desc : PrimeDesc, PMF.pure d desc * (testPairing.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal =
      (d.val : ℝ≥0)⁻¹ := by
  simp [ENNReal.toNNReal_inv]

/-- Concrete `Game` completeness (`12 / 13 < 1`) for `plonkPIOPVerifyGame`, `plonkKZGVerifyGame`,
`plonkPIOPHonestStrategy_witness`, `(plonkKZGHonestStrategy ...).toPIOPStrategy`, and the expected
inverse group order `(∑' desc, PMF.pure p13 desc * (order desc)⁻¹).toNNReal` on the `ZMod 13`
2-gate circuit. -/
example :
    let ω : ZMod 13 := 5
    let k : Fin 3 → ZMod 13 := ![1, 2, 4]
    let σ : Equiv.Perm (Fin 3 × Fin 4) :=
      Equiv.swap (2, 0) (0, 1) * Equiv.swap (0, 0) (1, 1)
    let C : PlonkCircuit (ZMod 13) 4 :=
      { qL := ![1, 0, 0, 0], qR := ![1, 0, 0, 0], qO := ![-1, -1, 0, 0]
        qM := ![0, 1, 0, 0], qC := ![0, 0, 0, 0], σ := σ }
    let w : PlonkWitness (ZMod 13) 4 :=
      { a := ![3, 7, 0, 0], b := ![4, 3, 0, 0], c := ![7, 8, 0, 0] }
    let CK : ∀ _ (desc : PrimeDesc), PlonkCircuit (ZMod (testPairing.G₀.order desc)) 4 :=
      fun _ _ =>
        { qL := ![1, 0, 0, 0], qR := ![1, 0, 0, 0], qO := ![-1, -1, 0, 0],
          qM := ![0, 1, 0, 0], qC := ![0, 0, 0, 0], σ := σ }
    let kK : ∀ _ (desc : PrimeDesc), Fin 3 → ZMod (testPairing.G₀.order desc) :=
      fun _ _ => ![1, 2, 4]
    let ωK : ∀ _ (desc : PrimeDesc), ZMod (testPairing.G₀.order desc) := fun _ _ => 5
    let wK : ∀ _ (desc : PrimeDesc), PlonkWitness (ZMod (testPairing.G₀.order desc)) 4 :=
      fun _ _ => { a := ![3, 7, 0, 0], b := ![4, 3, 0, 0], c := ![7, 8, 0, 0] }
    (plonkPIOPHonestStrategy C k ω w).witness ω = w ∧
      (plonkKZGHonestStrategy (KZGSRS.setup testPairing p13 12 (2 : ZMod 13))
        C k ω w).toPIOPStrategy = plonkPIOPHonestStrategy C k ω w ∧
      (∑' desc : PrimeDesc, PMF.pure p13 desc * (testPairing.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal =
        (13 : ℝ≥0)⁻¹ ∧
      Game.IndistinguishableWithin
        (plonkPIOPVerifyGame (F := fun _ => ZMod 13) (N := fun _ => 4)
          (fun _ => C) (fun _ => k) (fun _ => ω))
        (fun _ _ => PMF.pure true)
        (fun _ (_ : Unit) P => P = plonkPIOPHonestProver (F := fun _ => ZMod 13) (N := fun _ => 4)
          (fun _ => C) (fun _ => k) (fun _ => ω) (fun _ => w))
        (fun _ _ => (12 : ℝ≥0) / 13) ∧
      Game.IndistinguishableWithin
        (plonkKZGVerifyGame testPairing (fun _ => PMF.pure p13) (fun _ => 12) (fun _ => 4)
          CK kK ωK)
        (fun _ _ => PMF.pure true)
        (fun _ (_ : Unit) P => P = plonkKZGHonestProver testPairing (fun _ => 12) (fun _ => 4)
          CK kK ωK wK)
        (fun _ _ => (12 : ℝ≥0) / 13) := by
  intro ω k σ C w CK kK ωK wK
  have hω : IsPrimitiveRoot ω 4 := isPrimitiveRoot_5_zmod13
  have hsat : PlonkSat C w := ⟨by decide, by decide⟩
  have hexp := tsum_pure_inv_order p13
  have hpiop := indistinguishableWithin_plonkPIOPVerifyGame_valid (F := fun _ => ZMod 13)
    (N := fun _ => 4) (fun _ => C) (fun _ => k) (fun _ => ω)
    (Within := fun _ (_ : Unit) P => P = plonkPIOPHonestProver (F := fun _ => ZMod 13)
      (N := fun _ => 4) (fun _ => C) (fun _ => k) (fun _ => ω) (fun _ => w))
    fun m _ P hP => ⟨hω, fun st hst => ⟨w, hsat, by
      subst hP; simpa [plonkPIOPHonestProver] using hst⟩⟩
  have hkzg := indistinguishableWithin_plonkKZGVerifyGame_valid testPairing
    (fun _ => PMF.pure p13) (fun _ => 12) (fun _ => 4) CK kK ωK
    (Within := fun _ (_ : Unit) P => P = plonkKZGHonestProver testPairing (fun _ => 12)
      (fun _ => 4) CK kK ωK wK)
    fun m _ P hP => ⟨by decide, fun desc hdesc => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hdesc
      subst hdesc
      exact ⟨hω, fun τ st hst => ⟨wK m p13, hsat, by
        subst hP; simpa [plonkKZGHonestProver] using hst⟩⟩⟩
  refine ⟨plonkPIOPHonestStrategy_witness C k hω w, rfl, hexp, ?_, ?_⟩
  · simpa [ZMod.card] using hpiop
  · intro m r P hP
    refine (hkzg m r P hP).trans_eq ?_
    dsimp only
    rw [hexp, p13, div_eq_mul_inv]
    norm_num

/-- Concrete `< 1` `Game` soundness, escape, and batch-collision bounds over `ZMod 37`
(`30 / 37 < 1`, `31 / 37 < 1`, `1 / 37 < 1`). -/
example :
    let ω : ZMod 37 := 6
    let k : Fin 3 → ZMod 37 := ![1, 2, 3]
    let C : PlonkCircuit (ZMod 37) 4 :=
      { qL := ![0, 0, 0, 0], qR := ![0, 0, 0, 0], qO := ![0, 0, 0, 0],
        qM := ![0, 0, 0, 0], qC := ![1, 0, 0, 0], σ := Equiv.refl _ }
    let CK : ∀ _ (desc : PrimeDesc), PlonkCircuit (ZMod (testPairing.G₀.order desc)) 4 :=
      fun _ _ =>
        { qL := ![0, 0, 0, 0], qR := ![0, 0, 0, 0], qO := ![0, 0, 0, 0],
          qM := ![0, 0, 0, 0], qC := ![1, 0, 0, 0], σ := Equiv.refl _ }
    let kK : ∀ _ (desc : PrimeDesc), Fin 3 → ZMod (testPairing.G₀.order desc) :=
      fun _ _ => ![1, 2, 3]
    let ωK : ∀ _ (desc : PrimeDesc), ZMod (testPairing.G₀.order desc) := fun _ _ => 6
    let WithinPIOP : ℕ → Unit → PlonkPIOPProver (fun _ => ZMod 37) (fun _ => 4) → Prop :=
      fun m _ P => ∀ st ∈ (P.prove m).support, st.WithinDegree
    let WithinKZG : ℕ → Unit → PlonkKZGProver testPairing (fun _ => 12) (fun _ => 4) → Prop :=
      fun m _ P => ∀ desc ∈ (PMF.pure p37).support, ∀ τ,
        ∀ st ∈ (P.prove m desc (KZGSRS.setup testPairing desc 12 τ)).support,
          st.WithinDegree ∧ st.SRSDegreeBounded 12 ∧
            st.FaithfulCommitments (KZGSRS.setup testPairing desc 12 τ) ∧ st.CommitBeforeBatch
    Game.SuccWithin (plonkPIOPSoundnessGame (F := fun _ => ZMod 37) (N := fun _ => 4)
        (fun _ => C) (fun _ => k) (fun _ => ω)) WithinPIOP (fun _ _ => (30 : ℝ≥0) / 37) ∧
      Game.SuccWithin (plonkKZGBatchCollGame testPairing (fun _ => PMF.pure p37)
        (fun _ => 12) (fun _ => 4) CK kK ωK) WithinKZG (fun _ _ => (1 : ℝ≥0) / 37) ∧
      Game.SuccWithin (plonkKZGEscapeGame testPairing (fun _ => PMF.pure p37)
        (fun _ => 12) (fun _ => 4) CK kK ωK) WithinKZG (fun _ _ => (31 : ℝ≥0) / 37) := by
  intro ω k C CK kK ωK WithinPIOP WithinKZG
  have hω : IsPrimitiveRoot ω 4 := isPrimitiveRoot_6_zmod37
  have hexp := tsum_pure_inv_order p37
  have hpiop := succWithin_plonkPIOPSoundnessGame (F := fun _ => ZMod 37) (N := fun _ => 4)
    (fun _ => C) (fun _ => k) (fun _ => ω) (Within := WithinPIOP)
    fun m _ P hP => ⟨hω, tag_inj_37, hP⟩
  have hbc := succWithin_plonkKZGBatchCollGame testPairing (fun _ => PMF.pure p37)
    (fun _ => 12) (fun _ => 4) CK kK ωK
    (Within := WithinKZG) fun m _ P hP desc hdesc τ st hst => (hP desc hdesc τ st hst).2.2.2
  have hesc := succWithin_plonkKZGEscapeGame testPairing (fun _ => PMF.pure p37)
    (fun _ => 12) (fun _ => 4) CK kK ωK
    (Within := WithinKZG) fun m _ P hP =>
      ⟨by decide, fun desc hdesc => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hdesc
        subst hdesc
        exact ⟨hω, tag_inj_37, fun τ st hst =>
          ⟨(hP p37 (by simp) τ st hst).1, (hP p37 (by simp) τ st hst).2.2.1,
            (hP p37 (by simp) τ st hst).2.2.2⟩⟩⟩
  refine ⟨by simpa [ZMod.card] using hpiop, ?_, ?_⟩
  · intro m r P hP
    exact (hbc m r P hP).trans_eq (by dsimp only; rw [hexp, div_eq_mul_inv]; norm_num [p37])
  · intro m r P hP
    exact (hesc m r P hP).trans_eq (by dsimp only; rw [hexp, div_eq_mul_inv]; norm_num [p37])

/-- Concrete KZG PLONK cheat decompositions over `ZMod 37` (`tSrs = 12`, `N = 4`). -/
example :
    let CK : ∀ _ (desc : PrimeDesc), PlonkCircuit (ZMod (testPairing.G₀.order desc)) 4 :=
      fun _ _ =>
        { qL := ![0, 0, 0, 0], qR := ![0, 0, 0, 0], qO := ![0, 0, 0, 0],
          qM := ![0, 0, 0, 0], qC := ![1, 0, 0, 0], σ := Equiv.refl _ }
    let kK : ∀ _ (desc : PrimeDesc), Fin 3 → ZMod (testPairing.G₀.order desc) :=
      fun _ _ => ![1, 2, 3]
    let ωK : ∀ _ (desc : PrimeDesc), ZMod (testPairing.G₀.order desc) := fun _ _ => 6
    ∀ prover m,
      (∀ τ, ∀ st ∈ (prover.prove m p37 (KZGSRS.setup testPairing p37 12 τ)).support,
        st.WithinDegree ∧ st.SRSDegreeBounded 12 ∧
          st.FaithfulCommitments (KZGSRS.setup testPairing p37 12 τ)) →
      Game.succProbability (plonkKZGCheatGame testPairing (fun _ => PMF.pure p37)
        (fun _ => 12) (fun _ => 4) CK kK ωK prover m) ≤
        (30 : ℝ≥0) / 37 +
          Game.succProbability (plonkKZGExtractGame testPairing (fun _ => PMF.pure p37)
            (fun _ => 12) (fun _ => 4) CK kK ωK prover m) +
          Game.succProbability (plonkKZGBatchCollGame testPairing (fun _ => PMF.pure p37)
            (fun _ => 12) (fun _ => 4) CK kK ωK prover m) ∧
      Game.succProbability (plonkKZGCheatGame testPairing (fun _ => PMF.pure p37)
        (fun _ => 12) (fun _ => 4) CK kK ωK prover m) ≤
        Game.succProbability (plonkKZGEscapeGame testPairing (fun _ => PMF.pure p37)
          (fun _ => 12) (fun _ => 4) CK kK ωK prover m) +
          Game.succProbability (plonkKZGExtractGame testPairing (fun _ => PMF.pure p37)
            (fun _ => 12) (fun _ => 4) CK kK ωK prover m) := by
  intro CK kK ωK prover m hP
  have hexp := tsum_pure_inv_order p37
  refine ⟨?_, ?_⟩
  · have hch := succProbability_plonkKZGCheatGame_le_add_extract_batchColl testPairing
      (fun _ => PMF.pure p37) (fun _ => 12) (fun _ => 4) CK kK ωK prover m (by decide)
      fun desc hdesc => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hdesc
        subst hdesc
        exact ⟨isPrimitiveRoot_6_zmod37, tag_inj_37, hP⟩
    simpa only [hexp, div_eq_mul_inv, Nat.cast_ofNat] using hch.trans_eq (by
      rw [hexp]; norm_num [p37])
  · exact succProbability_plonkKZGCheatGame_le_escape_add_extract testPairing
      (fun _ => PMF.pure p37) (fun _ => 12) (fun _ => 4) CK kK ωK prover m

/-- Boundary vacuity at `n = 0`, non-vacuous (`ZMod 13`, `n = 1`, injective `k = ![1, 2, 4]`,
refuting `9 / 13 < 12 / 13` / `1`) PIOP sharpness witnesses (`hinj`, `ha`, `ht`), and `Z`-degree
sharpness over `ZMod 7` (`6 / 7 > 4 / 7`). -/
example :
    let k13 : Fin 3 → ZMod 13 := ![1, 2, 4]
    (∀ (C : PlonkCircuit (ZMod 13) 0) (w : PlonkWitness (ZMod 13) 0), PlonkSat C w) ∧
    (¬ Game.SuccWithin (plonkPIOPSoundnessGame (F := fun _ => ZMod 13) (N := fun _ => 1)
        (fun _ => ⟨0, 0, 0, 0, 0, Equiv.swap (0, 0) (1, 0)⟩) (fun _ => 0) (fun _ => 1))
        (fun m (_ : Unit) P => P.prove m =
          PMF.pure ⟨C 1, 0, 0, fun _ _ => C 1, fun _ _ _ => 0⟩)
        (fun _ _ => (9 : ℝ≥0) / 13)) ∧
    (¬ Game.SuccWithin (plonkPIOPSoundnessGame (F := fun _ => ZMod 13) (N := fun _ => 1)
        (fun _ => ⟨fun _ => 1, 0, 0, 0, 0, 1⟩) (fun _ => k13) (fun _ => 1))
        (fun m (_ : Unit) P => IsPrimitiveRoot (1 : ZMod 13) 1 ∧
          Function.Injective (tag (n := 1) k13 1) ∧
          P.prove m = PMF.pure ⟨1 - (X - 1) ^ 12, 0, 0, fun _ _ => C 1,
            fun β γ α => C α * plonkPermQuot k13 β γ⟩ ∧
          ∀ st ∈ (P.prove m).support, st.b.natDegree ≤ 0 ∧ st.c.natDegree ≤ 0 ∧
            (∀ β γ, (st.zStrat β γ).natDegree ≤ 0) ∧ (∀ β γ α, (st.tStrat β γ α).natDegree ≤ 3))
        (fun _ _ => (9 : ℝ≥0) / 13)) ∧
    (¬ Game.SuccWithin (plonkPIOPSoundnessGame (F := fun _ => ZMod 13) (N := fun _ => 1)
        (fun _ => ⟨0, 0, 0, 0, fun _ => 1, 1⟩) (fun _ => k13) (fun _ => 1))
        (fun m (_ : Unit) P => IsPrimitiveRoot (1 : ZMod 13) 1 ∧
          Function.Injective (tag (n := 1) k13 1) ∧
          P.prove m = PMF.pure ⟨0, 0, 0, fun _ _ => C 1,
            fun β γ α => (X - 1) ^ 11 + C α * plonkPermQuot k13 β γ⟩ ∧
          ∀ st ∈ (P.prove m).support, st.a.natDegree ≤ 0 ∧ st.b.natDegree ≤ 0 ∧
            st.c.natDegree ≤ 0 ∧ (∀ β γ, (st.zStrat β γ).natDegree ≤ 0))
        (fun _ _ => (9 : ℝ≥0) / 13)) ∧
    ((6 : ℝ≥0∞) / 7 ≤ (PMF.uniformOfFintype (ZMod 7)).toOuterMeasure
        {ζ | plonkPIOPVerify (n := 1) ⟨0, 0, 0, 0, 0, 1⟩ 0 1 0 0 0 (2 - (X - 1) ^ 6) 0
          ⟨0, 0, 1, ζ⟩ = true}) := by
  intro k13
  have hinj13 : Function.Injective (tag (n := 1) k13 (1 : ZMod 13)) := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq (by decide)
  refine ⟨fun _ _ => ⟨fun i => Fin.elim0 i, fun p => Fin.elim0 p.2⟩, ?_, ?_, ?_, ?_⟩
  · exact not_succWithin_plonkPIOPSoundnessGame_of_not_injective
      (F := fun _ => ZMod 13) (N := fun _ => 1)
      (fun _ => ⟨0, 0, 0, 0, 0, Equiv.swap (0, 0) (1, 0)⟩) (fun _ => 0) (fun _ => 1)
      (fun m (_ : Unit) P => P.prove m =
        PMF.pure ⟨C 1, 0, 0, fun _ _ => C 1, fun _ _ _ => 0⟩)
      (fun _ _ => (9 : ℝ≥0) / 13)
      ⟨fun _ => PMF.pure ⟨C 1, 0, 0, fun _ _ => C 1, fun _ _ _ => 0⟩⟩
      rfl rfl rfl rfl rfl (m₀ := 0) (r₀ := ()) rfl (by norm_num)
  · refine not_succWithin_plonkPIOPSoundnessGame_of_degreeExceeded (q := fun _ => 13)
      (N := fun _ => 1) (fun _ => ⟨fun _ => 1, 0, 0, 0, 0, 1⟩) (fun _ => k13) (fun _ => 1)
      _ (fun _ _ => (9 : ℝ≥0) / 13)
      ⟨fun _ => PMF.pure ⟨1 - (X - 1) ^ 12, 0, 0, fun _ _ => C 1,
        fun β γ α => C α * plonkPermQuot k13 β γ⟩⟩
      rfl rfl rfl rfl (m₀ := 0) (r₀ := ())
      ⟨IsPrimitiveRoot.one, hinj13, rfl, fun st hst => ?_⟩ (by norm_num)
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨by simp, by simp, fun _ _ => by simp, fun β γ α =>
      (natDegree_C_mul_le _ _).trans ((natDegree_plonkPermQuot_le k13 β γ).trans (by decide))⟩
  · refine not_succWithin_plonkPIOPSoundnessGame_of_quotDegreeExceeded (q := fun _ => 13)
      (N := fun _ => 1) (fun _ => ⟨0, 0, 0, 0, fun _ => 1, 1⟩) (fun _ => k13) (fun _ => 1)
      _ (fun _ _ => (9 : ℝ≥0) / 13)
      ⟨fun _ => PMF.pure ⟨0, 0, 0, fun _ _ => C 1,
        fun β γ α => (X - 1) ^ 11 + C α * plonkPermQuot k13 β γ⟩⟩
      rfl rfl rfl rfl (m₀ := 0) (r₀ := ())
      ⟨IsPrimitiveRoot.one, hinj13, rfl, fun st hst => ?_⟩ (by norm_num)
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨by simp, by simp, by simp, fun _ _ => by simp⟩
  · simpa using (toOuterMeasure_plonkQuot_Z_degree_sharp 7).2

/-- Concrete `ZMod 13` (`N = 1, ω = 1`) KZG sharpness refutations (`3 * n ≤ tSrs` via `tSrs = 2`,
and `CommitBeforeBatch`). -/
example :
    let setup : ℕ → PMF PrimeDesc := fun _ => PMF.pure p13
    let C : ∀ (_ : ℕ) (desc : PrimeDesc), PlonkCircuit (ZMod (testPairing.G₀.order desc)) 1 :=
      fun _ _ => ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    let k : ∀ _ (desc : PrimeDesc), Fin 3 → ZMod (testPairing.G₀.order desc) :=
      fun _ _ => ![1, 2, 4]
    let ω : ∀ _ (desc : PrimeDesc), ZMod (testPairing.G₀.order desc) := fun _ _ => 1
    let WithinShort : ℕ → Unit → PlonkKZGProver testPairing (fun _ => 2) (fun _ => 1) → Prop :=
      fun m _ P => ∀ τ : ZMod (testPairing.G₀.order p13),
        P.prove m p13 (KZGSRS.setup testPairing p13 2 τ) =
          PMF.pure (plonkKZGSrsShortStrategy (by decide) (KZGSRS.setup testPairing p13 2 τ)
            (k m p13))
    let WithinAdapt : ℕ → Unit → PlonkKZGProver testPairing (fun _ => 3) (fun _ => 1) → Prop :=
      fun m _ P => ∀ τ : ZMod (testPairing.G₀.order p13),
        P.prove m p13 (KZGSRS.setup testPairing p13 3 τ) =
          PMF.pure (plonkKZGAdaptiveStrategy (k m p13))
    (∀ τ : ZMod (testPairing.G₀.order p13),
      let srs := KZGSRS.setup testPairing p13 2 τ
      let st : PlonkKZGStrategy testPairing p13 1 :=
        plonkKZGSrsShortStrategy (by decide) srs ![1, 2, 4]
      st.WithinDegree ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch) ∧
    (¬ Game.SuccWithin (plonkKZGEscapeGame testPairing setup (fun _ => 2) (fun _ => 1) C k ω)
        WithinShort (fun _ _ => (10 : ℝ≥0) / 13)) ∧
    (∀ τ : ZMod (testPairing.G₀.order p13),
      let srs := KZGSRS.setup testPairing p13 3 τ
      let st : PlonkKZGStrategy testPairing p13 1 := plonkKZGAdaptiveStrategy ![1, 2, 4]
      st.WithinDegree ∧ st.FaithfulCommitments srs) ∧
    (¬ Game.SuccWithin (plonkKZGBatchCollGame testPairing setup (fun _ => 3) (fun _ => 1) C k ω)
        WithinAdapt (fun _ _ => (10 : ℝ≥0) / 13)) ∧
    (¬ Game.SuccWithin (plonkKZGEscapeGame testPairing setup (fun _ => 3) (fun _ => 1) C k ω)
        WithinAdapt (fun _ _ => (10 : ℝ≥0) / 13)) := by
  intro setup C k ω WithinShort WithinAdapt
  refine ⟨fun τ => plonkKZGSrsShortStrategy_valid (n := 1) (tSrs := 2) le_rfl (by decide) le_rfl
      τ _, ?_, fun τ => plonkKZGAdaptiveStrategy_valid (n := 1) (tSrs := 3) τ _, ?_, ?_⟩
  · exact not_succWithin_plonkKZGEscapeGame_of_srsShort setup (fun _ => 2) (fun _ => 1) C k ω
      WithinShort (fun _ _ => (10 : ℝ≥0) / 13) (m₀ := 0) (r₀ := ()) p13
      ⟨fun m desc srs => PMF.pure (plonkKZGSrsShortStrategy (by decide) srs (k m desc))⟩
      rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (by norm_num)
  · exact not_succWithin_plonkKZGBatchCollGame_of_adaptive setup (fun _ => 3) (fun _ => 1) C k ω
      WithinAdapt (fun _ _ => (10 : ℝ≥0) / 13) (m₀ := 0) (r₀ := ()) p13
      ⟨fun m desc srs => PMF.pure (plonkKZGAdaptiveStrategy (k m desc))⟩
      rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (by norm_num)
  · exact not_succWithin_plonkKZGEscapeGame_of_adaptive setup (fun _ => 3) (fun _ => 1) C k ω
      WithinAdapt (fun _ _ => (10 : ℝ≥0) / 13) (m₀ := 0) (r₀ := ()) p13
      ⟨fun m desc srs => PMF.pure (plonkKZGAdaptiveStrategy (k m desc))⟩
      rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (by norm_num)

/-- Non-vacuous shifted-trapdoor extraction (`12 / 13 ≤ Pr[Extract]`) on `ZMod 13` via
`plonkKZGExtractWitnessStrategy` and `plonkKZGEventGame`. -/
example :
    let setup : ℕ → PMF PrimeDesc := fun _ => PMF.pure p13
    let C : ∀ (_ : ℕ) (desc : PrimeDesc), PlonkCircuit (ZMod (testPairing.G₀.order desc)) 1 :=
      fun _ _ => ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    let k : ∀ _ (desc : PrimeDesc), Fin 3 → ZMod (testPairing.G₀.order desc) :=
      fun _ _ => ![1, 2, 4]
    let ω : ∀ _ (desc : PrimeDesc), ZMod (testPairing.G₀.order desc) := fun _ _ => 1
    (12 : ℝ≥0) / 13 ≤ Game.succProbability
      (plonkKZGEventGame testPairing setup (fun _ => 1) (fun _ => 1)
        (fun m desc τ srs st ch r =>
          let := Classical.propDecidable
          decide (plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r))
        ⟨fun m desc srs => PMF.pure (plonkKZGExtractWitnessStrategy (by decide) srs (k m desc))⟩
        0) := by
  intro setup C k ω
  have he := succProbability_plonkKZGExtractGame_ge (P := testPairing) setup (fun _ => 1)
    (fun _ => 1) C k ω (m₀ := 0) p13
    ⟨fun m desc srs => PMF.pure (plonkKZGExtractWitnessStrategy (by decide) srs (k m desc))⟩
    rfl (by decide) rfl (fun _ => rfl)
  simpa [p13, testPairing, plonkKZGExtractGame] using he

/-- Asymptotic recovery (`indistinguishable_plonkPIOPSoundnessGame` and
`indistinguishable_plonkKZGEscapeGame`) for `N m = m + 1` under supplied exponential
prime/group/root/tag families and an abstract admissible prover class. -/
example (q : ℕ → ℕ) [∀ m, Fact (Nat.Prime (q m))] (hq : ∀ m, 2 ^ m ≤ q m)
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (m + 1)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (hω : ∀ m, IsPrimitiveRoot (ω m) (m + 1))
    (hinj : ∀ m, Function.Injective (tag (n := m + 1) (k m) (ω m)))
    (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hord : ∀ m, ∀ desc ∈ (setup m).support, 2 ^ m ≤ P.G₀.order desc)
    (CK : ∀ m (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (m + 1))
    (kK : ∀ _ (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ωK : ∀ _ (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (hωK : ∀ m, ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ωK m desc) (m + 1))
    (hinjK : ∀ m, ∀ desc ∈ (setup m).support,
      Function.Injective (tag (n := m + 1) (kK m desc) (ωK m desc))) :
    Game.Indistinguishable
      (plonkPIOPSoundnessGame (F := fun m => ZMod (q m)) (N := fun m => m + 1) C k ω)
      (fun _ _ => PMF.pure false)
      (fun prov => ∀ m, ∀ st ∈ (prov.prove m).support, st.WithinDegree) ∧
    Game.Indistinguishable
      (plonkKZGEscapeGame P setup (fun m => 3 * (m + 1)) (fun m => m + 1) CK kK ωK)
      (fun _ _ => PMF.pure false)
      (fun prov => ∀ m desc, ∀ τ,
        ∀ st ∈ (prov.prove m desc (KZGSRS.setup P desc (3 * (m + 1)) τ)).support,
          st.WithinDegree ∧ st.FaithfulCommitments (KZGSRS.setup P desc (3 * (m + 1)) τ) ∧
            st.CommitBeforeBatch) := by
  have hgeom : Negligible (fun m => ((2 : ℝ≥0)⁻¹) ^ m) :=
    negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
  have hF : Negligible (fun m => ((Fintype.card (ZMod (q m)) : ℝ≥0))⁻¹) :=
    negligible_of_le hgeom fun m => by
      rw [ZMod.card, inv_pow]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hq m)
  have hinv : Negligible (fun m =>
      (∑' desc : P.G₀.Desc, (setup m) desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal) :=
    negligible_of_le hgeom fun m => by
      rw [inv_pow]
      have hts : (∑' desc, (setup m) desc * ((P.G₀.order desc : ℝ≥0∞))⁻¹) ≤
          ((((2 : ℝ≥0) ^ m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        refine (tsum_le_tsum fun desc => ?_).trans_eq
            (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe (setup m), one_mul])
        by_cases hmem : desc ∈ (setup m).support
        · gcongr
          rw [ENNReal.coe_inv (pow_ne_zero m (by norm_num)), ENNReal.inv_le_inv]
          push_cast
          exact_mod_cast hord m desc hmem
        · rw [PMF.mem_support_iff, not_not] at hmem
          simp [hmem]
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hts).trans_eq (ENNReal.toNNReal_coe _)
  refine ⟨?_, ?_⟩
  · exact indistinguishable_plonkPIOPSoundnessGame (F := fun m => ZMod (q m))
      (N := fun m => m + 1) C k ω
      (fun _ h => Filter.Eventually.of_forall fun m => ⟨hω m, hinj m, h m⟩)
      (by fun_prop) hF
  · exact indistinguishable_plonkKZGEscapeGame P setup (fun m => 3 * (m + 1)) (fun m => m + 1)
      CK kK ωK
      (fun _ h => Filter.Eventually.of_forall fun m =>
        ⟨le_rfl, fun desc hdesc =>
          ⟨hωK m desc hdesc, hinjK m desc hdesc, fun τ st hst => h m desc τ st hst⟩⟩)
      (by fun_prop) hinv

section PermutationArgumentWitness

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete `m = 4`-column PLONK permutation argument over `ZMod 17` (`n = 2`, `ω = 16`, disjoint
coset shifts `k = ![1, 2, 3, 4]`): valid completeness (`≤ 8 / 17 < 1`), invalid adaptive soundness
(`≤ 8 / 17 < 1`), colliding coset-shift forgery (`Game.advantage = 1`), and dropped boundary-check
forgery (`Z ≡ 0`, `Game.advantage = 1`). -/
example :
    let ω : ZMod 17 := 16
    let k : Fin 4 → ZMod 17 := ![1, 2, 3, 4]
    let kColl : Fin 4 → ZMod 17 := ![1, 1, 3, 4]
    let σ : Equiv.Perm (Fin 4 × Fin 2) :=
      Equiv.swap ((0 : Fin 4), (0 : Fin 2)) ((3 : Fin 4), (1 : Fin 2)) *
        Equiv.swap ((1 : Fin 4), (0 : Fin 2)) ((2 : Fin 4), (1 : Fin 2))
    let wGood : Fin 4 × Fin 2 → ZMod 17 := fun p =>
      if p = (0, 0) ∨ p = (3, 1) then 5 else if p = (1, 0) ∨ p = (2, 1) then 9 else 2
    let wBad : Fin 4 × Fin 2 → ZMod 17 := fun p =>
      if p = (3, 1) then 6 else wGood p
    DisjointCosetShifts (n := 2) k ω ∧
      Game.advantage (permArgGame k ω σ wGood (permArgGrandProd k ω σ wGood)) (PMF.pure true) ≤
        (8 : ℝ≥0) / 17 ∧
      (∀ ZStrat, Game.advantage (permArgGame k ω σ wBad ZStrat) (PMF.pure false) ≤
        (8 : ℝ≥0) / 17) ∧
      ((8 : ℝ≥0) / 17 < 1) ∧
      (∃ (σC : Equiv.Perm (Fin 4 × Fin 2)) (wC : Fin 4 × Fin 2 → ZMod 17),
        ¬ PermArgCopySat σC wC ∧
        Game.advantage (permArgGame kColl ω σC wC (fun _ _ _ => 1)) (PMF.pure false) = 1) ∧
      Game.advantage (permArgStepOnlyGame k ω σ wBad (fun _ _ _ => 0)) (PMF.pure false) = 1 := by
  intro ω k kColl σ wGood wBad
  have hdisj : DisjointCosetShifts (n := 2) k ω := by
    intro i₁ i₂ a₁ a₂ heq
    revert i₁ i₂ a₁ a₂ heq
    decide
  have hgood : PermArgCopySat σ wGood := by
    intro p
    fin_cases p <;> decide
  have hbad : ¬ PermArgCopySat σ wBad := by
    intro h
    have h0 := h (0, 0)
    revert h0
    decide
  have hcomp := permArg_complete_advantage_le k ω σ wGood hgood
  rw [ZMod.card 17] at hcomp
  have hsound := fun ZStrat => permArg_sound_advantage_le k ω σ wBad hdisj hbad ZStrat
  have hcoll := permArg_forged_collidingShifts_advantage_eq_one (n := 2) kColl ω
    (i₁ := (0 : Fin 4)) (i₂ := (1 : Fin 4)) (by decide) (by decide)
  have hzero := permArg_forged_zeroAcc_advantage_eq_one k ω σ wBad
  refine ⟨hdisj, by simpa using hcomp, ?_, by norm_num, ⟨_, _, hcoll.1, hcoll.2⟩, hzero⟩
  intro ZStrat
  have hs := hsound ZStrat
  rw [ZMod.card 17] at hs
  simpa using hs

end PermutationArgumentWitness
