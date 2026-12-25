/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKS.Concrete
import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.LiMicciancio
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Witnesses for CKKS Approximate Arithmetic FHE

Exercises the CKKS API on concrete parameters:
1. Centered lift wrap-around check (`centerLiftPoly` modulo `17`).
2. `d = 2` (`m = 1`, 1 complex slot): `decode_encode_error_le` at `Δ = 100` (`≤ 1 / 100`).
3. `d = 4` (`m = 2`, 2 complex slots): verifies cyclic slot swap under `τ_5`, encode-decode bound
   `≤ 1 / 500` at `Δ = 1000`, and end-to-end `(z₀ + z₁) * z₂` add + mul + relin + rescale
   decryption error `≤ 1 / 20` with ternary secret and non-zero fresh/KSK noise.
4. `IND-CPA^D` & Li-Micciancio witnesses (`section INDCPADAndLiMicciancio`): exercises the stateful
   `indCPADOracle` `m₀ = m₁` gate and `Eval` tracking, precision-preserving noise-flooding
   simulation and approximate-correctness bounds alongside a `B_sm > M_max` precision-loss witness,
   splitting-prime `d = 2 ^ 1, q = 17` non-unit fraction and attack witnesses, a strict-PPT `d = 1`
   ternary-secret/error 1D Module-LWE distinguisher refutation, unconditional `d = 2, q = 17`
   algebraic key recovery, and a 2-Enc/0-Dec passive break on zero-noise symmetric unit-mask CKKS.
-/

namespace CslibFrontierTests.Crypto.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

/-- Executable sanity check on `centerLiftPoly` centered wrap-around modulo `17`. -/
example : (centerLiftPoly (q := 17) (Negacyclic.ofCoeffs ![0, 1, 16, 8])).coeffs =
    ![0, 1, -1, 8] := by decide

/-- Concrete `d = 4` (`m = 2`, 2 complex slots) leveled CKKS parameters with constant scale
`Δ = 1000`, modulus chain `q ℓ = 10 ^ 7 * 1000 ^ ℓ`, base `2 ^ 6 = 64`, `ksLen ℓ = 4 + 2 * ℓ`,
`secretBound = 1`, `kskBound = 1`, and fresh noise bound `freshBound = 4`. -/
private noncomputable def witnessParams : LeveledParams 2 where
  q ℓ := 10 ^ 7 * 1000 ^ ℓ
  q_pos _ := by positivity
  Δ _ := 1000
  Δ_pos _ := by norm_num
  scale_step ℓ := by
    have hpos : (0 : ℝ) < (10 ^ 7 : ℝ) * (1000 : ℝ) ^ ℓ := by positivity
    push_cast [pow_succ]
    field_simp [hpos.ne']
  b := 6
  ksLen ℓ := 4 + 2 * ℓ
  q_le_gadget ℓ := by
    calc 10 ^ 7 * 1000 ^ ℓ ≤ 2 ^ 24 * (2 ^ 12) ^ ℓ :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) ℓ)
      _ = 2 ^ ((4 + 2 * ℓ) * 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  kskBound := 1
  secretBound := 1
  freshBound := 4

private def witnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def witnessA (ℓ : ℕ) :
    Negacyclic (ZMod (witnessParams.q ℓ)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private noncomputable def witnessZ₀ : Fin (2 ^ 2 / 2) → ℂ := ![1, Complex.I]
private noncomputable def witnessZ₁ : Fin (2 ^ 2 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
private noncomputable def witnessZ₂ : Fin (2 ^ 2 / 2) → ℂ := ![1, -1]

private noncomputable def witnessInputs (idx : ℕ) : Fin (2 ^ 2 / 2) → ℂ :=
  match idx with | 0 => witnessZ₀ | 1 => witnessZ₁ | _ => witnessZ₂

private noncomputable def witnessInCt :
    (ℓ : ℕ) → ℕ → Ciphertext (2 ^ 2) (witnessParams.q ℓ) := fun ℓ idx =>
  encrypt (castPoly (q := witnessParams.q ℓ) witnessS) (witnessA ℓ)
    (encode (m := 2) (by decide) (witnessParams.Δ ℓ) (witnessInputs idx)) witnessE

private noncomputable def witnessRlk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) • s' ^ 2 +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

private noncomputable def witnessRotk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) •
        galoisAutomorph 5 odd_five s' +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

/-- Concrete non-vacuity witness at `d = 4` (`2` complex slots):
1. `canonicalEmbed_automorph_five` swaps slots `j = 0 ↔ j = 1`;
2. `decode_encode_error_le` bounds encode-decode error at `Δ = 1000` by `1 / 500`;
3. `approx_eval_error_le` evaluates `(z₀ + z₁) * z₂` (add + mul + relin + rescale) with explicit
   ternary secret, non-zero fresh/KSK noise, and final slotwise decryption error `≤ 1 / 20`. -/
theorem witness_d4 :
    let hd := pow_ne_zero 2 two_ne_zero
    let p : Negacyclic ℂ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, -1, 3]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    (canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨0, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨1, by decide⟩ ∧
      canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨1, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨0, by decide⟩) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decode hd 1000 (encode (m := 2) (by decide) 1000 witnessZ₀) j - witnessZ₀ j‖ ≤ 1 / 500) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decrypt hd (witnessParams.Δ 0) (castPoly (q := witnessParams.q 0) witnessS)
          (c.evalCt witnessParams witnessRlk witnessRotk witnessInCt) j -
        (witnessZ₀ j + witnessZ₁ j) * witnessZ₂ j‖ ≤ 1 / 20) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨0, by decide⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨1, by decide⟩
  · exact (decode_encode_error_le (m := 2) (by decide) (by norm_num : (0 : ℝ) < 1000)
      witnessZ₀ j).trans (by norm_num)
  · have hs_bd : ∀ i : Fin (2 ^ 2), |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have he_bd : ∀ i : Fin (2 ^ 2), |witnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have hkeys : witnessParams.ValidKeys witnessS witnessRlk witnessRotk :=
      ⟨⟨hs_bd, fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRlk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩,
        fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRotk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩
    have hinCt : witnessParams.ValidInputs (m := 2) (by decide) witnessS
        (fun _ => witnessInputs) witnessInCt := fun ℓ idx =>
      ⟨witnessE, phase_encrypt _ _ _ _, fun j' => by
        have h := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) witnessE (B := 1)
          (fun i => by exact_mod_cast he_bd i) j'
        norm_num at h ⊢
        exact h⟩
    have hinMag : ∀ (_ℓ : ℕ) idx (j' : Fin (2 ^ 2 / 2)), ‖witnessInputs idx j'‖ ≤ (1 : ℝ) :=
      fun _ idx j' => match idx with
        | 0 => by fin_cases j' <;> simp [witnessInputs, witnessZ₀]
        | 1 => by fin_cases j' <;> (simp [witnessInputs, witnessZ₁]; norm_num)
        | _ + 2 => by fin_cases j' <;> simp [witnessInputs, witnessZ₂]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    have hnowrap : witnessParams.Δ 0 * c.plainBound (fun _ _ => 1) +
        c.errorBound witnessParams (fun _ _ => 1) < (witnessParams.q 0 : ℝ) / 2 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound, mulRescaleErr,
        rescaleNoise]
      norm_num
    have herr_le : c.errorBound witnessParams (fun _ _ => 1) / witnessParams.Δ 0 ≤ 1 / 20 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound, mulRescaleErr,
        rescaleNoise]
      norm_num
    exact (approx_eval_error_le (m := 2) (by decide) witnessParams witnessS witnessRlk
      witnessRotk (fun _ => witnessInputs) (fun _ _ => 1) witnessInCt hkeys hinCt
      hinMag c hnowrap j).trans herr_le

/-- Concrete `d = 2` (`m = 1`, 1 complex slot) witness exercising `decode_encode_error_le` at
`Δ = 100` (`≤ 1 / 100`). -/
example (z : Fin (2 ^ 1 / 2) → ℂ) (j : Fin (2 ^ 1 / 2)) :
    ‖decode (pow_ne_zero 1 two_ne_zero) 100 (encode (m := 1) le_rfl 100 z) j - z j‖ ≤
      1 / 100 :=
  (decode_encode_error_le (m := 1) le_rfl (by norm_num : (0 : ℝ) < 100) z j).trans (by norm_num)

section ConcreteRegimesAndSharpness

open scoped NNReal

/-- Concrete `< 1` fresh CKKS decryption check at `m = 1`, `Δ = 100`, `q = 1009`, zero noise, and
zero secret via `encrypt_decrypt_approx_error_lt`. -/
example :
    ‖decrypt (pow_ne_zero 1 two_ne_zero) 100 (0 : Negacyclic (ZMod 1009) (2 ^ 1))
        (encrypt 0 0 (encode (m := 1) le_rfl 100 (fun _ => 1)) 0) ⟨0, by decide⟩ - 1‖ < 1 := by
  have henc : encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) = 100 := by
    have hreal : (canonicalEmbedRealEquiv (m := 1) le_rfl).symm
        (fun _ : Fin (2 ^ 1 / 2) => (1 : ℂ)) =
        algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) 1 := by
      apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j; fin_cases j
      rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
      simp
    ext k
    rw [coeffs_encode, hreal, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_ofNat]
    split_ifs <;> norm_num
  have hbd : ∀ i : Fin (2 ^ 1),
      |((encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) + 0).coeffs i : ℝ)| <
        ((1009 : ℕ) : ℝ) / 2 := fun i => by
    rw [henc, add_zero]
    fin_cases i <;> (simp only [Negacyclic.coeffs_ofNat]; norm_num)
  exact encrypt_decrypt_approx_error_lt (m := 1) (q := 1009) le_rfl
    (by norm_num) 0 0 (fun _ => 1) 0 hbd (errBound := 0) (fun _ => by norm_num)
    (by norm_num) ⟨0, by decide⟩

/-- Concrete rational real-input scalar `EvalMod` regime check at `q = 20`, `ε = 1 / 10`, `r = 2`,
`δ₀ = 1 / 1000`, `ε_c2s = 1 / 100`, and `ε_eval = 1 / 100` (`evalModRealScalarUpperApprox < 1`),
paired with an explicit `evalMod_realScalar_error_lt` instantiation. -/
example : evalModRealScalarUpperApprox 20 (1 / 10) 2 (1 / 1000) (1 / 100) (1 / 100) < 1 := by
  unfold evalModRealScalarUpperApprox
  norm_num

/-- Concrete positive witness exercising `evalMod_realScalar_error_lt` in the `q = 20` regime. -/
example :
    let x : ℝ := 1 / 10 + (1 : ℤ) * 20
    let x_c2s : ℝ := x + 1 / 100
    let y₀ : ℝ := Real.cos ((2 * Real.pi * x_c2s / 20 - Real.pi / 2) / 2 ^ 2) + 1 / 1000
    let out_eval : ℂ := ((20 / (2 * Real.pi) * doubleAngleStep^[2] y₀ : ℝ) : ℂ) +
      ((1 / 100 : ℝ) : ℂ) * Complex.I
    ‖out_eval - ((1 / 10 : ℝ) : ℂ)‖ < 1 := by
  intro x x_c2s y₀ out_eval
  refine evalMod_realScalar_error_lt (q := 20) (m := 1 / 10) (ε := 1 / 10) (x := x)
    (x_c2s := x_c2s) (ε_c2s := 1 / 100) (y₀ := y₀) (δ₀ := 1 / 1000) (ε_eval := 1 / 100) (τ := 1)
    (k := 1) (r := 2) (out_eval := out_eval) (by norm_num) rfl (by norm_num)
    (by simp only [x_c2s, add_sub_cancel_left]; norm_num)
    (by simp only [y₀, add_sub_cancel_left]; norm_num) (fun _ => by norm_num) ?_
    (by unfold evalModRealScalarUpperApprox; norm_num)
  simp only [out_eval, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  norm_num

/-- Concrete `evalMod2` parity-at-one attack on `d = 2`, `q = 6` achieves exact two-message
advantage `1 / 2` and refutes any `< 1 / 4` finite-control bound at zero noise. -/
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ κ, WithinDistinguisherControl κ B ModuleLWE.parityAtOneDistinguisher) ∧
      ¬ Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  rcases ModuleLWE.exists_withinControlProfile_parityAtOne with ⟨B, hpoly, hB⟩
  refine ⟨B, hpoly, hB, ?_⟩
  exact not_ckksOneTime_controlWithin_of_evenMod_zeroNoise (fun _ => 2) (fun _ => 6)
    (fun _ => PMF.pure 0) (fun _ => 0) (fun _ => 1) 0 (by decide) (by decide)
    (by simp [ModuleLWE.evalMod2]) (by rw [map_one]; decide)
    B (hB 0) (by norm_num)

/-- Concrete client check: the parity-at-one attacker hits `1 / 4` against rank-1 `ModuleLWE` at
`d = 2, q = 6` and `coeffZeroEqZeroDistinguisher` breaks odd modulus `q = 5` at zero secret and
zero noise. -/
example :
    (ModuleLWE.advantage (PMF.pure (0 : Fin 1 → Fin 2 → ZMod 6)) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher (fun _ => 2) (fun _ => 6) 0) = 1 / 4) ∧
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 1)) :=
  ⟨moduleLWE_advantage_parityAtOne_eq_quarter (fun _ => 2) (fun _ => 6)
     (fun _ => PMF.pure 0) 0 (by decide) (by decide),
   not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise
     (fun _ => 2) (fun _ => 5) (fun _ => by decide) (fun _ => by decide)⟩

end ConcreteRegimesAndSharpness

section INDCPADAndLiMicciancio

open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-- Concrete `IND-CPA^D` oracle boundary check at `d = 2, q = 17`: `Dec` blocks queries with
`m₀ ≠ m₁` (`none`), reveals `m + e` when `m₀ = m₁`, and `Eval` updates plaintexts and ciphertexts
consistently so `Dec` on the evaluated sum reveals `(m + m) + (e + e)`. -/
example :
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, 0]
    let scheme := standardCKKSScheme (d := 2) (q := 17) (PMF.pure 0) (PMF.pure e)
    let prog : ProbOracleComp
        (indCPADSpec (Negacyclic ℤ 2) (Ciphertext 2 17) Unit (Negacyclic ℤ 2))
        (Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2)) := do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
      let dMismatch ← ProbOracleComp.query (INDCPADQuery.dec 0)
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
      let dMatch ← ProbOracleComp.query (INDCPADQuery.dec 1)
      let _ ← ProbOracleComp.query (INDCPADQuery.eval () [1, 1])
      let dEval ← ProbOracleComp.query (INDCPADQuery.dec 2)
      return (dMismatch, dMatch, dEval)
    (ProbOracleComp.runWith (indCPADOracle scheme () 0 false) prog ⟨[]⟩).map Prod.fst =
      PMF.pure (none, some (m₀ + e), some ((m₀ + m₀) + (e + e))) := by
  intro e m₀ m₁ scheme prog
  have hne : m₀ ≠ m₁ := fun h => absurd (congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h)
    (by decide)
  have hnw1 : ∀ i : Fin 2, |((m₀ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]
       norm_num)
  have hnw2 : ∀ i : Fin 2, |(((m₀ + m₀) + (e + e)).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]
       norm_num)
  simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPADOracle,
    scheme, standardCKKSScheme, runWith_norm, pmf_norm, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hne,
    Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, zero_add]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  have hph1 : centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) =
      m₀ + e := by
    rw [CKKS.phase_encrypt]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw1
  have hph2 : centerLiftPoly
      (((0 : Ciphertext 2 17) + CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e +
        CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) = (m₀ + m₀) + (e + e) := by
    rw [Ciphertext.phase_add, Ciphertext.phase_add, Ciphertext.phase_zero, zero_add,
      CKKS.phase_encrypt]
    have hsum : castPoly (q := 17) (m₀ + e) + castPoly (q := 17) (m₀ + e) =
        castPoly (q := 17) ((m₀ + m₀) + (e + e)) := by
      simp only [map_add]
      ring
    rw [hsum]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw2
  rw [hph1, hph2]

/-- Concrete 1-decryption-query adversary used in the CKKS noise-flooding positive witness. -/
private def floodedProbeAdversary (m₀ m₁ : BoundedPoly 2 4000) :
    INDCPADAdversary (BoundedPoly 2 4000) (Ciphertext 2 10007) Unit Empty (Negacyclic ℤ 2) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
    let yOpt ← ProbOracleComp.query (INDCPADQuery.dec 0)
    let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
    return match yOpt with
      | some y => decide (0 ≤ y.coeffs 0)
      | none => false

private noncomputable def ternaryErr (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.uniformOfFintype (Fin 3)).map fun k =>
    Negacyclic.ofCoeffs fun _ => if k = 0 then (-1 : ℤ) else if k = 1 then 0 else 1

private theorem abs_le_one_of_mem_ternaryErr {d : ℕ} {e : Negacyclic ℤ d}
    (he : e ∈ (ternaryErr d).support) (i : Fin d) : |e.coeffs i| ≤ (1 : ℤ) := by
  simp only [ternaryErr, PMF.support_map, Set.mem_image] at he
  obtain ⟨k, _, rfl⟩ := he
  fin_cases k <;> simp

/-- Paired positive CKKS noise-flooding witness in a precision-preserving regime (`d = 2,
q = 10007, M_max = 4000, B_e = 1, B_sm = 10, q_D = 1, Δ = 1000`, concrete `ternaryErr 2` noise and
concrete 1-Dec adversary `A`): bounds `IND-CPA^D` advantage by `indCPADSimAdvantage + 4 / 21`
(`4 / 21 < 1`) while guaranteeing coefficient error `≤ 11 ≪ 4000` and decoded-slot error
`≤ 22 / 1000` on fresh encryptions. -/
example :
    let m₀ : BoundedPoly 2 4000 := ⟨Negacyclic.ofCoeffs ![2000, -1000], fun i => by
      fin_cases i <;> decide⟩
    let m₁ : BoundedPoly 2 4000 := ⟨Negacyclic.ofCoeffs ![-2000, 1000], fun i => by
      fin_cases i <;> decide⟩
    let secretLaw := PMF.uniformOfFintype (Negacyclic (ZMod 10007) 2)
    let scheme := ckksFloodedFreshScheme (M_max := 4000) 10 secretLaw (ternaryErr 2)
    let A := floodedProbeAdversary m₀ m₁
    DecQueryBounded A 1 ∧
    (indCPADAdvantage scheme A ≤
      indCPADSimAdvantage scheme (fun _ m => ProbComp.eval (ckksIdealDecComp 10 m)) A +
        (4 / 21 : ℝ≥0) ∧ (4 / 21 : ℝ≥0) < 1) ∧
    (∀ s ct, ct ∈ (scheme.enc () s m₀).support → ∀ y, y ∈ (scheme.dec s ct).support →
      (∀ i : Fin 2, |(y - m₀.poly).coeffs i| ≤ 11) ∧
      (∀ j : Fin (2 / 2),
        ‖CKKS.decode (by decide) 1000 y j - CKKS.decode (by decide) 1000 m₀.poly j‖ ≤
          22 / 1000)) := by
  intro m₀ m₁ secretLaw scheme A
  have hA : DecQueryBounded A 1 := fun _ => by
    have h1 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.enc m₀ m₀)
    have h2 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.dec 0)
    have h3 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.enc m₀ m₁)
    simpa [A, floodedProbeAdversary] using h1.bind fun _ => h2.bind fun yOpt => h3.bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have hbase := indCPADAdvantage_ckksFloodedFreshScheme_le (d := 2) (q := 10007) (M_max := 4000)
    (B_e := 1) (B_sm := 10) secretLaw (ternaryErr 2) (fun _ => abs_le_one_of_mem_ternaryErr)
    (by decide) A hA
  have hval : (2 : ℝ≥0) * ((1 : ℕ) : ℝ≥0) *
      (((2 : ℕ) * (1 : ℕ) : ℝ≥0) / (2 * (10 : ℕ) + 1 : ℝ≥0)) = (4 / 21 : ℝ≥0) := by norm_num
  refine ⟨hA, ⟨by simpa only [hval] using hbase, by norm_num⟩, fun s ct hct y hy => ?_⟩
  obtain ⟨hcoeff, hdec⟩ := ckksFloodedFreshScheme_dec_error_le (d := 2) (q := 10007) (M_max := 4000)
    (B_e := 1) (B_sm := 10) secretLaw (ternaryErr 2) (fun _ => abs_le_one_of_mem_ternaryErr)
    (by decide) s m₀ hct hy
  exact ⟨fun i => by simpa using hcoeff i,
    fun j => (hdec (by decide) (by norm_num : (0 : ℝ) < 1000) j).trans (by norm_num)⟩

/-- Negative CKKS noise-flooding precision-loss witness when `B_sm > M_max` (`d = 2, q = 101,
M_max = 4, B_sm = 10`): even at zero encryption noise, flooded decryption of `m = ![4, 0]` admits
an output `y = ![-6, 0]` with error `10 > 2 * M_max` (flipping the sign), and `0` lies in the
flooded decryption support of both `![4, 0]` and `![-4, 0]`. -/
example :
    let mPlus : BoundedPoly 2 4 := ⟨Negacyclic.ofCoeffs ![4, 0], fun i => by fin_cases i <;> decide⟩
    let mMinus : BoundedPoly 2 4 := ⟨Negacyclic.ofCoeffs ![-4, 0], fun i => by
      fin_cases i <;> decide⟩
    let ctPlus := CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 mPlus.poly 0
    let ctMinus := CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 mMinus.poly 0
    (∃ y ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctPlus)).support,
      (2 * 4 : ℤ) < |(y - mPlus.poly).coeffs 0|) ∧
    0 ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctPlus)).support ∧
    0 ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctMinus)).support := by
  intro mPlus mMinus ctPlus ctMinus
  have hlift (m : BoundedPoly 2 4) :
      centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 m.poly 0).phase 0) =
        m.poly := by
    rw [CKKS.phase_encrypt, add_zero]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real fun i => by
      have hm : |(m.poly.coeffs i : ℝ)| ≤ 4 := by exact_mod_cast m.bound i
      linarith
  have hmem (m : BoundedPoly 2 4) (v : Fin 2 → ℤ) (hv : ∀ i, |v i| ≤ (10 : ℤ)) :
      m.poly + Negacyclic.ofCoeffs v ∈
        (ProbComp.eval (ckksFloodedDecComp 10 (0 : Negacyclic (ZMod 101) 2)
          (CKKS.encrypt 0 0 m.poly 0))).support := by
    rw [ckksFloodedDecComp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, hlift m]
    exact ⟨v, mem_support_eval_sampleBox_iff.mpr hv, rfl⟩
  refine ⟨⟨mPlus.poly + Negacyclic.ofCoeffs ![-10, 0], hmem mPlus ![-10, 0] (fun i => by
      fin_cases i <;> decide), by decide⟩, ?_, ?_⟩
  · have h0 : mPlus.poly + Negacyclic.ofCoeffs ![-4, 0] = 0 := by
      ext i; fin_cases i <;> decide
    rw [← h0]
    exact hmem mPlus ![-4, 0] (fun i => by fin_cases i <;> decide)
  · have h0 : mMinus.poly + Negacyclic.ofCoeffs ![4, 0] = 0 := by
      ext i; fin_cases i <;> decide
    rw [← h0]
    exact hmem mMinus ![4, 0] (fun i => by fin_cases i <;> decide)

/-- Concrete unit `1 + 2X ∈ Negacyclic (ZMod 17) 2` with inverse `7 + 3X`. -/
private def unitMask2_17 : (Negacyclic (ZMod 17) 2)ˣ where
  val := Negacyclic.ofCoeffs ![1, 2]
  inv := Negacyclic.ofCoeffs ![7, 3]
  val_inv := by
    ext i
    fin_cases i <;> decide
  inv_val := by
    ext i
    fin_cases i <;> decide

/-- Concrete unconditional Li-Micciancio secret-key recovery at `d = 2, q = 17` for both
centered-lift and complex-slot `CKKS.decrypt` (`Δ = 100`) observations. -/
example :
    let s : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, 5]
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := CKKS.encrypt s unitMask2_17.val m e
    recoverSecret unitMask2_17 ct (centerLiftPoly (ct.phase s)) = s ∧
    recoverSecret unitMask2_17 ct
      (CKKS.encode (m := 1) le_rfl 100
        (CKKS.decrypt (pow_ne_zero 1 two_ne_zero) 100 s ct)) = s :=
  ⟨recoverSecret_encrypt_eq _ unitMask2_17 _ _,
    recoverSecret_of_decrypt_eq (m := 1) le_rfl (by norm_num : (100 : ℝ) ≠ 0) _ unitMask2_17 _ _⟩

private theorem nowrap17_of_mem_ternaryErr {d : ℕ} {m e : Negacyclic ℤ d}
    (hm : ∀ i : Fin d, |m.coeffs i| ≤ (3 : ℤ))
    (he : e ∈ (ternaryErr d).support) (i : Fin d) :
    |((m + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := by
  have hm' : |(m.coeffs i : ℝ)| ≤ 3 := by exact_mod_cast hm i
  have he' : |(e.coeffs i : ℝ)| ≤ 1 := by exact_mod_cast abs_le_one_of_mem_ternaryErr he i
  rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (m.coeffs i : ℝ) (e.coeffs i : ℝ)]

/-- Positive splitting-prime `d = 2 ^ 1` (`m = 1, q = 17`, `4 ∣ 16`) witness:
`nonUnitFraction = 33 / 289 ≤ 2 / 17`, `CloseTo unitMaskLaw uniform (2 / 17)`, and
`indCPADAdvantage = 256 / 289` on unmodified `standardCKKSScheme`. -/
example (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) = 33 / 289 ∧
    nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) ≤ ((2 ^ 1 : ℕ) : ℝ≥0) / (17 : ℝ≥0) ∧
    CloseTo (unitMaskLaw (2 ^ 1) 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 1)))
      ((((2 ^ 1 : ℕ) : ℝ≥0) / (17 : ℝ≥0) : ℝ≥0)) ∧
    indCPADAdvantage (standardCKKSScheme secretLaw (ternaryErr (2 ^ 1)))
      (liMicciancioAdversary 1 m₀ m₁) = 256 / 289 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdvd : 2 * 2 ^ 1 ∣ 17 - 1 := by decide
  have hm₀ : ∀ i : Fin (2 ^ 1), |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have hm₁ : ∀ i : Fin (2 ^ 1), |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have h16 : (1 : ℝ≥0) - ((17 : ℕ) : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : (((17 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; norm_num
  have hnon : nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) = 33 / 289 := by
    rw [nonUnitFraction_negacyclic_two_pow_prime_eq 1 17 hdvd, h16]
    apply NNReal.coe_injective
    have hle : ((16 / 17 : ℝ≥0) ^ (2 ^ 1)) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; norm_num
  have hstd := indCPADAdvantage_standardCKKSScheme_two_pow_prime_eq hdvd 1 secretLaw
    (ternaryErr (2 ^ 1)) m₀ m₁ (fun _ => abs_le_one_of_mem_ternaryErr)
    (fun _ => nowrap17_of_mem_ternaryErr hm₀) (fun _ => nowrap17_of_mem_ternaryErr hm₁)
    ⟨0, by decide⟩
  have h256 : ((16 / 17 : ℝ≥0) ^ (2 ^ 1)) = 256 / 289 := by
    apply NNReal.coe_injective; norm_num
  exact ⟨hnon, nonUnitFraction_negacyclic_two_pow_prime_le 1 17 hdvd,
    closeTo_unitMaskLaw_uniform_two_pow_prime 1 17 hdvd, by rwa [h16, h256] at hstd⟩

private def isNearMod (q x y : ℕ) : Bool :=
  decide (x % q = y % q) || decide (x % q = (y + 1) % q) || decide ((x + 1) % q = y % q)

private def ternary1DDistinguisher (q : ℕ → ℕ) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) q :=
  fun κ A b =>
    let a0 := (A 0 0 0).val
    let b0 := (b 0 0).val
    pure (isNearMod (q κ) b0 0 || isNearMod (q κ) b0 a0 || isNearMod (q κ) (b0 + a0) 0)

private noncomputable def ternary1DVec (q : ℕ) : PMF (Fin 1 → Fin 1 → ZMod q) :=
  (ternaryErr 1).map fun p _ i => (castPoly (q := q) p).coeffs i

private theorem isNearMod_iff {q : ℕ} (m n : ℕ) :
    isNearMod q m n = true ↔
      (m : ZMod q) = n ∨ (m : ZMod q) = n + 1 ∨ (m : ZMod q) + 1 = n := by
  simp only [isNearMod, Bool.or_eq_true, decide_eq_true_eq, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_add, Nat.cast_one, or_assoc]

private theorem ternary1DCheck_iff {q : ℕ} [NeZero q] (a b : ZMod q) :
    (isNearMod q b.val 0 || isNearMod q b.val a.val || isNearMod q (b.val + a.val) 0) = true ↔
      b ∈ ({0, 1, -1, a, a + 1, a - 1, -a, -a + 1, -a - 1} : Finset (ZMod q)) := by
  simp only [Bool.or_eq_true, isNearMod_iff, Nat.cast_add, ZMod.natCast_zmod_val,
    Nat.cast_zero, zero_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (((h | h | h) | (h | h | h)) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_neg_of_add_eq_zero_left h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        linear_combination h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        linear_combination h))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> grind

private theorem isPPT_ternary1DDistinguisher (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat) :
    (ternary1DDistinguisher q).IsPPT := by
  open Turing.MultiTapeTM in
  let encIn := ModuleLWE.encInput (fun _ => 1) (fun _ => 1) (fun _ => 1) q
  have hκ : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => x.secParam)
      encIn encUnary :=
    ModuleLWE.Input.computableInPolyTime_secParam ComputableInPolyTime.id'
  have _hq' : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => q x.secParam)
      encIn encNat := hq.comp hκ
  have _hmat := ModuleLWE.Input.computableInPolyTime_matrixResidues
    (ComputableInPolyTime.id' (encIn := encIn))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  have _htgt := ModuleLWE.Input.computableInPolyTime_targetResidues
    (ComputableInPolyTime.id' (encIn := encIn))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  have _ha : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => (x.matrix 0 0 0).val)
      encIn encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
        (((List.ofFn fun i => polyVecResidues (x.matrix i)).headD []).headD []).headD 0)
      encIn encNat).of_enc_eq fun x => ?_
    simp [polyVecResidues, polyResidues]
  have _hb : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => (x.target 0 0).val)
      encIn encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
        ((polyVecResidues x.target).headD []).headD 0)
      encIn encNat).of_enc_eq fun x => ?_
    simp [polyVecResidues, polyResidues]
  change Probability.IsPPTOn encIn encBool fun x =>
    pure (isNearMod (q x.secParam) (x.target 0 0).val 0 ||
      isNearMod (q x.secParam) (x.target 0 0).val (x.matrix 0 0 0).val ||
      isNearMod (q x.secParam) ((x.target 0 0).val + (x.matrix 0 0 0).val) 0)
  exact (by realize_ppt [isNearMod] : ComputableInPolyTime
    (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
      isNearMod (q x.secParam) (x.target 0 0).val 0 ||
      isNearMod (q x.secParam) (x.target 0 0).val (x.matrix 0 0 0).val ||
      isNearMod (q x.secParam) ((x.target 0 0).val + (x.matrix 0 0 0).val) 0)
    encIn encBool).isPPTOn

private theorem realGame_ternary1D_eq_pure_true (q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
      (ternary1DDistinguisher q κ) = PMF.pure true := by
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ternary1DDistinguisher, pmf_norm,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  have hmem {v : Fin 1 → Fin 1 → ZMod (q κ)} (hv : v ∈ (ternary1DVec (q κ)).support) :
      v 0 0 = -1 ∨ v 0 0 = 0 ∨ v 0 0 = 1 := by
    simp only [ternary1DVec, ternaryErr, PMF.support_map, Set.mem_image] at hv
    obtain ⟨_, ⟨k, _, rfl⟩, rfl⟩ := hv
    fin_cases k <;> simp [Negacyclic.castPoly]
  have hsam : ModuleLWE.sample A s e 0 0 = A 0 0 0 * s 0 0 + e 0 0 := by
    have hof := congrFun (congrArg Negacyclic.coeffs
      (congrFun (ModuleLWE.ofCoeffs_comp_sample A s e) 0)) 0
    simpa [Matrix.mulVec, dotProduct, Negacyclic.coeffs_mul, negacyclicMul, rotMatrix] using hof
  refine congrArg PMF.pure ((ternary1DCheck_iff (A 0 0 0) (ModuleLWE.sample A s e 0 0)).mpr ?_)
  rw [hsam]
  rcases hmem hs with hs' | hs' | hs' <;> rcases hmem he with he' | he' | he' <;>
    simp [hs', he', sub_eq_add_neg]

private theorem randomGame_ternary1D_succ_le (q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    Game.succProbability (ModuleLWE.randomGame (ternary1DDistinguisher q κ)) ≤
      9 * (q κ : ℝ≥0)⁻¹ := by
  have hinner (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (q κ))) :
      ((PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod (q κ))).bind fun b =>
        PMF.pure (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
          isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0)) true ≤
      ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by
    let e1 : (Fin 1 → Fin 1 → ZMod (q κ)) ≃ ZMod (q κ) :=
      { toFun := fun b => b 0 0
        invFun := fun z _ _ => z
        left_inv := fun b => funext fun i => funext fun j => by
          rw [Fin.eq_zero i, Fin.eq_zero j]
        right_inv := fun _ => rfl }
    have hcard : (Finset.univ.filter fun b : Fin 1 → Fin 1 → ZMod (q κ) =>
        (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
          isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0) = true).card ≤ 9 := by
      let S : Finset (ZMod (q κ)) :=
        {0, 1, -1, A 0 0 0, A 0 0 0 + 1, A 0 0 0 - 1, -A 0 0 0, -A 0 0 0 + 1, -A 0 0 0 - 1}
      have hsub : (Finset.univ.filter fun b : Fin 1 → Fin 1 → ZMod (q κ) =>
          (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
            isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0) = true).card ≤ S.card :=
        Finset.card_le_card_of_injOn e1
          (fun b hb => (ternary1DCheck_iff (A 0 0 0) (b 0 0)).mp (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h => e1.injective h)
      exact hsub.trans (by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact (Finset.card_insert_le _ _).trans (by simp))
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_congr e1, ZMod.card,
      mul_ite, mul_one, mul_zero, eq_comm (a := true), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))), ENNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hprob : ModuleLWE.randomGame (ternary1DDistinguisher q κ) true ≤
      ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by
    simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, ternary1DDistinguisher,
      ProbComp.eval_pure, PMF.bind_apply]
    calc ∑' A, PMF.uniformOfFintype _ A * _
        ≤ ∑' A, PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (q κ))) A *
            ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) :=
          tsum_le_tsum fun A => mul_le_mul_of_nonneg_left (hinner A) (by positivity)
      _ = ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hprob).trans_eq (ENNReal.toNNReal_coe _)

/-- Negative `d = 1` witness: for any poly-time computable modulus family `q` with negligible `q⁻¹`
(matching the premises of the retired degree-`1` prime theorem), rank-1 degree-`1`
`DecisionModuleLWEWith` fails for ternary secrets and ternary errors via the strict-PPT
distinguisher `ternary1DDistinguisher`. -/
private theorem not_decisionModuleLWEWith_degOne_ternary (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat)
    (hq_neg : Negligible fun κ => (q κ : ℝ≥0)⁻¹) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun _ => 1) q
        (fun κ => ternary1DVec (q κ)) (fun κ => ternary1DVec (q κ)) := by
  intro hlwe
  have hneg := hlwe (ternary1DDistinguisher q) (isPPT_ternary1DDistinguisher q hq)
  have hsum : Negligible fun κ =>
      Game.advantage (ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
        (ternary1DDistinguisher q κ))
        (ModuleLWE.randomGame (ternary1DDistinguisher q κ)) +
      9 * (q κ : ℝ≥0)⁻¹ :=
    hneg.add (hq_neg.const_mul 9)
  refine Cslib.Crypto.not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero
    (negligible_of_le hsum fun κ => ?_)
  have hreal : Game.succProbability (ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
      (ternary1DDistinguisher q κ)) = 1 := by
    rw [realGame_ternary1D_eq_pure_true q κ, Game.succProbability]
    simp
  have hrand := randomGame_ternary1D_succ_le q κ
  rw [Game.advantage, hreal, NNReal.nnDist_eq]
  exact le_trans (tsub_le_iff_right.mp le_rfl) (add_le_add (le_max_left _ _) hrand)

/-- Concrete parameter-free negative `d = 1` witness at `q κ = 2 ^ κ + 1`: refutes
`DecisionModuleLWEWith` at degree `d = 1` for ternary secrets and errors with zero free
parameters. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ κ + 1
    have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun _ => 1) q
        (fun κ => ternary1DVec (q κ)) (fun κ => ternary1DVec (q κ)) := by
  intro q
  have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
  have hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    have hpow := Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow
    realize_ppt [q]
  have hneg : Negligible fun κ => (q κ : ℝ≥0)⁻¹ :=
    negligible_of_le Cslib.Crypto.negligible_inv_two_pow fun κ => by
      refine inv_anti₀ (by positivity) ?_
      have hle : (2 : ℕ) ^ κ ≤ q κ := Nat.le_succ _
      exact_mod_cast hle
  exact not_decisionModuleLWEWith_degOne_ternary q hq hneg

open Classical in
/-- Explicit 2-Enc, 0-Dec passive `INDCPAAdversary` breaking zero-noise symmetric unit-mask CKKS. -/
private noncomputable def twoEncZeroNoisePassiveBreak {d q : ℕ} (m₀ m₁ : Negacyclic ℤ d) :
    INDCPAAdversary (Negacyclic ℤ d) (Ciphertext d q) Unit Unit :=
  fun _ => do
    let ct₀ ← ProbOracleComp.query (INDCPAQuery.enc 0 0)
    let ct₁ ← ProbOracleComp.query (INDCPAQuery.enc m₀ m₁)
    if h : IsUnit ct₀.mask then
      return decide (ct₁.phase (h.unit⁻¹.val * ct₀.body) = castPoly m₁)
    else
      return false

/-- Negative 2-Enc / 0-Dec passive-break witness on zero-noise symmetric unit-mask CKKS at
`d = 2, q = 17`: single-ciphertext passive advantage is identically `0`
(`unitMaskCiphertextLaw_uniformSecret_eq`), yet `twoEncZeroNoisePassiveBreak` achieves
`indCPAAdvantage = 1` (and `indCPADAdvantage = 1` via `liftPassiveAdversary`) with `0` decryption
queries, confirming that 1-Enc security does not isolate `Dec` or imply 2-Enc passive `IND-CPA`. -/
example :
    let secretLaw := PMF.uniformOfFintype (Negacyclic (ZMod 17) 2)
    let scheme := unitMaskCKKSScheme (d := 2) (q := 17) secretLaw (PMF.pure 0)
    let B := twoEncZeroNoisePassiveBreak (d := 2) (q := 17) 0 1
    unitMaskCiphertextLaw secretLaw (PMF.pure 0) 0 =
      unitMaskCiphertextLaw secretLaw (PMF.pure 0) 1 ∧
    DecQueryBounded (Out := Negacyclic ℤ 2) (liftPassiveAdversary B) 0 ∧
    indCPAAdvantage scheme B = 1 ∧
    indCPADAdvantage scheme (liftPassiveAdversary B) = 1 := by
  intro secretLaw scheme B
  have hgame (b : Bool) : indCPAGame scheme b B = PMF.pure b := by
    unfold indCPAGame
    simp only [scheme, unitMaskCKKSScheme, B, twoEncZeroNoisePassiveBreak, unitMaskLaw,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPAOracle, runWith_norm,
      pmf_norm, ite_self]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₁ _ => ?_
    have hmask : (CKKS.encrypt s u₀.val 0 0).mask = u₀.val := by rw [CKKS.encrypt_eq]
    have hu : IsUnit (CKKS.encrypt s u₀.val 0 0).mask := by rw [hmask]; exact u₀.isUnit
    have hrec : hu.unit⁻¹.val * (CKKS.encrypt s u₀.val 0 0).body = s := by
      have hval : hu.unit.val = u₀.val := hu.unit_spec.trans hmask
      have hbody : (CKKS.encrypt s u₀.val 0 0).body = hu.unit.val * s := by
        rw [hval, CKKS.encrypt_eq]; simp
      rw [hbody, ← mul_assoc, Units.inv_mul, one_mul]
    rw [dite_eq_left hu]
    simp only [runWith_norm, pmf_norm, hrec, CKKS.phase_encrypt, add_zero]
    cases b
    · have hne : (0 : Negacyclic (ZMod 17) 2) ≠ 1 := fun h => by
        have h0 := congrArg (fun p : Negacyclic (ZMod 17) 2 => p.coeffs 0) h
        exact absurd h0 (by decide)
      simp [hne]
    · simp
  have hadv : indCPAAdvantage scheme B = 1 := by
    rw [indCPAAdvantage, hgame false, hgame true, Game.advantage_pure_false_left]
    simp [Game.succProbability]
  exact ⟨unitMaskCiphertextLaw_uniformSecret_eq (PMF.pure 0) 0 1,
    decQueryBounded_liftPassiveAdversary B, hadv,
    (indCPADAdvantage_liftPassiveAdversary scheme B).trans hadv⟩

/-- Degree-`1` prime `q = 17` sanity check exercising `closeTo_unitMaskLaw_uniform_prime`,
`liMicciancioAdversary` (`DecQueryBounded _ 1`), and exact `= 1` / `= 16 / 17` query-level attack
advantages (see the negative `d = 1` witness above for why short-secret 1D Module-LWE fails). -/
example (secretLaw : PMF (Negacyclic (ZMod 17) 1)) :
    let m₀ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![0]
    let m₁ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![3]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    CloseTo (unitMaskLaw 1 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) 1))
      ((((17 : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) ∧
    DecQueryBounded (liMicciancioAdversary (q := 17) 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSScheme secretLaw (ternaryErr 1))
      (liMicciancioAdversary 1 m₀ m₁) = 1 ∧
    indCPADAdvantage (standardCKKSScheme secretLaw (ternaryErr 1))
      (liMicciancioAdversary 1 m₀ m₁) = 16 / 17 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hm₀ : ∀ i : Fin 1, |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by
    rw [Fin.eq_zero i]
    decide
  have hm₁ : ∀ i : Fin 1, |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by
    rw [Fin.eq_zero i]
    decide
  have hsep : ∃ i : Fin 1, 2 * (1 : ℤ) < |m₁.coeffs i - m₀.coeffs i| := ⟨0, by decide⟩
  have hstd := indCPADAdvantage_standardCKKSScheme_prime_eq 1 secretLaw (ternaryErr 1) m₀ m₁
    (fun _ => abs_le_one_of_mem_ternaryErr) (fun _ => nowrap17_of_mem_ternaryErr hm₀)
    (fun _ => nowrap17_of_mem_ternaryErr hm₁) hsep
  have h16 : (1 : ℝ≥0) - (17 : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : ((17 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    rw [NNReal.coe_sub hle]
    norm_num
  refine ⟨closeTo_unitMaskLaw_uniform_prime 17,
    decQueryBounded_liMicciancioAdversary 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSScheme_eq_one 1 secretLaw (ternaryErr 1) m₀ m₁
      (fun _ => abs_le_one_of_mem_ternaryErr) (fun _ => nowrap17_of_mem_ternaryErr hm₀)
      (fun _ => nowrap17_of_mem_ternaryErr hm₁) hsep,
    hstd.trans h16⟩

/-- Exact `IND-CPA^D` advantage `= 1` break witness against the complex-slot `CKKS.decrypt` oracle
at `d = 2` (`m = 1`), `q = 17`, `Δ = 100`, `B_e = 1`. -/
example (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    DecQueryBounded (liMicciancioDecodedAdversary (q := 17) (m := 1) le_rfl 100 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSDecodedScheme (m := 1) 100 secretLaw (ternaryErr (2 ^ 1)))
      (liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁) = 1 := by
  intro m₀ m₁
  have hm₀ : ∀ i : Fin 2, |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have hm₁ : ∀ i : Fin 2, |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  exact ⟨decQueryBounded_liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one (m := 1) le_rfl (by norm_num) 1
      secretLaw (ternaryErr (2 ^ 1)) m₀ m₁ (fun _ => abs_le_one_of_mem_ternaryErr)
      (fun _ => nowrap17_of_mem_ternaryErr hm₀) (fun _ => nowrap17_of_mem_ternaryErr hm₁)
      ⟨0, by decide⟩⟩

end INDCPADAndLiMicciancio

end CslibFrontierTests.Crypto.CKKS
