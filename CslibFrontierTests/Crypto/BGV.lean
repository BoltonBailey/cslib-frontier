/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Crypto.Computational.RLWE.BGV.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.RLWEZeroSecret

/-!
# Concrete Witnesses and Assumption Nonvacuity for BGV Evaluation and Confidentiality

External-module computable checks, multi-premise non-vacuity witnesses, and assumption nonvacuity
for `CslibFrontier.Crypto.Computational.RLWE.BGV`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   centered lifting across the `q / 2` wraparound boundary, `roundCongruent` for `t = 2` and
   `t = 3`, and direct concrete `encrypt` / `decrypt` / `+` / `mulRelin` / `modSwitch` /
   `automorphKeySwitch` evaluations.
2. **Concrete multi-premise BGV witness at `d = 4, t = 2, q₁ = 1021, q₀ = 127`**
   (`witness_d4_t2_q1021_q127`): multiplication with nonzero `2`-scaled relinearization noise
   `e_ks ≠ 0` and bound `‖v_mul‖_∞ ≤ 156`, and residue-preserving modulus switching with strict
   noise shrinkage `‖v'‖_∞ < 25 < 156`.
3. **Concrete 1-level `LeveledParams` & `leveledEval_correct_of_chain` witness at
   `d = 4, t = 2, L = 1, q₁ = 15001, q₀ = 127`** (`witness_leveled_d4_t2_L1`): instantiates
   `LeveledParams`, proves `SatisfiesChain 1 10` and `2 * (1 * 10) < 127`, and evaluates a depth-1
   multiplication circuit end-to-end via `leveledEval_correct_of_chain`.
4. **Joint-pseudorandomness nonvacuity** (`not_circularSecure_zeroSecretNoise`): proves
   `¬ BGV.CircularSecure` when secret and error are point-mass zero at `d = 1, q = 2`, showing the
   assumption fails on an insecure instance with constant distinguishing advantage `1 / 2`.
5. **Regime and hoisted-overhead witnesses** (`not_leveledParams1_bgvRegime_premise`,
   `witness_bgvRegime_growing`): refutes the per-`κ` `∀ κ prof, ... → 2 * ε κ prof < 1` (and even
   eventual) Module-LWE privacy premise on the fixed `leveledParams1` instance via a uniform
   strict-PPT row-0 ternary distinguisher with advantage `> 1 / 2`, instantiates hoisted
   `bgvRegime_lt_one_of_margins` on a growing power-of-2 cyclotomic parameter family
   (`d κ = 2 ^ Nat.log 2 (κ + 4)`, `q₁ κ = 64 * (d κ) ^ 3 + 1`), and checks single extracted
   `(kGlue, sGlue, c, dGlue)` reduction tuples against finite-horizon state-cutoff `ε` surfaces
   (together with break-bound rejection on zero secret and noise).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BGV Probability
  Probability.ControlTime Turing.MultiTapeTM
open scoped Matrix NNReal

/-! ### Direct Computable Evaluations -/

/-- Direct computable checks of `centerLiftPoly` across the `q / 2` boundary and `roundCongruent`
preserving residues modulo `t = 2` and `t = 3`. -/
example :
    centerLiftPoly (Negacyclic.ofCoeffs ![0, 510, 511, 1020] : Negacyclic (ZMod 1021) 4) =
        Negacyclic.ofCoeffs ![0, 510, -510, -1] ∧
      roundCongruent 2 1021 127 501 = 63 ∧
      roundCongruent 2 1021 127 (-500) = -62 ∧
      roundCongruent 3 1000 100 331 = 34 ∧
      roundCongruent 3 1000 100 (-332) = -32 := by
  decide

/-! ### Concrete Multi-Premise Witness at `d = 4, t = 2, q₁ = 1021, q₀ = 127` -/

private def witnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
private def witnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
private def witnessA₁ : Negacyclic (ZMod 1021) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
private def witnessA₂ : Negacyclic (ZMod 1021) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
private def witnessE₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessE₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]

private def witnessRlkA : Fin 5 → Negacyclic (ZMod 1021) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503]]

private def witnessERlk : Fin 5 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1]]

private def witnessRlk : KeySwitchKey 4 1021 5 where
  entries j :=
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s₁ + (2 ^ (j.val * 2) : ZMod 1021) • (s₁ ^ 2) +
      (2 : ZMod 1021) • castPoly (witnessERlk j)⟩

private def witnessAutk : KeySwitchKey 4 1021 5 where
  entries j :=
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s₁ + (2 ^ (j.val * 2) : ZMod 1021) •
      galoisAutomorph 5 ⟨2, rfl⟩ s₁ + (2 : ZMod 1021) • castPoly (witnessERlk j)⟩

/-- Direct computable checks of `decrypt`, `+`, `mulRelin`, `modSwitch`, and `automorphKeySwitch` on
the concrete `d = 4, t = 2, q₁ = 1021, q₀ = 127` ciphertexts (without theorem rewriting). -/
example :
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    let s₀ : Negacyclic (ZMod 127) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s₁ witnessA₁ witnessE₁ witnessM₁
    let ct₂ := encrypt 2 s₁ witnessA₂ witnessE₂ witnessM₂
    let ct_mul := mulRelin 2 5 witnessRlk ct₁ ct₂
    decrypt 2 s₁ ct₁ = witnessM₁ ∧
      decrypt 2 s₁ (ct₁ + ct₂) = witnessM₁ + witnessM₂ ∧
      decrypt 2 s₁ ct_mul = witnessM₁ * witnessM₂ ∧
      decrypt 2 s₀ (modSwitch 2 1021 127 ct_mul) = witnessM₁ * witnessM₂ ∧
      decrypt 2 s₁ (automorphKeySwitch 2 5 5 ⟨2, rfl⟩ witnessAutk ct₁) =
        galoisAutomorph 5 ⟨2, rfl⟩ witnessM₁ := by
  decide

/-- Concrete multi-premise witness at `d = 4, t = 2, q₁ = 1021, q₀ = 127` exercising
`mul_phase_and_noise_le` and `modSwitch_phase_and_noise_le` with nonzero `e_ks`
(`‖v_mul‖_∞ ≤ 156`) and strict noise shrinkage (`‖v'‖_∞ < 25 < 156`); decryption of the same
ciphertexts is checked directly by the `decide` example above. -/
theorem witness_d4_t2_q1021_q127 :
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    let s₀ : Negacyclic (ZMod 127) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s₁ witnessA₁ witnessE₁ witnessM₁
    let ct₂ := encrypt 2 s₁ witnessA₂ witnessE₂ witnessM₂
    let ct_mul := mulRelin 2 5 witnessRlk ct₁ ct₂
    let ct_sw := modSwitch 2 1021 127 ct_mul
    let e_ks := polyDecomp 2 5 (ct₁.mask * ct₂.mask) ⬝ᵥ witnessERlk
    e_ks ≠ 0 ∧
      (∃ v_mul : Negacyclic ℤ 4, ct_mul.phase s₁ = castPoly v_mul ∧
        castPoly (q := 2) v_mul = witnessM₁ * witnessM₂ ∧
        ∀ i : Fin 4, |v_mul.coeffs i| ≤ 156) ∧
      (∃ v' : Negacyclic ℤ 4, ct_sw.phase s₀ = castPoly v' ∧
        castPoly (q := 2) v' = witnessM₁ * witnessM₂ ∧
        ∀ i : Fin 4, |(v'.coeffs i : ℝ)| < 25) := by
  dsimp only
  set s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
  set s₀ : Negacyclic (ZMod 127) 4 := castPoly witnessS
  set ct₁ := encrypt 2 s₁ witnessA₁ witnessE₁ witnessM₁
  set ct₂ := encrypt 2 s₁ witnessA₂ witnessE₂ witnessM₂
  set ct_mul := mulRelin 2 5 witnessRlk ct₁ ct₂
  set ct_sw := modSwitch 2 1021 127 ct_mul
  have hs_bd : ∀ i : Fin 4, |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have herlk_bd : ∀ (j : Fin 5) (i : Fin 4), |(witnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsKSK 2 s₁ (s₁ ^ 2) witnessRlk fun j => ((2 : ℕ) : ℤ) • witnessERlk j := fun j => by
    simp only [Ciphertext.phase, witnessRlk, s₁]
    rw [castPoly_smul_nat]
    simp only [Nat.cast_ofNat]
    abel
  let v₁ : Negacyclic ℤ 4 := centerLiftPoly witnessM₁ + ((2 : ℕ) : ℤ) • witnessE₁
  let v₂ : Negacyclic ℤ 4 := centerLiftPoly witnessM₂ + ((2 : ℕ) : ℤ) • witnessE₂
  have hv₁_bd : ∀ i : Fin 4, |v₁.coeffs i| ≤ (3 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂_bd : ∀ i : Fin 4, |v₂.coeffs i| ≤ (3 : ℕ) := fun i => by fin_cases i <;> decide
  have hph₁ : ct₁.phase s₁ = castPoly v₁ := phase_encrypt 2 s₁ _ _ _
  have hph₂ : ct₂.phase s₁ = castPoly v₂ := phase_encrypt 2 s₁ _ _ _
  have hm₁_mod : castPoly (q := 2) v₁ = witnessM₁ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hm₂_mod : castPoly (q := 2) v₂ = witnessM₂ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  obtain ⟨hmul_ph, hmul_mod, hmul_bd⟩ := mul_phase_and_noise_le (t := 2) 2 5 1 3 3
    (by decide) s₁ witnessRlk witnessERlk hrlk herlk_bd ct₁ ct₂ v₁ v₂ _ _
    hph₁ hph₂ hm₁_mod hm₂_mod hv₁_bd hv₂_bd
  let v_mul : Negacyclic ℤ 4 :=
    v₁ * v₂ + ((2 : ℕ) : ℤ) • (polyDecomp 2 5 (ct₁.mask * ct₂.mask) ⬝ᵥ witnessERlk)
  have hv_mul_bd : ∀ i : Fin 4, |v_mul.coeffs i| ≤ 156 := fun i =>
    (hmul_bd i).trans (by decide : ((4 * 3 * 3 + 2 * 5 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℤ) ≤ 156)
  obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ := modSwitch_phase_and_noise_le (t := 2)
    (q := 1021) (q' := 127) (B_s := 1) (by decide) (by decide) (by decide)
    witnessS hs_bd ct_mul v_mul hmul_ph
  have hv'_lt : ∀ i : Fin 4, |(v'.coeffs i : ℝ)| < 25 := fun i => by
    have h1 := hsw_bd i
    have h2 : |(v_mul.coeffs i : ℝ)| ≤ 156 := by exact_mod_cast hv_mul_bd i
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (127 : ℝ) / 1021 by positivity)
    linarith
  exact ⟨by decide, ⟨v_mul, hmul_ph, hmul_mod, hv_mul_bd⟩,
    ⟨v', hsw_ph, hsw_cast.trans hmul_mod, hv'_lt⟩⟩

/-! ### Concrete 1-Level `LeveledParams` & `leveledEval_correct_of_chain` Witness -/

private def leveledParams1 : LeveledParams 4 2 1 where
  q := fun ℓ => if ℓ = 0 then 127 else 15001
  b := fun _ => 2
  ksLen := fun _ => 7
  freshBd := 3
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos ℓ hℓ := by interval_cases ℓ <;> decide
  hq_mono ℓ hℓ := by interval_cases ℓ; decide
  hq_mod ℓ hℓ := by interval_cases ℓ; decide
  hq_decomp ℓ hℓ := by interval_cases ℓ <;> decide

/-- Concrete 1-level `leveledEval_correct_of_chain` witness at
`d = 4, t = 2, L = 1, q₁ = 15001, q₀ = 127`: satisfies `SatisfiesChain 1 10` and
`2 * (1 * 10) < 127`, evaluating a depth-1 multiplication circuit
`mulModSwitch (input 0) (input 1)` with nonzero KSK errors to `witnessM₁ * witnessM₂`. -/
theorem witness_leveled_d4_t2_L1 :
    let P := leveledParams1
    let e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ 4 := fun _ _ => witnessE₁
    let rlk : ∀ j, KeySwitchKey 4 (P.q j) (P.ksLen j) := fun j =>
      ⟨fun r =>
        let s : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessS
        let a : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessE₂
        ⟨a, a * s + (2 ^ (r.val * P.b j) : ZMod (P.q j)) • (s ^ 2) +
          (2 : ZMod (P.q j)) • castPoly (q := P.q j) (e_rlk j r)⟩⟩
    let inputs : ℕ → Negacyclic (ZMod 2) 4 := fun idx => if idx = 0 then witnessM₁ else witnessM₂
    let cts : ℕ → Ciphertext 4 (P.q 1) := fun idx =>
      encrypt 2 (castPoly witnessS) (castPoly witnessE₂) witnessE₁ (inputs idx)
    let c : Circuit 4 2 1 0 := .mulModSwitch (by decide) (.input 0) (.input 1)
    P.SatisfiesChain 1 10 ∧
      decrypt 2 (castPoly (q := P.q 0) witnessS) (c.evalCt P rlk cts) =
        witnessM₁ * witnessM₂ := by
  dsimp only
  set P := leveledParams1
  set e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ 4 := fun _ _ => witnessE₁
  set rlk : ∀ j, KeySwitchKey 4 (P.q j) (P.ksLen j) := fun j =>
    ⟨fun r =>
      let s : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessS
      let a : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessE₂
      ⟨a, a * s + (2 ^ (r.val * P.b j) : ZMod (P.q j)) • (s ^ 2) +
        (2 : ZMod (P.q j)) • castPoly (q := P.q j) (e_rlk j r)⟩⟩
  set inputs : ℕ → Negacyclic (ZMod 2) 4 := fun idx => if idx = 0 then witnessM₁ else witnessM₂
  set cts : ℕ → Ciphertext 4 (P.q 1) := fun idx =>
    encrypt 2 (castPoly witnessS) (castPoly witnessE₂) witnessE₁ (inputs idx)
  have hchain : P.SatisfiesChain 1 10 := by
    refine ⟨by norm_num, by norm_num [P, leveledParams1], fun j hj => ?_, fun j hj => ?_⟩
    · interval_cases j
      norm_num [P, leveledParams1]
    · interval_cases j
      norm_num [P, leveledParams1]
  refine ⟨hchain, ?_⟩
  have hs : ∀ i : Fin 4, |witnessS.coeffs i| ≤ P.secretBd := fun i => by
    fin_cases i <;> decide
  have hrlk : P.ValidRelinKeys witnessS rlk e_rlk :=
    ⟨fun j _ r => by
      simp only [Ciphertext.phase, rlk]
      rw [castPoly_smul_nat]
      simp only [Nat.cast_ofNat]
      abel,
     fun _ _ _ i => by
       dsimp only [e_rlk, P, leveledParams1]
       fin_cases i <;> decide⟩
  have hfresh : P.ValidFreshInputs witnessS inputs cts := fun idx => by
    refine ⟨centerLiftPoly (inputs idx) + ((2 : ℕ) : ℤ) • witnessE₁,
      phase_encrypt 2 _ _ _ _,
      by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
      fun i => ?_⟩
    dsimp only [inputs, P, leveledParams1]
    by_cases hidx : idx = 0
    · simp only [hidx, ↓reduceIte]
      fin_cases i <;> decide
    · simp only [hidx, ↓reduceIte]
      fin_cases i <;> decide
  exact leveledEval_correct_of_chain P witnessS hs rlk e_rlk hrlk inputs cts hfresh hchain
    (by norm_num [P, leveledParams1]) (.mulModSwitch (by decide) (.input 0) (.input 1))
    (by decide)

/-! ### Nonvacuity of `BGV.CircularSecure` -/

private def firstBPos (_ : ℕ) (word : List Bool) : ProbComp Bool :=
  pure (decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.headD 0))

private theorem firstBPos_ppt : IsPPT encBool firstBPos := by
  have hdec := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hread : ComputableInPolyTime
      (fun word =>
        decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.headD 0))
      encBits encBool := by
    polytime
  exact hread.isPPTOn.preprocess (by polytime)

private theorem firstBPos_decode
    (p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)) :
    decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
      (ModuleLWE.encodeSample p)).2.headD 0) = decide (0 < (p.2 0 0).val) := by
  rw [ModuleLWE.encodeSample, Decoder.decode_enc]
  rfl

private theorem distinguishingGame_zeroReal (κ : ℕ) :
    distinguishingGame
      (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
        zeroRank1Law zeroRank1Law κ)
      (firstBPos κ) = PMF.pure false := by
  have hzero (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)) :
      decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (ModuleLWE.encodeSample (A, ModuleLWE.sample A (0 : Fin 1 → Fin 1 → ZMod 2) 0))).2.headD 0)
      = false := by
    rw [firstBPos_decode, zeroSecret_sample_eq_zero]
    rfl
  simp only [distinguishingGame_eq_bind, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, zeroRank1Law,
    firstBPos, pmf_norm, hzero, PMF.bind_const]

private theorem distinguishingGame_uniform_apply (κ : ℕ) :
    distinguishingGame
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
      (firstBPos κ) true = 2⁻¹ := by
  simpa only [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble, firstBPos,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    firstBPos_decode] using uniform_rank1_mod2_prob_half (fun p => decide (0 < (p.2 0 0).val))
    (by decide)

/-- `BGV.CircularSecure` fails when the secret and error laws are point-mass zero at
`d = 1, q = 2`: projecting to rank-1 `DecisionModuleLWEWith` gives constant distinguishing
advantage `1 / 2`. -/
theorem not_circularSecure_zeroSecretNoise :
    ¬ CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law := by
  intro hcirc
  have hneg := hcirc.decisionModuleLWEWith.encoded firstBPos firstBPos_ppt
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
          zeroRank1Law zeroRank1Law κ) (firstBPos κ))
      (distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
        (firstBPos κ)) = 2⁻¹ := by
    rw [Game.advantage, distinguishingGame_zeroReal, Game.succProbability, Game.succProbability,
      distinguishingGame_uniform_apply, PMF.pure_apply, ite_eq_right (by decide)]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    ennreal_to_nnreal
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-- External-`module` definitional unfolding witnesses confirming that all nine BGV security-law,
encoded-ensemble, and circular-security definitions are `@[expose]`d to downstream modules. -/
example (errLaw secLaw : PMF (Negacyclic (ZMod 2) 1))
    (s : Negacyclic (ZMod 2) 1) (m : Negacyclic (ZMod 1) 1) :
    (encryptLaw errLaw s m = do
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod 2) 1)
        let e ← errLaw
        return encryptMod 1 s a e m) ∧
      (ciphertextLaw secLaw errLaw m = do
        let s' ← secLaw
        encryptLaw errLaw s' m) ∧
      (encodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
          (fun _ => secLaw) (fun _ => errLaw) (fun _ => m) 0 =
        (ciphertextLaw secLaw errLaw m).map encodeCiphertext) ∧
      (withEvalKeysLaw 1 1 1 ⟨0, rfl⟩ secLaw errLaw m = do
        let s' ← secLaw
        let rlk ← kskLaw 1 1 (errLaw.map ((1 : ZMod 2) • ·)) s' (s' ^ 2)
        let autk ← kskLaw 1 1 (errLaw.map ((1 : ZMod 2) • ·)) s'
          (galoisAutomorph 1 ⟨0, rfl⟩ s')
        let ct ← encryptLaw errLaw s' m
        return (⟨rlk, autk⟩, ct)) ∧
      (withUniformEvalKeysLaw 1 secLaw errLaw m = do
        let evk ← PMF.uniformOfFintype (EvalKeyPair 1 2 1)
        let ct ← ciphertextLaw secLaw errLaw m
        return (evk, ct)) ∧
      (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law 0 = do
        let s' ← zeroRank1Law 0
        let sP := Negacyclic.ofCoeffs (s' 0)
        let rlk ← kskLaw 1 1 ((polyLaw (zeroRank1Law 0)).map ((1 : ZMod 2) • ·)) sP (sP ^ 2)
        let autk ← kskLaw 1 1 ((polyLaw (zeroRank1Law 0)).map ((1 : ZMod 2) • ·)) sP
          (galoisAutomorph 1 ⟨0, rfl⟩ sP)
        let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2))
        let e ← zeroRank1Law 0
        return encodeEvalAndSample ⟨rlk, autk⟩
          (ModuleLWE.encodeSample (A, ModuleLWE.sample A s' e))) ∧
      (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) 0 = do
        let evk ← PMF.uniformOfFintype (EvalKeyPair 1 2 1)
        let p ← PMF.uniformOfFintype
          (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2))
        return encodeEvalAndSample evk (ModuleLWE.encodeSample p)) ∧
      (CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law ↔
        ComputationallyIndistinguishable
          (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
            (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law)
          (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1))) ∧
      (evalKeyEncodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law (fun _ => m) 0 =
        (withEvalKeysLaw 1 1 1 ⟨0, rfl⟩ (polyLaw (zeroRank1Law 0)) (polyLaw (zeroRank1Law 0)) m).map
          fun x => encodeEvalAndSample x.1 (encodeCiphertext x.2)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl⟩

/-! ### Concrete Finite-Control Security, Noise Margins, and Breaks (`BGV.Concrete`) -/

/-- Dimensionless `< 1` noise-margin criteria on `leveledParams1` and `modSwitch`. -/
example (s a : Negacyclic (ZMod 127) 4) (m : Negacyclic (ZMod 2) 4) :
    leveledParams1.SatisfiesChain 1 10 ∧
      ((PMF.pure (0 : Negacyclic ℤ 4)).toOuterMeasure
        {e | decrypt 2 s (encrypt 2 s a e m) ≠ m}).toReal < 1 ∧
      (∃ v' : Negacyclic ℤ 4,
        (modSwitch 2 1021 127 (encrypt 2 (castPoly witnessS) (castPoly witnessE₂) witnessE₁
          witnessM₁)).phase (castPoly (q := 127) witnessS) = castPoly (q := 127) v' ∧
        castPoly (q := 2) v' = witnessM₁ ∧
        (∀ i : Fin 4, |(v'.coeffs i : ℝ)| ≤ 25)) := by
  refine ⟨⟨by norm_num, by norm_num [leveledParams1],
      fun j hj => by interval_cases j; norm_num [leveledParams1],
      fun j hj => by interval_cases j; norm_num [leveledParams1]⟩,
    (decryptFailProb_le_mul_of_coordTail (B_e := 0) (p_coord := 0) (PMF.pure 0) s a m (by decide)
      (fun i => by
        rw [PMF.toOuterMeasure_apply, tsum_eq_single (0 : Negacyclic ℤ 4)]
        · simp only [Set.mem_ofPred_eq, Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero,
            Nat.cast_zero, lt_irrefl, not_false_eq_true, Set.indicator_of_notMem,
            ENNReal.toReal_zero, le_rfl]
        · intro x hx
          simp only [PMF.pure_apply, hx, ↓reduceIte, Set.indicator_apply, ite_self])).trans_lt
      (by norm_num), ?_⟩
  let ct := encrypt 2 (castPoly (q := 1021) witnessS) (castPoly witnessE₂) witnessE₁ witnessM₁
  let v : Negacyclic ℤ 4 := centerLiftPoly witnessM₁ + ((2 : ℕ) : ℤ) • witnessE₁
  obtain ⟨v', hph', hcast', hv', _⟩ := modSwitch_shrinks_of_margin (d := 4) (t := 2) (q := 1021)
    (q' := 127) (B_s := 1) (by decide) (by decide) (by decide) (by decide) witnessS
    (fun i => by fin_cases i <;> decide) ct v witnessM₁ (phase_encrypt 2 _ _ _ _)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]) (B := 25)
    (by norm_num) (fun i => by
      have hi : |v.coeffs i| ≤ 25 := by fin_cases i <;> decide
      exact_mod_cast hi) (by norm_num) (by norm_num)
  exact ⟨v', hph', hcast', hv'⟩

private noncomputable def ternaryLaw (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.uniformOfFintype (Fin d → Fin 3)).map fun v =>
    Negacyclic.ofCoeffs fun i => (v i : ℤ) - 1

private theorem ternaryLaw_support_le (d : ℕ) {s : Negacyclic ℤ d}
    (hs : s ∈ (ternaryLaw d).support) (i : Fin d) : |s.coeffs i| ≤ (1 : ℕ) := by
  rw [ternaryLaw, PMF.mem_support_map_iff] at hs
  obtain ⟨v, -, rfl⟩ := hs
  have hv := (v i).isLt
  dsimp only [Negacyclic.ofCoeffs]
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem ternaryLaw_tail_zero (d : ℕ) (i : Fin d) :
    ((ternaryLaw d).toOuterMeasure {e | ((1 : ℕ) : ℤ) < |e.coeffs i|}).toReal ≤ 0 := by
  rw [PMF.toOuterMeasure_apply]
  have hzero : ∀ e, {e : Negacyclic ℤ d | ((1 : ℕ) : ℤ) < |e.coeffs i|}.indicator
      (fun x => ternaryLaw d x) e = 0 := fun e => by
    by_cases he : e ∈ {e : Negacyclic ℤ d | ((1 : ℕ) : ℤ) < |e.coeffs i|}
    · rw [Set.indicator_of_mem he]
      by_contra hne
      have hbd := ternaryLaw_support_le d ((PMF.mem_support_iff _ _).mpr hne) i
      exact absurd he (not_lt.mpr hbd)
    · exact Set.indicator_of_notMem he _
  simp only [hzero, tsum_zero, ENNReal.toReal_zero, le_rfl]

private def ternaryVals : List ℕ := [15000, 0, 1]

private def ternaryTuples : List (List ℕ) :=
  ternaryVals.flatMap fun c0 =>
    ternaryVals.flatMap fun c1 =>
      ternaryVals.flatMap fun c2 =>
        ternaryVals.map fun c3 => [c0, c1, c2, c3]

private def ternaryRow0Word (w : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode w
  let row := (Decoder.nat.list.list.decode p.1).headD []
  let b0 := p.2.headD 0
  let a0 := row.headD 0
  let a1 := row.tail.headD 0
  let a2 := row.tail.tail.headD 0
  let a3 := row.tail.tail.tail.headD 0
  ternaryTuples.any fun cs =>
    let dot := a0 * cs.headD 0 + a1 * cs.tail.headD 0 +
      a2 * cs.tail.tail.headD 0 + a3 * cs.tail.tail.tail.headD 0
    decide ((b0 + 1) % 15001 = dot % 15001) ||
      decide (b0 % 15001 = dot % 15001) ||
      decide (b0 % 15001 = (dot + 1) % 15001)

private def ternaryRow0Distinguisher :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 4) (fun _ => 15001) :=
  ModuleLWE.Distinguisher.ofWords fun _ w => pure (ternaryRow0Word w)

private def row0TernaryPred (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 4 → ZMod 15001))
    (x : ZMod 15001) : Prop :=
  ∃ v : Fin 4 → Fin 3,
    let s := ∑ j : Fin 4, Cslib.rotMatrix (A 0 0) 0 j * (((v j : ℤ) - 1 : ℤ) : ZMod 15001)
    x + 1 = s ∨ x = s ∨ x = s + 1

private theorem computableInPolyTime_ternaryRow0Word :
    ComputableInPolyTime ternaryRow0Word encBits encBool := by
  have hdec := ModuleLWE.sampleDecoder.computableInPolyTime
  have hmat := Decoder.nat.list.list.computableInPolyTime
  have hconst : ComputableInPolyTime (fun _ : List Bool => ternaryTuples) encBits
      (encList (encList encNat)) := ComputableInPolyTime.const ternaryTuples
  have hf1 : ComputableInPolyTime (fun p : List Bool × List ℕ =>
      (ModuleLWE.sampleDecoder.decode p.1).1) (encProd encBits (encList encNat)) encBits :=
    (ComputableInPolyTime.fst encBits (encList encNat)).comp
      (hdec.comp (ComputableInPolyTime.fst encBits (encList encNat)))
  have hrow : ComputableInPolyTime (fun p : List Bool × List ℕ =>
      (Decoder.nat.list.list.decode (ModuleLWE.sampleDecoder.decode p.1).1).headD [])
      (encProd encBits (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.headD (encA := encList encNat) []).comp (hmat.comp hf1)
  have hb0 : ComputableInPolyTime (fun p : List Bool × List ℕ =>
      (ModuleLWE.sampleDecoder.decode p.1).2.headD 0)
      (encProd encBits (encList encNat)) encNat :=
    (ComputableInPolyTime.headD (encA := encNat) 0).comp
      ((ComputableInPolyTime.snd encBits (encList encNat)).comp
        (hdec.comp (ComputableInPolyTime.fst encBits (encList encNat))))
  have hcs : ComputableInPolyTime (fun p : List Bool × List ℕ => p.2)
      (encProd encBits (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd encBits (encList encNat)
  have hdot : ComputableInPolyTime (fun p : List Bool × List ℕ =>
      let row := (Decoder.nat.list.list.decode (ModuleLWE.sampleDecoder.decode p.1).1).headD []
      row.headD 0 * p.2.headD 0 + row.tail.headD 0 * p.2.tail.headD 0 +
        row.tail.tail.headD 0 * p.2.tail.tail.headD 0 +
        row.tail.tail.tail.headD 0 * p.2.tail.tail.tail.headD 0)
      (encProd encBits (encList encNat)) encNat := by
    polytime
  have hm0 : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 % 15001)
      (encProd encNat encNat) encNat := by polytime
  have hm1 : ComputableInPolyTime (fun q : ℕ × ℕ => (q.1 + 1) % 15001)
      (encProd encNat encNat) encNat := by polytime
  have hn0 : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 % 15001)
      (encProd encNat encNat) encNat := by polytime
  have hn1 : ComputableInPolyTime (fun q : ℕ × ℕ => (q.2 + 1) % 15001)
      (encProd encNat encNat) encNat := by polytime
  have hcmp : ComputableInPolyTime (fun q : ℕ × ℕ =>
      decide ((q.1 + 1) % 15001 = q.2 % 15001) ||
        decide (q.1 % 15001 = q.2 % 15001) ||
        decide (q.1 % 15001 = (q.2 + 1) % 15001))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.bool_or.comp ((hm1.decide_eq' hn0).prod (hm0.decide_eq' hn0))).prod
        (hm0.decide_eq' hn1))
  exact ComputableInPolyTime.anyWithInput hconst (hcmp.comp (hb0.prod hdot))

private theorem ternaryRow0Distinguisher_isPPT : ternaryRow0Distinguisher.IsPPT :=
  (computableInPolyTime_ternaryRow0Word.comp
    ((by polytime : ComputableInPolyTime Prod.snd (encProd encUnary encBits) encBits).comp
      (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl))).isPPTOn

private theorem encodeMatrix_row0_eq
    (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 4 → ZMod 15001)) :
    (Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).headD [] =
      [(Cslib.rotMatrix (A 0 0) 0 0).val, (Cslib.rotMatrix (A 0 0) 0 1).val,
        (Cslib.rotMatrix (A 0 0) 0 2).val, (Cslib.rotMatrix (A 0 0) 0 3).val] := by
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  have h (j : Fin 4) : (expandModuleMatrix A ⟨0, by decide⟩ ⟨j.val, by omega⟩).val =
      (Cslib.rotMatrix (A 0 0) 0 j).val := by
    have h0 : (⟨0, by decide⟩ : Fin (1 * 4)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 4)) := by
      decide
    have hj : (⟨j.val, by omega⟩ : Fin (1 * 4)) = finProdFinEquiv ((0 : Fin 1), j) := by
      fin_cases j <;> decide
    rw [h0, hj, expandModuleMatrix_apply]
  change (List.ofFn fun i : Fin 4 =>
      List.ofFn fun j : Fin 4 =>
        (expandModuleMatrix A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).val).headD [] = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons, Fin.val_zero, Fin.val_succ,
    zero_add, Nat.reduceAdd]
  exact congrArg₂ List.cons (h 0)
    (congrArg₂ List.cons (h 1) (congrArg₂ List.cons (h 2) (congrArg₂ List.cons (h 3) rfl)))

private theorem mem_ternaryVals_iff {c : ℕ} :
    c ∈ ternaryVals ↔ ∃ v : Fin 3, (((v : ℤ) - 1 : ℤ) : ZMod 15001).val = c := by
  constructor
  · intro hc
    simp only [ternaryVals, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · rintro ⟨v, rfl⟩
    fin_cases v <;> decide

private theorem mem_ternaryTuples_iff {cs : List ℕ} :
    cs ∈ ternaryTuples ↔ ∃ v : Fin 4 → Fin 3,
      cs = [(((v 0 : ℤ) - 1 : ℤ) : ZMod 15001).val, (((v 1 : ℤ) - 1 : ℤ) : ZMod 15001).val,
        (((v 2 : ℤ) - 1 : ℤ) : ZMod 15001).val, (((v 3 : ℤ) - 1 : ℤ) : ZMod 15001).val] := by
  simp only [ternaryTuples, List.mem_flatMap, List.mem_map, mem_ternaryVals_iff]
  constructor
  · rintro ⟨_, ⟨v0, rfl⟩, _, ⟨v1, rfl⟩, _, ⟨v2, rfl⟩, _, ⟨v3, rfl⟩, rfl⟩
    exact ⟨![v0, v1, v2, v3], rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v 0, rfl⟩, _, ⟨v 1, rfl⟩, _, ⟨v 2, rfl⟩, _, ⟨v 3, rfl⟩, rfl⟩

open Classical in
private theorem ternaryRow0Word_encodeSample
    (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 4 → ZMod 15001))
    (b : Fin 1 → Fin 4 → ZMod 15001) :
    ternaryRow0Word (ModuleLWE.encodeSample (A, b)) =
      decide (row0TernaryPred A (b 0 0)) := by
  have hb0 : (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).2.headD 0 =
      (b 0 0).val := by
    rw [ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
    exact ModuleLWE.flattenPolyVec_headD_zero zero_lt_one (by decide) b
  have hrow : (Decoder.nat.list.list.decode
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).1).headD [] =
      [(Cslib.rotMatrix (A 0 0) 0 0).val, (Cslib.rotMatrix (A 0 0) 0 1).val,
        (Cslib.rotMatrix (A 0 0) 0 2).val, (Cslib.rotMatrix (A 0 0) 0 3).val] := by
    rw [ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
    exact encodeMatrix_row0_eq A
  have hmod_iff (m n : ℕ) : m % 15001 = n % 15001 ↔ (m : ZMod 15001) = (n : ZMod 15001) :=
    (ZMod.natCast_eq_natCast_iff' m n 15001).symm
  have hdot (v : Fin 4 → Fin 3) :
      (((Cslib.rotMatrix (A 0 0) 0 0).val * (((v 0 : ℤ) - 1 : ℤ) : ZMod 15001).val +
        (Cslib.rotMatrix (A 0 0) 0 1).val * (((v 1 : ℤ) - 1 : ℤ) : ZMod 15001).val +
        (Cslib.rotMatrix (A 0 0) 0 2).val * (((v 2 : ℤ) - 1 : ℤ) : ZMod 15001).val +
        (Cslib.rotMatrix (A 0 0) 0 3).val * (((v 3 : ℤ) - 1 : ℤ) : ZMod 15001).val : ℕ) :
        ZMod 15001) =
        ∑ j : Fin 4, Cslib.rotMatrix (A 0 0) 0 j * (((v j : ℤ) - 1 : ℤ) : ZMod 15001) := by
    rw [Fin.sum_univ_four]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [ternaryRow0Word, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    hb0, hrow, mem_ternaryTuples_iff, row0TernaryPred]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hcond⟩
    simp only [List.headD_cons, List.tail_cons, hmod_iff, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_zmod_val, hdot v] at hcond
    exact ⟨v, by rcases hcond with (h | h) | h <;> tauto⟩
  · rintro ⟨v, hv⟩
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    simp only [List.headD_cons, List.tail_cons, hmod_iff, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_zmod_val, hdot v]
    rcases hv with h | h | h <;> tauto

private theorem ternaryRow0_realGame_eq_one (κ : ℕ) :
    ModuleLWE.realGame
      ((ternaryLaw 4).map fun s _ => (castPoly (q := 15001) s).coeffs)
      ((ternaryLaw 4).map fun e _ => (castPoly (q := 15001) e).coeffs)
      (ternaryRow0Distinguisher κ) true = 1 := by
  classical
  have htrue (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 4 → ZMod 15001)) (vs ve : Fin 4 → Fin 3) :
      ternaryRow0Word (ModuleLWE.encodeSample (A,
        ModuleLWE.sample A
          (fun _ => (castPoly (q := 15001) (Negacyclic.ofCoeffs fun i => (vs i : ℤ) - 1)).coeffs)
          (fun _ => (castPoly (q := 15001) (Negacyclic.ofCoeffs fun i => (ve i : ℤ) - 1)).coeffs)))
        = true := by
    rw [ternaryRow0Word_encodeSample, decide_eq_true_iff]
    refine ⟨vs, ?_⟩
    have hsam : (ModuleLWE.sample A
        (fun _ => (castPoly (q := 15001) (Negacyclic.ofCoeffs fun i => (vs i : ℤ) - 1)).coeffs)
        (fun _ => (castPoly (q := 15001) (Negacyclic.ofCoeffs fun i => (ve i : ℤ) - 1)).coeffs))
        0 0 =
        (∑ j : Fin 4, Cslib.rotMatrix (A 0 0) 0 j * (((vs j : ℤ) - 1 : ℤ) : ZMod 15001)) +
          (((ve 0 : ℤ) - 1 : ℤ) : ZMod 15001) := by
      simp only [ModuleLWE.sample, Pi.add_apply, moduleSISMap, Fin.sum_univ_one,
        Cslib.negacyclicMul, Matrix.mulVec, dotProduct, castPoly, Negacyclic.coeffs_mapPoly,
        Int.coe_castRingHom]
    dsimp only
    rw [hsam]
    generalize ve 0 = x
    fin_cases x
    · left; simp only [Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_one]; ring
    · right; left; simp only [Nat.cast_one, sub_self, Int.cast_zero, add_zero]
    · right; right; simp only [Nat.cast_ofNat]; norm_num
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ternaryRow0Distinguisher,
    ModuleLWE.Distinguisher.ofWords, ternaryLaw, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def, ProbComp.eval_pure, htrue, PMF.bind_const, PMF.pure_apply_self]

open Classical in
private theorem card_row0TernaryPred_le
    (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 4 → ZMod 15001)) :
    (Finset.univ.filter (row0TernaryPred A)).card ≤ 243 := by
  let f : (Fin 4 → Fin 3) × Fin 3 → ZMod 15001 := fun p =>
    (∑ j : Fin 4, Cslib.rotMatrix (A 0 0) 0 j * (((p.1 j : ℤ) - 1 : ℤ) : ZMod 15001)) +
      (((p.2 : ℤ) - 1 : ℤ) : ZMod 15001)
  have hsub : Finset.univ.filter (row0TernaryPred A) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hx with ⟨v, h | h | h⟩
    · exact ⟨(v, 0), by
        dsimp only [f]; rw [← h]
        simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_one]; ring⟩
    · exact ⟨(v, 1), by
        dsimp only [f]; rw [← h]
        simp only [Fin.val_one, Nat.cast_one, sub_self, Int.cast_zero, add_zero]⟩
    · exact ⟨(v, 2), by
        dsimp only [f]; rw [h]; simp only [Fin.val_two, Nat.cast_ofNat]; norm_num⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    decide))

private theorem ternaryRow0_randomGame_le (κ : ℕ) :
    ModuleLWE.randomGame (ternaryRow0Distinguisher κ) true ≤ (243 : ENNReal) / 15001 := by
  classical
  have hinner (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 4 → ZMod 15001)) :
      ((PMF.uniformOfFintype (Fin 1 → Fin 4 → ZMod 15001)).bind fun b =>
        PMF.pure (ternaryRow0Word (ModuleLWE.encodeSample (A, b)))) true ≤
        (243 : ENNReal) / 15001 := by
    simp only [ternaryRow0Word_encodeSample, Cslib.Probability.PMF.bind_pure_decide_apply_true]
    let e : (Fin 1 → Fin 4 → ZMod 15001) ≃ ZMod 15001 × (Fin 3 → ZMod 15001) :=
      (Equiv.funUnique (Fin 1) _).trans (Fin.insertNthEquiv (fun _ => ZMod 15001) 0).symm
    have hset : {b : Fin 1 → Fin 4 → ZMod 15001 | row0TernaryPred A (b 0 0)} =
        {b | row0TernaryPred A (e b).1} := rfl
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (row0TernaryPred A)]
    refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div (A := 243) (B := 15001)
      (by omega) ?_
    rw [ZMod.card, mul_comm (243 : ℕ)]
    exact Nat.mul_le_mul_left 15001 (card_row0TernaryPred_le A)
  rw [ModuleLWE.randomGame_eq, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
    PMF.bind_apply]
  refine (tsum_le_tsum fun A => mul_le_mul_right (by
    simpa only [PMF.bind_map, Function.comp_def, ternaryRow0Distinguisher,
      ModuleLWE.Distinguisher.ofWords, ProbComp.eval_pure] using hinner A) _).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Negative witness on fixed `leveledParams1` (`d = 4, q₁ = 15001`, ternary secret and error):
no concrete `WithinModuleLWEControl` bound `ε` can satisfy the old per-`κ` `∀ κ prof, ... →
2 * ε κ prof < 1` premise, or even the eventual `∀ prof, ... → ∀ᶠ κ in Filter.atTop,
2 * ε κ prof < 1` premise on this constant family, because `ternaryRow0Distinguisher` achieves
advantage `≥ 1 - 243 / 15001 > 1 / 2` at every `κ`. -/
theorem not_leveledParams1_bgvRegime_premise :
    (¬ ∃ ε : ℕ → ControlProfile → ℝ≥0,
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 4)
            (fun _ => 15001)) κ =>
            ModuleLWE.realGame
              ((ternaryLaw 4).map fun s _ => (castPoly (q := 15001) s).coeffs)
              ((ternaryLaw 4).map fun e _ => (castPoly (q := 15001) e).coeffs) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) (fun _ => 4) (fun _ => 15001)) ε ∧
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop, 2 * ε κ prof < 1)) ∧
    (¬ ∃ ε : ℕ → ControlProfile → ℝ≥0,
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 4)
            (fun _ => 15001)) κ =>
            ModuleLWE.realGame
              ((ternaryLaw 4).map fun s _ => (castPoly (q := 15001) s).coeffs)
              ((ternaryLaw 4).map fun e _ => (castPoly (q := 15001) e).coeffs) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) (fun _ => 4) (fun _ => 15001)) ε ∧
        (∀ κ prof, PolynomiallyBounded prof.profile → 2 * ε κ prof < 1)) := by
  have hmain : ¬ ∃ ε : ℕ → ControlProfile → ℝ≥0,
      Game.IndistinguishableWithin
        (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 4)
          (fun _ => 15001)) κ =>
          ModuleLWE.realGame
            ((ternaryLaw 4).map fun s _ => (castPoly (q := 15001) s).coeffs)
            ((ternaryLaw 4).map fun e _ => (castPoly (q := 15001) e).coeffs) (D κ))
        (fun D κ => ModuleLWE.randomGame (D κ))
        (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) (fun _ => 4) (fun _ => 15001)) ε ∧
      (∀ prof, PolynomiallyBounded prof.profile →
        ∀ᶠ κ in Filter.atTop, 2 * ε κ prof < 1) := by
    rintro ⟨ε, hlwe, hpriv⟩
    obtain ⟨prof, hpoly, hprof⟩ :=
      exists_withinControlProfile_of_isPPTOn ternaryRow0Distinguisher_isPPT
    obtain ⟨κ, hlt⟩ := (hpriv prof hpoly).exists
    set greal := ModuleLWE.realGame
      ((ternaryLaw 4).map fun s _ => (castPoly (q := 15001) s).coeffs)
      ((ternaryLaw 4).map fun e _ => (castPoly (q := 15001) e).coeffs)
      (ternaryRow0Distinguisher κ)
    set grand := ModuleLWE.randomGame (ternaryRow0Distinguisher κ)
    have hbound : Game.advantage greal grand ≤ ε κ prof :=
      hlwe κ prof ternaryRow0Distinguisher (hprof κ)
    have hreal : Game.succProbability greal = 1 := by
      rw [Game.succProbability, ternaryRow0_realGame_eq_one, ENNReal.toNNReal_one]
    have hrand : Game.succProbability grand ≤ (243 : ℝ≥0) / 15001 := by
      rw [Game.succProbability]
      have hle := ENNReal.toNNReal_mono (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (ternaryRow0_randomGame_le κ)
      simpa only [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat] using hle
    have hr : (Game.succProbability grand : ℝ) ≤ 243 / 15001 := by exact_mod_cast hrand
    have h1 : (Game.advantage greal grand : ℝ) ≤ (ε κ prof : ℝ) := by exact_mod_cast hbound
    rw [Game.coe_advantage, hreal, NNReal.coe_one, abs_eq_self.mpr (by linarith)] at h1
    have hltR : 2 * (ε κ prof : ℝ) < 1 := by exact_mod_cast hlt
    linarith
  exact ⟨hmain, fun ⟨ε, hlwe, hall⟩ => hmain ⟨ε, hlwe, fun prof hpoly =>
    Filter.Eventually.of_forall fun κ => hall κ prof hpoly⟩⟩

/-! ### Positive Witness on a Growing Power-of-2 Cyclotomic BGV Family -/

private def growingExp (κ : ℕ) : ℕ := Nat.log 2 (κ + 4)

private def growingD (κ : ℕ) : ℕ := 2 ^ growingExp κ

private theorem two_le_growingExp (κ : ℕ) : 2 ≤ growingExp κ :=
  Nat.le_log_of_pow_le one_lt_two (by omega)

private theorem four_le_growingD (κ : ℕ) : 4 ≤ growingD κ :=
  calc (4 : ℕ) = 2 ^ 2 := by decide
    _ ≤ 2 ^ growingExp κ := Nat.pow_le_pow_right (by decide) (two_le_growingExp κ)

private theorem growingD_le (κ : ℕ) : growingD κ ≤ κ + 4 :=
  Nat.pow_log_le_self 2 (by omega)

private theorem lt_two_mul_growingD (κ : ℕ) : κ + 4 < 2 * growingD κ := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (κ + 4)
  simpa only [growingD, growingExp, pow_succ, mul_comm] using h

private theorem computableInPolyTime_growingD_unary :
    ComputableInPolyTime growingD encUnary encUnary :=
  ComputableInPolyTime.two_pow_unary
    (ComputableInPolyTime.unary_log_two.comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 4)))
    (PolyBounded.of_forall_le 4 1 fun κ => by
      have h := growingD_le κ
      simp only [encUnary_apply, List.length_replicate, pow_one]
      change growingD κ ≤ 4 * (κ + 1)
      omega)

private def growingQ (κ ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 4 * growingD κ + 5 else 64 * (growingD κ) ^ 3 + 1

private theorem growingQ_pos (κ ℓ : ℕ) (_ : ℓ ≤ 1) : 0 < growingQ κ ℓ := by
  dsimp only [growingQ]
  split_ifs
  · omega
  · positivity

private theorem growingQ_mono (κ ℓ : ℕ) (hℓ : ℓ < 1) : growingQ κ ℓ ≤ growingQ κ (ℓ + 1) := by
  interval_cases ℓ
  dsimp only [growingQ]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have hd := four_le_growingD κ
  have hcube : growingD κ ≤ (growingD κ) ^ 3 := le_self_pow₀ (by omega) (by decide)
  omega

private theorem growingQ_mod (κ ℓ : ℕ) (hℓ : ℓ < 1) :
    growingQ κ ℓ ≡ growingQ κ (ℓ + 1) [MOD 2] := by
  interval_cases ℓ
  dsimp only [growingQ]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.ModEq]
  omega

private theorem growingQ_decomp (κ ℓ : ℕ) (hℓ : ℓ ≤ 1) :
    growingQ κ ℓ ≤ 2 ^ ((3 * growingExp κ + 7) * 1) := by
  have hd := four_le_growingD κ
  have hcube : growingD κ ≤ (growingD κ) ^ 3 := le_self_pow₀ (by omega) (by decide)
  set k := 3 * growingExp κ + 6
  have hpow : 64 * (growingD κ) ^ 3 = 2 ^ k := by
    rw [growingD, ← pow_mul, show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add,
      show 6 + growingExp κ * 3 = k by omega]
  have htop : 64 * (growingD κ) ^ 3 + 1 ≤ 2 ^ ((3 * growingExp κ + 7) * 1) := by
    rw [show (3 * growingExp κ + 7) * 1 = k + 1 by omega, pow_succ 2 k, mul_two, hpow]
    exact add_le_add le_rfl Nat.one_le_two_pow
  dsimp only [growingQ]
  interval_cases ℓ
  · simp only [↓reduceIte]
    exact (by omega : 4 * growingD κ + 5 ≤ 64 * (growingD κ) ^ 3 + 1).trans htop
  · simpa only [one_ne_zero, ↓reduceIte] using htop

private def growingLeveledParams (κ : ℕ) : LeveledParams (growingD κ) 2 1 where
  q := growingQ κ
  b := fun _ => 1
  ksLen := fun _ => 3 * growingExp κ + 7
  freshBd := 3
  kskBd := 1
  secretBd := 1
  ht := le_rfl
  hq_pos := growingQ_pos κ
  hq_mono := growingQ_mono κ
  hq_mod := growingQ_mod κ
  hq_decomp := growingQ_decomp κ

private instance (κ : ℕ) : NeZero ((growingLeveledParams κ).q 1) :=
  ⟨(growingLeveledParams κ).q_ne_zero le_rfl⟩

private theorem three_mul_exp_add_seven_le (k : ℕ) (hk : 2 ≤ k) : 3 * k + 7 ≤ 4 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private theorem growingLeveledParams_satisfiesChain (κ : ℕ) :
    (growingLeveledParams κ).SatisfiesChain 1 (2 * (growingD κ : ℝ) + 2) := by
  have hdN := four_le_growingD κ
  have hd : (4 : ℝ) ≤ growingD κ := by exact_mod_cast hdN
  have hks : (3 * growingExp κ + 7 : ℝ) ≤ 4 * (growingD κ : ℝ) := by
    exact_mod_cast three_mul_exp_add_seven_le (growingExp κ) (two_le_growingExp κ)
  refine ⟨by linarith, by dsimp only [growingLeveledParams]; norm_num; linarith,
    fun j hj => ?_, fun j hj => ?_⟩
  · interval_cases j
    dsimp only [growingLeveledParams, growingQ]
    simp only [↓reduceIte, zero_add, one_ne_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_one, Nat.reduceSub, Nat.cast_one, mul_one, one_mul]
    rw [show ((2 : ℝ) / 2) * (1 + (growingD κ : ℝ)) = 1 + (growingD κ : ℝ) by ring]
    have hq1 : (0 : ℝ) < 64 * (growingD κ : ℝ) ^ 3 + 1 := by positivity
    rw [← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ hq1]
    have hnum : (growingD κ : ℝ) * (2 * (growingD κ : ℝ) + 2) * (2 * (growingD κ : ℝ) + 2) +
        2 * (3 * (growingExp κ : ℝ) + 7) * (growingD κ : ℝ) ≤
        (growingD κ : ℝ) * (2 * (growingD κ : ℝ) + 2) * (2 * (growingD κ : ℝ) + 2) +
        2 * (4 * (growingD κ : ℝ)) * (growingD κ : ℝ) := by
      gcongr
    have h1 := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ 4 * growingD κ + 5)
    nlinarith [sq_nonneg ((growingD κ : ℝ) - 4), sq_nonneg (growingD κ : ℝ)]
  · interval_cases j
    dsimp only [growingLeveledParams, growingQ]
    simp only [↓reduceIte, zero_add, one_ne_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul]
    have hq1 : (0 : ℝ) < 64 * (growingD κ : ℝ) ^ 3 + 1 := by positivity
    rw [show ((2 : ℝ) / 2) * (1 + (growingD κ : ℝ)) = 1 + (growingD κ : ℝ) by ring,
      ← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ hq1]
    nlinarith [sq_nonneg ((growingD κ : ℝ) - 4)]

private theorem coeffResidues_growing_zero (κ : ℕ) :
    coeffResidues (castPoly (q := (growingLeveledParams κ).q 1)
      (centerLiftPoly (0 : Negacyclic (ZMod 2) (growingD κ)))) = List.replicate (growingD κ) 0 := by
  refine List.ext_getElem
    (by simp only [coeffResidues, List.length_ofFn, one_mul, List.length_replicate])
    fun i hi _ => ?_
  simp [coeffResidues, flattenPolyVec, castPoly, centerLiftPoly]

private theorem coeffResidues_growing_one (κ : ℕ) :
    coeffResidues (castPoly (q := (growingLeveledParams κ).q 1)
      (centerLiftPoly (1 : Negacyclic (ZMod 2) (growingD κ)))) =
      1 :: List.replicate (growingD κ - 1) 0 := by
  have hd := four_le_growingD κ
  have hcube : growingD κ ≤ (growingD κ) ^ 3 := le_self_pow₀ (by omega) (by decide)
  have hq : 1 < (growingLeveledParams κ).q 1 := by
    dsimp only [growingLeveledParams, growingQ]; simp only [one_ne_zero, ↓reduceIte]; omega
  refine List.ext_getElem
    (by simp only [coeffResidues, List.length_ofFn, one_mul, List.length_cons,
      List.length_replicate]; omega) fun i hi _ => ?_
  have hi' : i < growingD κ := by simpa only [coeffResidues, List.length_ofFn, one_mul] using hi
  simp only [coeffResidues, flattenPolyVec, Function.comp_apply, Function.uncurry,
    List.getElem_ofFn, finProdFinEquiv_symm_apply, Fin.modNat, Nat.mod_eq_of_lt hi', castPoly,
    Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, centerLiftPoly, Negacyclic.coeffs_one]
  cases i with
  | zero =>
    simp only [↓reduceIte, List.getElem_cons_zero]
    have hv : (1 : ZMod 2).valMinAbs = 1 := by decide
    rw [hv, Int.cast_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq]
  | succ j =>
    simp [ZMod.valMinAbs_zero]

private def growingRlkFn (κ : ℕ) (s_int : Negacyclic ℤ (growingD κ)) (j : ℕ) :
    KeySwitchKey (growingD κ) ((growingLeveledParams κ).q j) ((growingLeveledParams κ).ksLen j) :=
  ⟨fun r =>
    let s : Negacyclic (ZMod ((growingLeveledParams κ).q j)) (growingD κ) := castPoly s_int
    let a : Negacyclic (ZMod ((growingLeveledParams κ).q j)) (growingD κ) := 1
    ⟨a, a * s + (2 ^ (r.val * (growingLeveledParams κ).b j) :
        ZMod ((growingLeveledParams κ).q j)) • (s ^ 2) +
      (2 : ZMod ((growingLeveledParams κ).q j)) •
        castPoly (Negacyclic.ofCoeffs fun _ => (1 : ℤ))⟩⟩

/-- Positive witness for hoisted `bgvRegime_lt_one_of_margins` on the growing power-of-2 cyclotomic
parameter family `growingLeveledParams` (`d κ = 2 ^ Nat.log 2 (κ + 4)`, `t = 2`, `L = 1`,
`q₀ = 4 * d κ + 5`, `q₁ = 64 * (d κ) ^ 3 + 1`, ternary secret and error, nonzero KSK error):
proves unbounded dimension growth and obtains fixed reduction overheads `(kGlue, sGlue, c, dGlue)`
ahead of `ε`, `hlwe`, and `hpriv_lt` that yield positive joint leveled evaluation success
probability at every `κ` and concrete `IndistinguishableWithin` single-ciphertext privacy whose
bound `2 * ε` stays eventually `< 1` along every fixed polynomial `ControlProfile`. -/
theorem witness_bgvRegime_growing :
    let inputsNat (κ idx : ℕ) : Negacyclic (ZMod 2) (growingD κ) :=
      if (⟨idx % 2, Nat.mod_lt idx (by decide)⟩ : Fin 2).val = 0 then 1 else 0
    (∀ M, ∃ κ, M ≤ growingD κ) ∧
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) growingD
            (fun κ => (growingLeveledParams κ).q 1)) κ =>
            ModuleLWE.realGame
              ((ternaryLaw (growingD κ)).map fun s _ =>
                (castPoly (q := (growingLeveledParams κ).q 1) s).coeffs)
              ((ternaryLaw (growingD κ)).map fun e _ =>
                (castPoly (q := (growingLeveledParams κ).q 1) e).coeffs) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) growingD
            (fun κ => (growingLeveledParams κ).q 1)) ε →
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop, 2 * ε κ prof < 1) →
        (∀ κ, 0 < 1 - (2 : ℝ) * (growingD κ : ℝ) * 0 ∧
          1 - (2 : ℝ) * (growingD κ : ℝ) * 0 ≤
            (((ternaryLaw (growingD κ)).bind fun s_int =>
                (Cslib.Probability.PMF.iid (ternaryLaw (growingD κ)) 2).map fun e_vec =>
                  (s_int, e_vec)).toOuterMeasure
              {p | ∀ c : Circuit (growingD κ) 2 1 0, c.maxAddFactor ≤ 1 →
                decrypt 2 (castPoly (q := (growingLeveledParams κ).q 0) p.1)
                  (c.evalCt (growingLeveledParams κ) (growingRlkFn κ p.1) fun idx =>
                    encrypt 2 (castPoly (q := (growingLeveledParams κ).q 1) p.1) 1
                      (p.2 ⟨idx % 2, Nat.mod_lt idx (by decide)⟩) (inputsNat κ idx)) =
                  c.evalPlain (inputsNat κ)}).toReal) ∧
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (encodedEnsemble growingD (fun k => (growingLeveledParams k).q 1) (fun _ => 2)
              (fun k =>
                (ternaryLaw (growingD k)).map (castPoly (q := (growingLeveledParams k).q 1)))
              (fun k =>
                (ternaryLaw (growingD k)).map (castPoly (q := (growingLeveledParams k).q 1)))
              (fun _ => 0) κ) (W κ))
          (fun W κ => distinguishingGame
            (encodedEnsemble growingD (fun k => (growingLeveledParams k).q 1) (fun _ => 2)
              (fun k =>
                (ternaryLaw (growingD k)).map (castPoly (q := (growingLeveledParams k).q 1)))
              (fun k =>
                (ternaryLaw (growingD k)).map (castPoly (q := (growingLeveledParams k).q 1)))
              (fun _ => 1) κ) (W κ))
          WithinDistinguisherControl
          (fun κ prof => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof)) ∧
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop,
            2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof) < 1) := by
  have hdBin : ComputableInPolyTime growingD encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_growingD_unary
  have hqF : ComputableInPolyTime (fun κ => (growingLeveledParams κ).q 1) encUnary encNat := by
    have heq : (fun κ => (growingLeveledParams κ).q 1) = fun κ => 64 * (growingD κ) ^ 3 + 1 :=
      funext fun κ => by
        dsimp only [growingLeveledParams, growingQ]; simp only [one_ne_zero, ↓reduceIte]
    rw [heq]; polytime
  have hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly
      (q := (growingLeveledParams κ).q 1) (centerLiftPoly (0 : Negacyclic (ZMod 2) (growingD κ)))))
      encUnary (encList encNat) := by
    rw [show (fun κ => coeffResidues (castPoly (q := (growingLeveledParams κ).q 1)
        (centerLiftPoly (0 : Negacyclic (ZMod 2) (growingD κ))))) =
        fun κ => List.replicate (growingD κ) 0 from funext coeffResidues_growing_zero]
    exact ComputableInPolyTime.replicate computableInPolyTime_growingD_unary
      (ComputableInPolyTime.const 0)
  have hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly
      (q := (growingLeveledParams κ).q 1) (centerLiftPoly (1 : Negacyclic (ZMod 2) (growingD κ)))))
      encUnary (encList encNat) := by
    rw [show (fun κ => coeffResidues (castPoly (q := (growingLeveledParams κ).q 1)
        (centerLiftPoly (1 : Negacyclic (ZMod 2) (growingD κ))))) =
        fun κ => 1 :: List.replicate (growingD κ - 1) 0 from funext coeffResidues_growing_one]
    exact (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const 1).prod
        (ComputableInPolyTime.replicate
          (ComputableInPolyTime.unary_sub' computableInPolyTime_growingD_unary
            (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const 0)))
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hreg⟩ :=
    bgvRegime_lt_one_of_margins growingLeveledParams (fun _ => 0) (fun _ => 1)
      hqF (ComputableInPolyTime.const 2) hm₀ hm₁
  refine ⟨fun M => ⟨2 * M, by have h := lt_two_mul_growingD (2 * M); omega⟩,
    kGlue, sGlue, c, dGlue, hc, hd, fun {_} hlwe hpriv_lt =>
    hreg (N := fun _ => 2) (A := fun _ => 1) (B_e := fun _ => 1)
      (fun κ => ternaryLaw (growingD κ)) (fun κ => ternaryLaw (growingD κ))
      (fun κ _ hs => ternaryLaw_support_le (growingD κ) hs) growingRlkFn
      (fun κ _ _ _ => Negacyclic.ofCoeffs fun _ => (1 : ℤ))
      (fun κ _ _ => ⟨fun j _ r => by
          simp only [Ciphertext.phase, growingRlkFn]
          rw [castPoly_smul_nat]; simp only [Nat.cast_ofNat]; abel,
        fun _ _ _ _ => by dsimp only [growingLeveledParams, Negacyclic.ofCoeffs]; decide⟩)
      (fun _ => by decide) (fun κ idx => if idx.val = 0 then 1 else 0) (fun _ _ => 1)
      (p_coord := fun _ => 0) (B := fun κ => 2 * (growingD κ : ℝ) + 2)
      (fun _ => by dsimp only [growingLeveledParams]; decide)
      (fun κ => ternaryLaw_tail_zero (growingD κ)) (fun _ => by norm_num)
      growingLeveledParams_satisfiesChain
      (fun κ => by
        dsimp only [growingLeveledParams, growingQ]; simp only [↓reduceIte]; push_cast; linarith)
      (fun κ => by
        dsimp only [growingLeveledParams, growingQ]
        simp only [one_ne_zero, ↓reduceIte]
        exact Nat.coprime_two_left.mpr ⟨32 * (growingD κ) ^ 3, by ring⟩)
      hlwe hpriv_lt⟩

/-! ### Hoisted Reduction Overheads and Finite-Horizon Cutoff `ε` Witnesses -/

private theorem realGame_uniformError_eq_randomGame {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin 1 → Fin d → ZMod q))
    (D : _root_.Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) → (Fin 1 → Fin d → ZMod q) →
      ProbComp Bool) :
    ModuleLWE.realGame secretLaw (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q)) D =
      ModuleLWE.randomGame D := by
  rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
  refine congrArg (PMF.bind _) (funext fun A => ?_)
  have hinner (s : Fin 1 → Fin d → ZMod q) :
      ((PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q)).bind fun e =>
          ProbComp.eval (D A (ModuleLWE.sample A s e))) =
        (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q)).bind fun b => ProbComp.eval (D A b) := by
    conv_rhs =>
      rw [← PMF.uniformOfFintype_map_equiv (Equiv.addLeft (moduleSISMap A s)), PMF.bind_map]
    rfl
  simp only [hinner, PMF.bind_const]

open Classical in
/-- Unconditional positive and negative witness for hoisted reduction overheads in
`fixedMessageControlWithin_of_moduleLWE` at coprime `(d = 4, q = 1021, t = 2)`: one tuple
`(kGlue, sGlue, c, dGlue)` is extracted before choosing the secret law `secret`, target
`(κ₀, B)`, and finite-horizon state-cutoff `ε` (`S_cut := B.states + sGlue`, i.e., `< S₀` for
`S₀ := sGlue + B.states + 1`), yielding `< 1` concrete BGV security under uniform noise while
provably rejecting the same cutoff `ε` below the break bound on zero secret and zero noise. -/
example :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      (∀ (secret : (κ : ℕ) → PMF (Fin 1 → Fin 4 → ZMod 1021)) (κ₀ : ℕ) (B : ControlProfile),
        let S_cut := B.states + sGlue
        let S₀ := sGlue + B.states + 1
        let ε : ℕ → ControlProfile → ℝ≥0 := fun κ B' =>
          if κ = κ₀ ∧ B'.tapes ≤ B.tapes + kGlue ∧ B'.states ≤ S_cut ∧ B'.states < S₀ ∧
              ∀ m, B'.profile m ≤ prepareSteps c dGlue B.profile m then
            1 / 8
          else 1
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (encodedEnsemble (fun _ => 4) (fun _ => 1021) (fun _ => 2)
              (fun k => polyLaw (secret k))
              (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 0) κ) (W κ))
          (fun W κ => distinguishingGame
            (encodedEnsemble (fun _ => 4) (fun _ => 1021) (fun _ => 2)
              (fun k => polyLaw (secret k))
              (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 1) κ) (W κ))
          WithinDistinguisherControl
          (fun κ B₁ => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B₁)) ∧
        2 * ε κ₀ (prepareControlProfile kGlue sGlue c dGlue B) < 1) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ κ₀ : ℕ,
        let S_cut := B.states + sGlue
        let ε : ℕ → ControlProfile → ℝ≥0 := fun κ B' =>
          if κ = κ₀ ∧ B'.tapes ≤ B.tapes + kGlue ∧ B'.states ≤ S_cut ∧
              ∀ m, B'.profile m ≤ prepareSteps c dGlue B.profile m then
            1 / 8
          else 1
        ¬ Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 4)
            (fun _ => 1021)) κ =>
            ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) (fun _ => 4) (fun _ => 1021)) ε) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hred⟩ :=
    fixedMessageControlWithin_of_moduleLWE (fun _ => 4) (fun _ => 1021) (fun _ => 2)
      (fun _ => 0) (fun _ => 1) (ComputableInPolyTime.const 1021) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  obtain ⟨Bzs, hBzs, hnot⟩ := not_bgvControlWithin_zeroSecretError
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun secret κ₀ B => ?_, Bzs, hBzs, fun κ₀ hlwe => ?_⟩
  · intro S_cut S₀ ε
    have hlt : B.states + sGlue < S₀ := by omega
    refine ⟨hred secret (fun _ => PMF.uniformOfFintype _) (fun _ => by decide) fun κ B' D _ => ?_,
      ?_⟩
    · dsimp only
      rw [realGame_uniformError_eq_randomGame, Game.advantage_self]; exact zero_le
    · simp only [ε, S_cut, prepareControlProfile, le_rfl, hlt, true_and]; norm_num
  · refine hnot (fun _ => 4) (fun _ => 1021) (fun _ => 2) κ₀ (by decide) (by decide) (by decide)
      ?_ (hred (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => by decide) hlwe)
    simp only [prepareControlProfile, le_rfl, true_and]; norm_num

open Classical in
/-- Unconditional hoisted-overhead witnesses for `fixedMessageControlWithin_upTo_of_moduleLWE`
(varying `lweMaxLen` after fixing `(kGlue, sGlue, c, dGlue)`) and universal
`moduleLWEControlWithin_of_circularControlWithin` (fixing `(kGlue, sGlue, c, dGlue)` before
choosing ring parameters `(d, q, t, b, ℓ, k)` and state-cutoff `ε`). -/
example :
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (secret : (κ : ℕ) → PMF (Fin 1 → Fin 4 → ZMod 1021)) (lweMaxLen : ℕ → ℕ) (κ₀ : ℕ)
        (b : StageControlBudget),
        let S_cut := b.states + sGlue
        let ε : ℕ → StageControlBudget → ℝ≥0 := fun κ b' =>
          if κ = κ₀ ∧ b'.states ≤ S_cut then 1 / 8 else 1
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (encodedEnsemble (fun _ => 4) (fun _ => 1021) (fun _ => 2)
              (fun k => polyLaw (secret k))
              (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 0) κ) (W κ))
          (fun W κ => distinguishingGame
            (encodedEnsemble (fun _ => 4) (fun _ => 1021) (fun _ => 2)
              (fun k => polyLaw (secret k))
              (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 1) κ) (W κ))
          (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (lweMaxLen k)))
          (fun κ b₁ => 2 * ε κ (prepareControlBudget kGlue sGlue c dGlue lweMaxLen b₁ κ)) ∧
        2 * ε κ₀ (prepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ₀) < 1) ∧
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (κ₀ : ℕ) (B : ControlProfile),
        let S_cut := B.states + sGlue
        let ε : ℕ → ControlProfile → ℝ≥0 := fun κ B' =>
          if κ = κ₀ ∧ B'.states ≤ S_cut then 1 / 4 else 1
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (circularRealEnsemble d q t b ℓ (fun _ => 1) (fun _ => odd_one) secret error κ) (W κ))
          (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
          (fun W κ => distinguishingGame
            (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
          WithinDistinguisherControl
          (fun κ B₁ => ε κ (prepareControlProfile kGlue sGlue c dGlue B₁)) ∧
        ε κ₀ (prepareControlProfile kGlue sGlue c dGlue B) < 1) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hup⟩ :=
    fixedMessageControlWithin_upTo_of_moduleLWE (fun _ => 4) (fun _ => 1021) (fun _ => 2)
      (fun _ => 0) (fun _ => 1) (ComputableInPolyTime.const 1021) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hproj⟩ := moduleLWEControlWithin_of_circularControlWithin
  refine ⟨⟨k₁, s₁, c₁, d₁, hc₁, hd₁, fun secret lweMaxLen κ₀ b => ?_⟩,
    ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, fun d q t b ℓ _ secret error κ₀ B => ?_⟩⟩
  · intro S_cut ε
    refine ⟨hup secret (fun _ => PMF.uniformOfFintype _) (fun _ => by decide) lweMaxLen
      fun κ b' D _ => ?_, ?_⟩
    · dsimp only
      rw [realGame_uniformError_eq_randomGame, Game.advantage_self]; exact zero_le
    · simp only [ε, S_cut, prepareControlBudget, le_rfl, true_and]; norm_num
  · intro S_cut ε hcirc
    refine ⟨hproj d q t b ℓ (fun _ => 1) (fun _ => odd_one) secret error hcirc, ?_⟩
    simp only [ε, S_cut, prepareControlProfile, le_rfl, true_and]; norm_num

/-- Unconditional concrete finite-control breaks (non-coprime `t, q` under uniform secret and noise,
zero secret/noise with coprime `(t = 2, q = 3)`, and uniform-secret zero noise with coprime
`(t = 2, q = 3)`). -/
example :
    (¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => polyLaw (PMF.uniformOfFintype _))
        (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 1))
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => polyLaw (PMF.uniformOfFintype _))
        (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 0))) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
            (fun _ => polyLaw (PMF.uniformOfFintype _))
            (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 1) k) (W k))
          (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
            (fun _ => polyLaw (PMF.uniformOfFintype _))
            (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 0) k) (W k))
          WithinDistinguisherControl (fun _ _ => (4 : ℝ≥0)⁻¹)) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2))
              k =>
            ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) (D k))
          (fun D k => ModuleLWE.randomGame (D k))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2))
          (fun _ _ => (4 : ℝ≥0)⁻¹)) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 3) (fun _ => 2)
            (fun _ => polyLaw (PMF.pure 0)) (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
          (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 3) (fun _ => 2)
            (fun _ => polyLaw (PMF.pure 0)) (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
          WithinDistinguisherControl (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 3) (fun _ => 2)
            (fun _ => polyLaw (PMF.uniformOfFintype _))
            (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
          (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 3) (fun _ => 2)
            (fun _ => polyLaw (PMF.uniformOfFintype _))
            (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
          WithinDistinguisherControl (fun _ _ => (6 : ℝ≥0)⁻¹)) := by
  obtain ⟨Bnc, hBnc, hnc⟩ := not_bgvControlWithin_of_nonCoprime 2 (by decide)
  obtain ⟨Bm, hBm, hm⟩ := not_moduleLWEControlWithin_zeroSecretError
  obtain ⟨Bzs, hBzs, hzs⟩ := not_bgvControlWithin_zeroSecretError
  obtain ⟨Bzn, hBzn, hzn⟩ := not_bgvControlWithin_zeroNoise
  refine ⟨not_fixedMessage_of_nonCoprime 1 4 2 2
      (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    ⟨Bnc, hBnc, hnc (fun _ => 1) (fun _ => 4) (fun _ => 2)
      (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) 0
      (by decide) (by decide) (by decide) (by decide) (by norm_num)⟩,
    ⟨Bm, hBm, hm (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) 0
      (by decide) (by decide) (by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]; norm_num)⟩,
    ⟨Bzs, hBzs, hzs (fun _ => 1) (fun _ => 3) (fun _ => 2) 0 (by decide) (by decide) (by decide)
      (by norm_num)⟩,
    ⟨Bzn, hBzn, hzn (fun _ => 1) (fun _ => 3) (fun _ => 2)
      (fun _ => PMF.uniformOfFintype _) 0 (by decide) (by decide) (by decide) (by norm_num)⟩⟩

/-- Boundary sharpness witnesses: (1) `2 * (t / 2 + t * B_e) = q` decryption overflow at
`t = 3, q = 8, d = 1, B_e = 1, m = 2, e = -1`; (2) failure of `modSwitch 3 8 7` with all other
`modSwitch_correct` hypotheses satisfied (`Nat.Coprime 3 8`, `Nat.Coprime 3 7`, `B_s = 1`,
`B_v = 0`, `2 * (0 + (3/2) * (1 + 1 * 1)) = 6 < 7`) isolating `q' ≡ q [MOD t]`; (3) attainment of
`abs_negacyclicMul_le` at `d = 4, B₁ = 3, B₂ = 5`. -/
example (s a : Negacyclic (ZMod 8) 1) :
    let e : Negacyclic ℤ 1 := -1
    let m : Negacyclic (ZMod 3) 1 := 2
    let s_int : Negacyclic ℤ 1 := -1
    let a_sw : Negacyclic (ZMod 8) 1 := 4
    let m_sw : Negacyclic (ZMod 3) 1 := 0
    let ct_sw := encrypt 3 (castPoly (q := 8) s_int) a_sw 0 m_sw
    (Nat.Coprime 3 8 ∧ 2 * (3 / 2 + 3 * 1) = 8 ∧
        (∀ i : Fin 1, |e.coeffs i| ≤ 1) ∧
        2 * |(centerLiftPoly m + (3 : ℤ) • e).coeffs ⟨0, by decide⟩| = 8 ∧
        decrypt 3 s (encrypt 3 s a e m) ≠ m) ∧
      (Nat.Coprime 3 8 ∧ Nat.Coprime 3 7 ∧
        (∀ i : Fin 1, |s_int.coeffs i| ≤ 1) ∧
        (2 : ℝ) * (((7 : ℝ) / 8) * 0 + (3 / 2 : ℝ) * (1 + 1 * 1)) < 7 ∧
        ¬ (7 ≡ 8 [MOD 3]) ∧
        decrypt 3 (castPoly (q := 8) s_int) ct_sw = m_sw ∧
        decrypt 3 (castPoly (q := 7) s_int) (modSwitch 3 8 7 ct_sw) ≠ m_sw) ∧
      (|negacyclicMul (fun _ : Fin 4 => (3 : ℤ)) (fun _ : Fin 4 => (5 : ℤ)) ⟨3, by decide⟩| =
        60) := by
  refine ⟨⟨by decide, by decide, fun i => by fin_cases i; decide, by decide, fun hdec => ?_⟩,
      ⟨by decide, by decide, fun i => by fin_cases i; decide, by norm_num, by decide,
        by rw [decrypt_encrypt (B_e := 0)]; all_goals decide, fun h => ?_⟩,
      (negacyclicMul_attains_bound (by decide : 0 < 4) 3 5).2.2⟩
  · have hphase : (encrypt 3 s a (-1 : Negacyclic ℤ 1) (2 : Negacyclic (ZMod 3) 1)).phase s =
        castPoly (q := 8) (-4 : Negacyclic ℤ 1) := by
      rw [phase_encrypt]
      congr 1
      decide
    rw [decrypt, hphase] at hdec
    revert hdec
    decide
  · revert h
    decide

end CslibFrontierTests.Crypto.BGV
