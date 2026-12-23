/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Primitives.UHF.PairwiseUnpredictability
public import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Predicting the variable-length polynomial hash

In [BonehShoup2023], Exercise 7.29, the adversary queries the empty message. Its `Hxpoly`
digest is the key, so squaring it gives the digest of the singleton-zero message. The same
argument works over every finite field. Over prime fields, a single uniform binary-modulus
two-stage adversary computes the attack in polynomial time via binary multiplication and
remainder, refuting computational pairwise unpredictability for every prime-supported setup.

## Main definitions

* `Cslib.Crypto.UHF.encPredictionGuess`: framed message-digest prediction encoding.
* `Cslib.Crypto.UHF.encXpolyMessage`: framed list of binary-encoded canonical residues.
* `Cslib.Crypto.UHF.xpolyPrediction`: the finite-field prediction adversary.
* `Cslib.Crypto.UHF.xpolyPredictionUniform`: uniform binary-modulus adversary taking `p` in
  stage 1, saving `p`, and predicting `(t * t) % p` in stage 2.
* `Cslib.Crypto.UHF.xpolyPredictionExperiment`: Attack Game 7.5 over `ZMod p` for canonical
  natural-number residues.
* `Cslib.Crypto.UHF.xpolyPredictionGame`: setup-indexed prediction game over prime moduli drawn
  from a setup distribution.

## Main results

* `Cslib.Crypto.UHF.eval_predictionExperiment_xpolyHash`: the explicit adversary wins with
  probability one over any finite field.
* `Cslib.Crypto.UHF.isPPT_xpolyPredictionUniform`: the single uniform binary-modulus adversary is
  strict PPT across all binary moduli `p`.
* `Cslib.Crypto.UHF.eval_xpolyPredictionExperiment_xpolyPredictionUniform`: at every prime modulus
  `p` and length cap `1 ≤ ℓ`, `xpolyPredictionUniform` induces the same experiment distribution as
  `xpolyPrediction hℓ` over `ZMod p`.
* `Cslib.Crypto.UHF.not_indistinguishable_xpolyPredictionGame`: `Hxpoly` is not computationally
  pairwise unpredictable for any prime-supported setup with length caps `1 ≤ ℓ n`.
-/

public section

namespace Cslib.Crypto.UHF

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

variable {M Y : Type}

/-- Encode a prediction by framing its message followed by its digest. -/
enc_structure encPredictionGuess (encM : M ↪ List Bool)
    (encY : Y ↪ List Bool) : PredictionGuess M Y where
  message : encM,
  digest : encY

/-- A block list of canonical natural-number residues, encoded as a framed list of binary
naturals (`encNat`). -/
abbrev encXpolyMessage : List ℕ ↪ List Bool :=
  encList encNat

/-- Query the empty message and predict that the digest of `[0]` is the revealed digest squared. -/
@[expose] def xpolyPrediction {F : Type} [Field F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PredictionAdversary {m : List F // m.length ≤ ℓ} F Unit where
  choose _ := pure (⟨[], by simp⟩, ())
  guess _ t := pure ⟨⟨[0], hℓ⟩, t * t⟩

/-- **Exercise 7.29** ([BonehShoup2023], v0.6, printed p. 285).
When one-block messages are allowed, the adversary wins Attack Game 7.5 against `Hxpoly`
with probability one. The same program works over any finite field with a uniform key. -/
theorem eval_predictionExperiment_xpolyHash {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ProbComp.eval (predictionExperiment
      (fun k (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.val)
      (xpolyPrediction hℓ)) true = 1 := by
  have hne : (⟨[0], hℓ⟩ : {m : List F // m.length ≤ ℓ}) ≠ ⟨[], by simp⟩ := by
    simp
  simp [predictionExperiment, xpolyPrediction, xpolyHash, polyHash, hne, ENNReal.mul_inv_cancel]

/-- Uniform binary-modulus `Hxpoly` predictor taking the prime modulus `p` in binary as stage-1
setup input. Stage 1 queries the empty message `[]` and stores `p` in its saved state; stage 2
reads `p` and the canonical revealed digest `t`, predicting `[0]` with digest `(t * t) % p`. -/
@[expose] def xpolyPredictionUniform :
    TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) ℕ where
  choose p := pure ([], p)
  guess p t := pure ⟨[0], (t * t) % p⟩

/-- A single uniform strict PPT two-stage adversary realizes the `Hxpoly` prediction attack across
all binary moduli `p`. Stage 2 computes `(t * t) % p` in time polynomial in `n + log p + log t`
using binary multiplication and remainder. -/
theorem isPPT_xpolyPredictionUniform :
    TwoStage.IsPPT encNat encXpolyMessage encNat
      (encPredictionGuess encXpolyMessage encNat) encNat
      (fun _ => xpolyPredictionUniform) where
  choose := by realize_ppt [xpolyPredictionUniform]
  guess := by realize_ppt [xpolyPredictionUniform]

/-- Canonical prime-field prediction experiment (Attack Game 7.5 for `Hxpoly` over `ZMod p` with
length cap `ℓ`) for a setup-indexed adversary receiving the modulus `p` in binary and communicating
canonical natural-number residues in `[0, p)`. Returns `false` if `p` is not prime. -/
@[expose] noncomputable def xpolyPredictionExperiment (p ℓ : ℕ) {σ : Type}
    (A : TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) σ) : Experiment :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    do
      let k ← ProbComp.uniform (ZMod p)
      let (m, state) ← A.choose p
      let digest := (xpolyHash k (m.map (Nat.cast : ℕ → ZMod p))).val
      let guess ← A.guess state digest
      return decide (m.length ≤ ℓ ∧ (∀ a ∈ m, a < p) ∧
        guess.message.length ≤ ℓ ∧ (∀ a ∈ guess.message, a < p) ∧
        guess.message ≠ m ∧
        guess.digest = (xpolyHash k (guess.message.map (Nat.cast : ℕ → ZMod p))).val)
  else
    pure false

/-- At every prime modulus `p` and length cap `1 ≤ ℓ`, running `xpolyPredictionUniform` in the
canonical prime-field prediction experiment yields the same output distribution as
`predictionExperiment` on `xpolyPrediction hℓ` over `ZMod p`. -/
theorem eval_xpolyPredictionExperiment_xpolyPredictionUniform {p ℓ : ℕ} [Fact p.Prime]
    (hℓ : 1 ≤ ℓ) :
    ProbComp.eval (xpolyPredictionExperiment p ℓ xpolyPredictionUniform) =
      ProbComp.eval (predictionExperiment
        (fun k (m : {m : List (ZMod p) // m.length ≤ ℓ}) => xpolyHash k m.val)
        (xpolyPrediction hℓ)) := by
  have hp : p.Prime := Fact.out
  simp only [xpolyPredictionExperiment, hp, ↓reduceDIte, xpolyPredictionUniform,
    predictionExperiment, xpolyPrediction, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  congr 1
  funext k
  have hpos : 0 < p := hp.pos
  simp [hℓ, hpos, xpolyHash, polyHash, ZMod.val_mul]

/-- Setup-indexed prediction game for `Hxpoly` over prime moduli drawn from `setup n` with length
cap `ℓ n`, matching the public-setup pattern of `differenceGame`. -/
@[expose] noncomputable def xpolyPredictionGame (setup : ℕ → ProbComp ℕ) (ℓ : ℕ → ℕ)
    {σ : Type} (A : ℕ → TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) σ) (n : ℕ) : Game :=
  Game.withSetup (ProbComp.eval (setup n)) fun p => xpolyPredictionExperiment p (ℓ n) (A n)

/-- For any prime-supported setup `setup` and length caps `1 ≤ ℓ n`, `Hxpoly` is not
computationally pairwise unpredictable against uniform strict PPT two-stage adversaries: the
single uniform adversary `xpolyPredictionUniform` wins `xpolyPredictionGame setup ℓ` with
probability `1` at every security parameter `n`. -/
theorem not_indistinguishable_xpolyPredictionGame (setup : ℕ → ProbComp ℕ) (ℓ : ℕ → ℕ)
    (hsetup : ∀ n, ∀ p ∈ (ProbComp.eval (setup n)).support, p.Prime)
    (hℓ : ∀ n, 1 ≤ ℓ n) :
    ¬ Game.Indistinguishable
      (xpolyPredictionGame setup ℓ (σ := ℕ))
      (fun _ _ => PMF.pure false)
      (TwoStage.IsPPT encNat encXpolyMessage encNat
        (encPredictionGuess encXpolyMessage encNat) encNat) := by
  intro h
  have hnegl := h (fun _ => xpolyPredictionUniform) isPPT_xpolyPredictionUniform
  have hwin (n : ℕ) :
      xpolyPredictionGame setup ℓ (fun _ => xpolyPredictionUniform) n true = 1 := by
    simp only [xpolyPredictionGame, Game.withSetup, PMF.bind_apply]
    have hterm (p : ℕ) : ProbComp.eval (setup n) p *
        ProbComp.eval (xpolyPredictionExperiment p (ℓ n) xpolyPredictionUniform) true =
        ProbComp.eval (setup n) p := by
      by_cases hp : ProbComp.eval (setup n) p = 0
      · simp [hp]
      · have : Fact p.Prime := ⟨hsetup n p ((PMF.mem_support_iff _ _).mpr hp)⟩
        rw [eval_xpolyPredictionExperiment_xpolyPredictionUniform (hℓ n),
          eval_predictionExperiment_xpolyHash (hℓ n), mul_one]
    simp only [hterm, PMF.tsum_coe]
  exact not_negligible_const one_ne_zero (by simpa [Game.succProbability, hwin] using hnegl)

end Cslib.Crypto.UHF
