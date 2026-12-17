/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Reduction.Levin
import CslibFrontier.Computability.Interactive.StatementMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.Authenticated
import CslibFrontier.Crypto.Computational.LWE.Nonuniform
import CslibFrontier.Crypto.Computational.LWE.QuantumWord
import CslibFrontier.Crypto.Computational.OneWay
import CslibFrontier.Crypto.Computational.SchnorrProtocol
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational
import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Efficient
import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Sound
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Efficient
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Sigma/LWE/CCA nonvacuity and language-reduction tests
-/

set_option linter.privateModule false

/-!
## Σ-protocol, LWE, IND-CCA, one-way-permutation and next-bit definitions are not vacuous

Each definition below fails for an obviously insecure instance, so none of them holds for every
candidate.

* **Special soundness.** The protocol that accepts every conversation is not special sound for a
  relation with a statement that has no witness: two accepting conversations on that statement
  exist, and no extractor can return a witness for it.
* **Special honest-verifier zero knowledge.** The protocol whose commitment is the witness has no
  simulator for a statement with two witnesses: the simulator would have to reproduce both honest
  transcripts, which differ. It likewise fails `ComputationalSpecialHVZK` unconditionally for every
  typed simulator and every acceptance-error function `δ`, also in a family with an index, never
  drawn by `setup`, that has no witness: adversaries abstain there.
* **Decision LWE.** With no secret coordinates and zero noise, a real sample is the zero residue,
  while a uniform residue modulo `2` is zero half of the time. Testing whether the first bit is
  `false` has advantage `1 / 2`. The classical implication gives the same counterexample
  to strict-QPT word security with classical advice.
* **Symmetric IND-CCA.** No symmetric cipher without ciphertext expansion is `INDCCA`: the two
  encryption queries of `detCPAAdversary`, sent through the CCA oracle's encryption channel, have
  advantage `1` (`not_indcca_of_ciphertext_length_eq`). Sending the plaintext is such a cipher.
  The library has no symmetric CCA-implies-CPA lemma to derive this from
  `SymmetricCipher.not_indcpa_of_ciphertext_length_eq`.
* **One-way permutations.** Flipping every bit preserves lengths and is a bijection, but flipping
  again inverts it, so it is not a `OneWayPermutation`.
* **Next-bit unpredictability.** The one-bit generator that always outputs `false` is predicted
  with probability `1` by guessing `false`, so it is not `Generator.Unpredictable` at any error
  below `1 / 2`.
-/

namespace CslibFrontierTests.Crypto.SigmaLWECCANonvacuity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Special soundness -/

/-- The protocol with one-bit witnesses, statements, commitments and challenges that accepts every
conversation. -/
noncomputable def acceptAll : SigmaProtocol Bool Bool Unit Bool Unit where
  State := Unit
  commit _ _ := PMF.pure ((), ())
  respond _ _ _ _ := ()
  verify _ _ _ _ := true

/-- The statement `y` has a witness exactly when `y = true`. -/
def trueOnly (_ : Bool) (y : Bool) : Prop := y = true

/-- **Accepting every conversation is not special sound** for `trueOnly`: on the statement
`false`, which has no witness, the conversations with challenges `false` and `true` both
accept. -/
theorem not_specialSoundness_acceptAll (extract : Bool → Unit → Bool → Unit → Bool → Unit → Bool) :
    ¬ acceptAll.SpecialSoundness trueOnly extract := by
  intro h
  have := h false () false () true () Bool.false_ne_true rfl rfl
  exact Bool.false_ne_true this

/-- The accepting-everything protocol is still complete, so special soundness is what fails. -/
example : acceptAll.Complete trueOnly := fun _ _ _ _ _ _ => rfl

/-! ### Special honest-verifier zero knowledge -/

/-- The protocol whose commitment is the witness. -/
noncomputable def revealWitness : SigmaProtocol Bool Unit Bool Bool Unit where
  State := Unit
  commit x _ := PMF.pure (x, ())
  respond _ _ _ _ := ()
  verify _ _ _ _ := true

/-- **Revealing the witness is not special HVZK** for a statement with the two witnesses `false`
and `true`: a simulator at the challenge `false` would equal both honest transcripts, the point
masses at `(false, ())` and at `(true, ())`. -/
theorem not_specialHVZK_revealWitness (simulate : Unit → Bool → PMF (Bool × Unit)) :
    ¬ revealWitness.SpecialHVZK (fun _ _ => True) simulate := by
  intro h
  have h₀ := h.transcript_eq false () trivial false
  have h₁ := h.transcript_eq true () trivial false
  have heq : (PMF.pure (false, ()) : PMF (Bool × Unit)) = PMF.pure (true, ()) := by
    simpa [SigmaProtocol.transcript, revealWitness, PMF.pure_map] using h₀.symm.trans h₁
  have := congrArg (fun μ : PMF (Bool × Unit) => μ (false, ())) heq
  simp [PMF.pure_apply] at this

/-- The witness-revealing protocol is complete, so zero knowledge is what fails. -/
example : revealWitness.Complete (fun _ _ => True) := fun _ _ _ _ _ _ => rfl

/-- The witness types of `revealWitnessFamily`: `Bool` at the index `false`, and no witness at the
index `true`. -/
abbrev RevealedWitness : Bool → Type
  | false => Bool
  | true => Empty

/-- The protocol `revealWitness` at the index `false`, in a family that also has an index without
witnesses. -/
noncomputable def revealWitnessFamily :
    (i : Bool) → SigmaProtocol (RevealedWitness i) Unit Bool Bool Unit
  | false => revealWitness
  | true =>
    { State := Unit
      commit := fun x _ => x.elim
      respond := fun _ _ _ _ => ()
      verify := fun _ _ _ _ => true }

/-- The witness encodings of `revealWitnessFamily`. -/
def encRevealedWitness : (i : Bool) → RevealedWitness i ↪ List Bool
  | false => encBool
  | true => Function.Embedding.ofIsEmpty

/-- Word encodings for `revealWitnessFamily`. -/
def revealWitnessEncoding :
    SigmaProtocol.Encoding Bool (fun _ => Unit) (fun _ => Bool) (fun _ => Bool)
      (fun _ => Unit) where
  index := encBool
  statement _ := encUnit
  commitment _ := encBool
  challenge _ := encBool
  response _ := encUnit

/-- The choice of `chooseWitness`: the pair `(b, ())` at the index `false`, and abstention at the
index `true`, which has no witness. -/
def witnessChoice (b : Bool) : (i : Bool) → Option (RevealedWitness i × Unit)
  | false => some (b, ())
  | true => none

/-- Attack Game 20.4 adversary that submits `witnessChoice b` and echoes the commitment bit. -/
def chooseWitness (b : Bool) :
    SigmaProtocol.CHVZKAdversary Bool RevealedWitness (fun _ => Unit)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Unit) Unit :=
  fun _ i =>
    { choose := fun _ => pure (witnessChoice b i, ())
      guess := fun _ conv => pure conv.1 }

theorem isPPT_chooseWitness (b : Bool) :
    SigmaProtocol.CHVZKAdversary.IsPPT revealWitnessEncoding encRevealedWitness encUnit
      (chooseWitness b) where
  choose := by
    have hchoice : ComputableInPolyTime
        (fun p : ℕ × Bool => (if p.2 then none else some (encBool b, encUnit ()), ()))
        (encProd encUnary encBool)
        (encProd (encSilentOption (encProd encBits encBits)) encUnit) := by fun_prop
    refine hchoice.isPPTOn.congr fun ⟨_, i⟩ => congrArg ProbComp.eval ?_
    cases i <;>
      simp [chooseWitness, witnessChoice, revealWitnessEncoding, encRevealedWitness]
  guess := by
    have hg : ComputableInPolyTime
        (fun g : SigmaProtocol.CHVZKGuessInput Bool (fun _ => Bool) (fun _ => Bool)
          (fun _ => Unit) Unit => g)
        (SigmaProtocol.encCHVZKGuessInput revealWitnessEncoding encUnit)
        (SigmaProtocol.encCHVZKGuessInput revealWitnessEncoding encUnit) :=
      ComputableInPolyTime.id'
    have ht := SigmaProtocol.encCHVZKGuessInput_commitment_polyTime revealWitnessEncoding encUnit hg
    have htrue : ComputableInPolyTime (fun w : List Bool => w == [true]) encBits encBool := by
      fun_prop
    refine (htrue.comp ht).isPPTOn.congr fun g => congrArg ProbComp.eval ?_
    rcases g with ⟨_, _, _, false | true, _, _⟩ <;> rfl

/-- **Revealing the witness fails `ComputationalSpecialHVZK` unconditionally** for every typed
simulator `sim` and every acceptance-error function `δ` (without using `accepts`): the uniform
strict PPT adversaries `chooseWitness true` and `chooseWitness false` yield `PMF.pure true` and
`PMF.pure false` in `chvzkRealGame` while inducing the exact same `chvzkSimGame`. The family has an
index without witnesses, `true`, which `setup` never draws. An adversary that had to choose a pair
at every index would not exist, and the definition would hold vacuously. -/
theorem not_computationalSpecialHVZK_revealWitness
    (sim : SigmaProtocol.Simulator Bool (fun _ => Unit) (fun _ => Bool) (fun _ => Bool)
      (fun _ => Unit))
    (δ : Bool → ℝ≥0∞) :
    ¬ SigmaProtocol.ComputationalSpecialHVZK revealWitnessFamily (fun _ _ _ => True)
      revealWitnessEncoding encRevealedWitness (fun _ => PMF.pure false) sim δ := by
  intro h
  have hreal (b : Bool) (n : ℕ) :
      SigmaProtocol.chvzkRealGame revealWitnessFamily (fun _ _ _ => True)
        (fun _ => PMF.pure false) (chooseWitness b) n = PMF.pure b := by
    simp [SigmaProtocol.chvzkRealGame, SigmaProtocol.chvzkExperiment, SigmaProtocol.conversation,
      revealWitnessFamily, revealWitness, chooseWitness, witnessChoice]
  have hsim (n : ℕ) :
      SigmaProtocol.chvzkSimGame (fun _ _ _ => True) (fun _ => PMF.pure false) sim
        (chooseWitness false) n =
      SigmaProtocol.chvzkSimGame (fun _ _ _ => True) (fun _ => PMF.pure false) sim
        (chooseWitness true) n := by
    simp [SigmaProtocol.chvzkSimGame, SigmaProtocol.chvzkExperiment, chooseWitness,
      witnessChoice]
  have hneg := (h.indistinguishable encUnit (chooseWitness true) (isPPT_chooseWitness true)).add
    (h.indistinguishable encUnit (chooseWitness false) (isPPT_chooseWitness false))
  have hone (n : ℕ) : (1 : ℝ≥0) ≤
      Game.advantage
        (SigmaProtocol.chvzkRealGame revealWitnessFamily (fun _ _ _ => True)
          (fun _ => PMF.pure false) (chooseWitness true) n)
        (SigmaProtocol.chvzkSimGame (fun _ _ _ => True) (fun _ => PMF.pure false) sim
          (chooseWitness true) n) +
      Game.advantage
        (SigmaProtocol.chvzkRealGame revealWitnessFamily (fun _ _ _ => True)
          (fun _ => PMF.pure false) (chooseWitness false) n)
        (SigmaProtocol.chvzkSimGame (fun _ _ _ => True) (fun _ => PMF.pure false) sim
          (chooseWitness false) n) := by
    have htri := Game.advantage_triangle (PMF.pure true)
      (SigmaProtocol.chvzkSimGame (fun _ _ _ => True) (fun _ => PMF.pure false) sim
        (chooseWitness true) n)
      (PMF.pure false)
    have hpure : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
      simp [Game.succProbability]
    rw [hpure] at htri
    rw [hreal true n, hreal false n, hsim n,
      Game.advantage_comm (PMF.pure false)]
    exact htri
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

/-! ### Decision LWE -/

/-- Zero noise for one-bit residues. -/
noncomputable def zeroNoise : (security : ℕ) → PMF (ZMod (2 ^ (fun _ : ℕ => 1) security)) :=
  fun _ => PMF.pure 0

/-- Accept exactly when the first bit is `false`. -/
def firstBitFalse : Distinguisher := fun _ word => pure (!(word.headD true))

theorem firstBitFalse_ppt : IsPPT encBool firstBitFalse := by
  unfold firstBitFalse
  ppt

/-- With no secret coordinates and zero noise, every real sample is the word of the zero
residue. -/
theorem eq_of_mem_support_realEnsemble {security : ℕ} {word : List Bool}
    (h : word ∈ (LWE.realEnsemble (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise
      security).support) : word = [false] := by
  obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp only [LWE.publicMatrixLaw, zeroNoise, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hA
  obtain ⟨t, -, B, -, e, he, rfl⟩ := hA
  have he0 : e 0 = 0 := by
    exact (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_pi_iff _ _).mp he 0)
  simp [Matrix.toBinary_eq, LWE.publicMatrix, Matrix.mulVec, dotProduct, he0]

/-- The real experiment accepts with probability `1`. -/
theorem distinguishingGame_realEnsemble (security : ℕ) :
    distinguishingGame (LWE.realEnsemble (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise
      security) (firstBitFalse security) = PMF.pure true := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
  trans (LWE.realEnsemble (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise security).bind
    fun _ => PMF.pure true
  · refine PMF.bind_congr_on_support _ _ _ fun word hword => ?_
    rw [eq_of_mem_support_realEnsemble hword]
    simp [firstBitFalse]
  · exact PMF.bind_const _ _

/-- The uniform experiment accepts with probability `1 / 2`. -/
theorem distinguishingGame_uniformEnsemble_apply (security : ℕ) :
    distinguishingGame (LWE.uniformEnsemble (fun _ => 0) (fun _ => 1) (fun _ => 1) security)
      (firstBitFalse security) true = 2⁻¹ := by
  simp only [distinguishingGame_eq_bind, LWE.uniformEnsemble, firstBitFalse, PMF.monad_bind_eq_bind,
    PMF.bind_map, Function.comp_def, ProbComp.eval_pure, PMF.bind_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [← Finset.mul_sum]
  have hcard : Fintype.card (Matrix (Fin 1) (Fin (0 + 1)) (ZMod (2 ^ 1))) = 2 := by
    decide
  have hfilter : (Finset.univ.filter fun A : Matrix (Fin 1) (Fin (0 + 1)) (ZMod (2 ^ 1)) =>
      (Matrix.toBinary A).head?.getD true = false).card = 1 := by
    decide
  beta_reduce
  simp only [hcard]
  norm_num
  rw [hfilter]
  simp

/-- **Decision LWE fails without secret coordinates and noise**: testing the first bit has
advantage `1 / 2`. -/
theorem not_decisionLWE_zeroNoise :
    ¬ DecisionLWE (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise := by
  intro h
  have hneg := h.encoded firstBitFalse firstBitFalse_ppt
  have hadv (security : ℕ) : Game.advantage
      (distinguishingGame (LWE.realEnsemble (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise
        security) (firstBitFalse security))
      (distinguishingGame (LWE.uniformEnsemble (fun _ => 0) (fun _ => 1) (fun _ => 1) security)
        (firstBitFalse security)) = 2⁻¹ := by
    rw [Game.advantage, distinguishingGame_realEnsemble, Game.succProbability,
      Game.succProbability, distinguishingGame_uniformEnsemble_apply]
    rw [PMF.pure_apply_self, ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num
  have hc : Negligible (fun _ : ℕ => (2⁻¹ : ℝ≥0)) := hneg.congr hadv
  exact not_negligible_const (by norm_num) hc

/-- **Nonuniform decision LWE fails without secret coordinates and noise**, since it implies
`DecisionLWE` (`not_decisionLWE_zeroNoise`). -/
theorem not_nonuniformDecisionLWE_zeroNoise :
    ¬ NonuniformDecisionLWE (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise := fun h =>
  not_decisionLWE_zeroNoise h.toDecisionLWE

/-- The same zero-noise instance fails against strict-QPT tests with classical advice. -/
theorem not_nonuniformQPTDecisionLWE_zeroNoise :
    ¬ NonuniformQPTDecisionLWE (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroNoise :=
  fun h => not_decisionLWE_zeroNoise h.toDecisionLWE

/-! ### Symmetric IND-CCA -/

namespace SymmetricCipher

open Cslib.Crypto.SymmetricCipher

/-- The two-query attack of `detCPAAdversary` through the encryption channel of the CCA oracle:
encrypt the pair `(0ⁿ, 1ⁿ)`, then `(0ⁿ, 0ⁿ)`, and report whether the answers agree. -/
def detCCAAdversary : CCAAdversary :=
  fun n _ => do
    let m0 := List.replicate n false
    let m1 := List.replicate n true
    let c₁ ← List.take n <$> ProbOracleComp.query (false, encProd encBits encBits (m0, m1))
    let c₂ ← List.take n <$> ProbOracleComp.query (false, encProd encBits encBits (m0, m0))
    return (c₁ == c₂)

theorem isOraclePPT_detCCAAdversary : IsOraclePPT encBool detCCAAdversary := by
  have hq1 : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encProd encBits encBits (List.replicate p.1 false, List.replicate p.1 true))
      (encProd encUnary encBits) encBits := by
    polytime
  have hlim1 : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits) encUnary := by
    fun_prop
  have hq2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        encProd encBits encBits (List.replicate p.1.1 false, List.replicate p.1.1 false))
      (encProd (encProd encUnary encBits) encBits) encBits := by
    polytime
  have hlim2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    fun_prop
  have hout : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.2 == p.2)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool := by
    polytime
  unfold detCCAAdversary
  exact ((IsOraclePPTOn.query_take false hq1 hlim1).bind_with
    ((IsOraclePPTOn.query_take false hq2 hlim2).bind_with
      hout.isOraclePPTOn)).isOraclePPT

/-- In Experiment `false`, both queries encrypt `0ⁿ`; without ciphertext expansion the answers
agree, so the adversary outputs `true`. -/
theorem eval_ccaGame_detCCAAdversary_false (E : SymmetricCipher) (n : ℕ)
    (hctLen : E.CiphertextLength n n) :
    ProbComp.eval (E.ccaGame detCCAAdversary false n) = PMF.pure true := by
  simp only [ccaGame, detCCAAdversary, OracleComp.interpret_bind, OracleComp.interpret_map,
    OracleComp.interpret_pure, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  trans (ProbComp.eval (E.keyGen n)).bind (fun _ => PMF.pure true)
  · refine PMF.bind_congr_on_support _ _ _ fun ke hke => ?_
    unfold ccaOracle
    dsimp only [StateT.run]
    simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_replicate,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    trans (ProbComp.eval (E.encrypt n ke (List.replicate n false))).bind (fun _ => PMF.pure true)
    · refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
      trans (ProbComp.eval (E.encrypt n ke (List.replicate n false))).bind (fun _ => PMF.pure true)
      · refine PMF.bind_congr_on_support _ _ _ fun c₂ hc₂ => ?_
        have heq : c₁ = c₂ :=
          E.encrypt_eq_of_ciphertext_length_eq hke (hctLen ke hke) (List.length_replicate) hc₁ hc₂
        simp [heq]
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

/-- In Experiment `true` with `n ≥ 1`, the queries encrypt `1ⁿ` and then `0ⁿ`; by correctness the
answers differ, so the adversary outputs `false`. -/
theorem eval_ccaGame_detCCAAdversary_true (E : SymmetricCipher) {n : ℕ} (hn : 1 ≤ n)
    (hctLen : E.CiphertextLength n n) :
    ProbComp.eval (E.ccaGame detCCAAdversary true n) = PMF.pure false := by
  simp only [ccaGame, detCCAAdversary, OracleComp.interpret_bind, OracleComp.interpret_map,
    OracleComp.interpret_pure, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  have hneMsg : List.replicate n true ≠ List.replicate n false := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : n ≠ 0)
    simp
  trans (ProbComp.eval (E.keyGen n)).bind (fun _ => PMF.pure false)
  · refine PMF.bind_congr_on_support _ _ _ fun ke hke => ?_
    unfold ccaOracle
    dsimp only [StateT.run]
    simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_replicate,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    trans (ProbComp.eval (E.encrypt n ke (List.replicate n true))).bind (fun _ => PMF.pure false)
    · refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
      have hc₁Len : c₁.length = n :=
        hctLen ke hke (List.replicate n true) (List.length_replicate) c₁ hc₁
      trans (ProbComp.eval (E.encrypt n ke (List.replicate n false))).bind (fun _ => PMF.pure false)
      · refine PMF.bind_congr_on_support _ _ _ fun c₂ hc₂ => ?_
        have hc₂Len : c₂.length = n :=
          hctLen ke hke (List.replicate n false) (List.length_replicate) c₂ hc₂
        have hne : c₁ ≠ c₂ := by
          intro hEq
          have hdec1 := E.decrypt_encrypt n ke hke (List.replicate n true)
            (List.length_replicate) c₁ hc₁
          have hdec2 := E.decrypt_encrypt n ke hke (List.replicate n false)
            (List.length_replicate) c₂ hc₂
          rw [hEq, hdec2] at hdec1
          exact hneMsg (Option.some.inj hdec1).symm
        rw [List.take_of_length_le hc₁Len.le, List.take_of_length_le hc₂Len.le]
        simp [beq_eq_false_iff_ne.mpr hne]
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

/-- **No zero-expansion symmetric cipher is CCA-secure**: the two-query attack through the
encryption channel has advantage `1` at every positive parameter. This is the CCA counterpart of
`SymmetricCipher.not_indcpa_of_ciphertext_length_eq`. -/
theorem not_indcca_of_ciphertext_length_eq (E : SymmetricCipher)
    (hctLen : ∀ n, E.CiphertextLength n n) :
    ¬ E.INDCCA := by
  intro hcca
  have hneg := hcca detCCAAdversary isOraclePPT_detCCAAdversary
  have hcomp : Negligible (fun n =>
      Game.advantage (ProbComp.eval (E.ccaGame detCCAAdversary false (n + 1)))
        (ProbComp.eval (E.ccaGame detCCAAdversary true (n + 1)))) :=
    hneg.shift 1
  have hcongr : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := hcomp.congr fun n => by
    rw [eval_ccaGame_detCCAAdversary_false E (n + 1) (hctLen (n + 1)),
      eval_ccaGame_detCCAAdversary_true E (by lia) (hctLen (n + 1)), Game.advantage]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero hcongr

/-- The cipher that sends the plaintext as its ciphertext. -/
noncomputable def echoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

/-- **Sending the plaintext is not IND-CCA.** -/
theorem not_indcca_echoCipher : ¬ echoCipher.INDCCA := by
  refine not_indcca_of_ciphertext_length_eq echoCipher fun n _ _ msg hmsg c hc => ?_
  change c ∈ (ProbComp.eval (pure msg)).support at hc
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  exact hmsg

end SymmetricCipher

/-! ### One-way permutations -/

/-- Flipping every bit is a length-preserving bijection. -/
theorem flip_length_eq (word : List Bool) : (word.map not).length = word.length :=
  List.length_map _

theorem flip_bijective : Function.Bijective (List.map not) :=
  Function.Involutive.bijective fun word => by simp [Function.comp_def]

/-- **Flipping every bit is not a one-way permutation**: it has the two structural properties,
and flipping again inverts it. -/
theorem not_oneWayPermutation_flip : ¬ OneWayPermutation (List.map not) := fun h =>
  not_oneWay_of_inverse _ (fun _ y => y.map not) (by ppt) (fun x => by simp) h.oneWay

/-! ### Next-bit unpredictability -/

/-- The one-bit generator that always outputs `false`. -/
def constFalse : PRG.Generator Unit (Fin 1 → Bool) := ⟨fun _ _ => false⟩

/-- Guessing `false` predicts the bit of `constFalse` with probability `1`. -/
theorem predictionExperiment_constFalse :
    constFalse.predictionExperiment 0 (fun _ => PMF.pure false) = PMF.pure true := by
  simp [PRG.Generator.predictionExperiment_eq_bind, PRG.Generator.outputDist, constFalse,
    PMF.monad_bind_eq_bind, PMF.pure_map, Function.comp_def, PMF.bind_const]

/-- **A constant generator is not next-bit unpredictable** at any error below `1 / 2`. -/
theorem not_unpredictable_constFalse {δ : ℝ≥0} (hδ : δ < 1 / 2) :
    ¬ constFalse.Unpredictable (fun _ _ => True) δ := by
  intro h
  have hle := h 0 (fun _ => PMF.pure false) trivial
  rw [PRG.Generator.predictionAdvantage, predictionExperiment_constFalse, PMF.pure_apply_self,
    ENNReal.toReal_one] at hle
  have : (1 / 2 : ℝ) ≤ δ := by norm_num at hle ⊢; linarith [hle]
  have hδ' : (δ : ℝ) < 1 / 2 := by exact_mod_cast hδ
  linarith

end CslibFrontierTests.Crypto.SigmaLWECCANonvacuity

/-!
## Tests for language reductions and derived Sigma protocols

Exercises `StatementMap`, `LanguageReduction`, `LanguageReduction.Sound`, and
`LanguageReduction.Efficient`:

* **A.** Encrypted-bit Sigma protocol ([BonehShoup2023], Example 20.3, p. 826) via OR-proof of
  Chaum–Pedersen protocols and `SigmaProtocol.comap`.
* **B.** Necessity probes for conditions (i), (ii), and the explicit witness map back in
  `SpecialSoundness.mapWitness`.
* **B′.** Straight-line knowledge-soundness transfer (`Verifier.KnowledgeSound.comap`).
* **C.** Efficient simulator and extractor transfers on Schnorr's protocol over `u₀ + u₁`.
* **D.** Encoded `LevinReduction` yields a `LanguageReduction`.
-/

section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Interactive Turing.MultiTapeTM
open scoped ENNReal

/-! ### A. Client: encrypted bits ([BonehShoup2023], Example 20.3), additive notation -/

section EncryptedBit

section Relation

variable (q : ℕ) {G : Type} [AddCommGroup G] [Module (ZMod q) G] (g : G)

/-- `(u, v, w)` is a Diffie–Hellman triple with exponent `β`. -/
def dhRel : ZMod q → G × G × G → Prop := fun β (u, v, w) => β • g = v ∧ β • u = w

/-- `(v, e)` encrypts the bit `b` under the key `u` with randomness `β`: `v = β • g` and
`e = β • u + b • g`. The witness `Sum.inl β` is `b = 0`, and `Sum.inr β` is `b = 1`. -/
def bitRel : ZMod q ⊕ ZMod q → G × G × G → Prop
  | .inl β, (u, v, e) => β • g = v ∧ β • u = e
  | .inr β, (u, v, e) => β • g = v ∧ β • u + g = e

/-- The statement map of Example 20.3: `(u, v, e) ↦ ((u, v, e), (u, v, e - g))`. -/
def bitStmt : G × G × G → (G × G × G) × (G × G × G) := fun (u, v, e) => ((u, v, e), (u, v, e - g))

theorem bitRel_iff (x : ZMod q ⊕ ZMod q) (y : G × G × G) :
    orRelation (dhRel q g) (dhRel q g) x (bitStmt g y) ↔ bitRel q g x y := by
  obtain ⟨u, v, e⟩ := y
  cases x <;> simp [orRelation, dhRel, bitRel, bitStmt, eq_sub_iff_add_eq]

/-- Example 20.3 is a language reduction to the OR of two Diffie–Hellman relations, with the
identity as witness map and as witness map back. No hypothesis on `g`. -/
theorem languageReduction_bit :
    LanguageReduction (bitRel q g) (orRelation (dhRel q g) (dhRel q g)) (fun x _ => x)
      (bitStmt g) :=
  .of_witnessMap (fun x y h => (bitRel_iff q g x y).mpr h) (fun x' _ => x')
    fun x' y h => (bitRel_iff q g x' y).mp h

end Relation

variable (q : ℕ) [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
  (g : G)

/-- The Chaum–Pedersen simulator used on both sides. -/
noncomputable abbrev cpSimulate : G × G × G → ZMod q → PMF ((G × G) × ZMod q) :=
  linearSimulate (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
    (LinearMap.toSpanSingleton (ZMod q) G s.1)) Prod.snd (Function.Embedding.refl _)

/-- The protocol of Example 20.3 and Figure 20.1: the OR-proof of two Chaum–Pedersen protocols on
`((u, v, e), (u, v, e - g))`. -/
noncomputable def encryptedBit :
    SigmaProtocol (ZMod q ⊕ ZMod q) (G × G × G) ((G × G) × (G × G)) (ZMod q)
      (ZMod q × ZMod q × ZMod q) :=
  (orProof (chaumPedersen (Function.Embedding.refl _) g)
    (chaumPedersen (Function.Embedding.refl _) g)
    (cpSimulate q g) (cpSimulate q g)).comap (fun x _ => x) (bitStmt g)

theorem encryptedBit_complete : (encryptedBit q g).Complete (bitRel q g) :=
  (languageReduction_bit q g).complete
    (orProof_complete chaumPedersen_complete chaumPedersen_complete chaumPedersen_specialHVZK
      chaumPedersen_specialHVZK)

theorem encryptedBit_specialHVZK :
    (encryptedBit q g).SpecialHVZK (bitRel q g)
      fun y => orSimulate (cpSimulate q g) (cpSimulate q g) (bitStmt g y) :=
  (languageReduction_bit q g).specialHVZK
    (orProof_specialHVZK chaumPedersen_specialHVZK chaumPedersen_specialHVZK)

variable [Fact q.Prime]

/-- Soundness with error `1 / q`, for the language "`(v, e)` encrypts a bit under `u`". -/
theorem encryptedBit_sound :
    (encryptedBit q g).toInteractiveVerifier.Sound World.plain
      (language (Function.swap (bitRel q g))) Set.univ (1 / (Fintype.card (ZMod q) : ℝ≥0∞)) :=
  (languageReduction_bit q g).sound
    (orProofWith_specialSoundness chaumPedersen_specialSoundness chaumPedersen_specialSoundness)

/-- Here a witness can be mapped back (by the identity), so the protocol is special sound for the
relation itself. -/
theorem encryptedBit_specialSoundness :
    (encryptedBit q g).SpecialSoundness (bitRel q g) fun y t c z c' z' =>
      orExtract (linearExtract (Function.Embedding.refl _))
        (linearExtract (Function.Embedding.refl _)) (bitStmt g y) t c z c' z' :=
  ((orProofWith_specialSoundness chaumPedersen_specialSoundness
    chaumPedersen_specialSoundness).comap (fun x _ => x) (bitStmt g)).mapWitness (fun x' _ => x')
      fun x' y h => (bitRel_iff q g x' y).mp h

end EncryptedBit

/-! ### B. Probes: each condition is needed -/

section Probes

/-- A protocol that sends its witness as commitment and as response; the verifier accepts when
both equal the statement. It is complete and special HVZK for the relation `x = y`. -/
noncomputable def revealProtocol : SigmaProtocol Bool Bool Bool Unit Bool where
  State := Unit
  commit x _ := PMF.pure (x, ())
  respond x _ _ _ := x
  verify y t _ z := t == y && z == y

theorem revealProtocol_transcript (x y : Bool) (c : Unit) :
    revealProtocol.transcript x y c = PMF.pure (x, x) := by
  simp [transcript, revealProtocol, PMF.pure_map]

theorem revealProtocol_complete : revealProtocol.Complete fun x y => x = y := by
  intro x y hxy c tz htz
  rw [revealProtocol_transcript, PMF.mem_support_pure_iff] at htz
  subst htz hxy
  simp [Accepts, revealProtocol]

theorem revealProtocol_specialHVZK :
    revealProtocol.SpecialHVZK (fun x y => x = y) fun y _ => PMF.pure (y, y) where
  accepts y c tz htz := by
    rw [PMF.mem_support_pure_iff] at htz
    subst htz
    simp [Accepts, revealProtocol]
  transcript_eq x y hxy c := by rw [revealProtocol_transcript, hxy]

/-- Condition (i) fails: the statement map sends `()` to `true`, the witness map is the identity,
and every Boolean is declared a witness of `()`, although `false` is no witness of `true`.
Condition (ii) holds. The derived protocol is not complete. -/
example :
    ¬ (revealProtocol.comap (fun x (_ : Unit) => x) fun _ => true).Complete fun _ _ => True := by
  intro h
  have := h false () trivial () (false, false) (by
    rw [comap_transcript, revealProtocol_transcript, PMF.mem_support_pure_iff])
  simp [Accepts, comap, revealProtocol] at this

/-- In the same case no simulator is special HVZK: honest transcripts depend on the witness. -/
example (simulate : Unit → Unit → PMF (Bool × Bool)) :
    ¬ (revealProtocol.comap (fun x (_ : Unit) => x) fun _ => true).SpecialHVZK
      (fun _ _ => True) simulate := by
  intro h
  have h0 := h.transcript_eq false () trivial ()
  have h1 := h.transcript_eq true () trivial ()
  rw [comap_transcript, revealProtocol_transcript] at h0 h1
  have := h0.symm.trans h1
  have hmem :
      ((false, false) : Bool × Bool) ∈ (PMF.pure (true, true) : PMF (Bool × Bool)).support :=
    this ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
  simp at hmem

/-- A protocol whose verifier accepts exactly the statement `true`, with two challenges. It is
special sound for the relation "the statement is `true`", for every extractor. -/
noncomputable def constProtocol (X : Type) : SigmaProtocol X Bool Unit Bool Unit where
  State := Unit
  commit _ _ := PMF.pure ((), ())
  respond _ _ _ _ := ()
  verify y _ _ _ := y

theorem constProtocol_specialSoundness (X : Type) (extract : Bool → Unit → Bool → Unit → Bool →
    Unit → X) :
    (constProtocol X).SpecialSoundness (fun _ y => y = true) extract :=
  fun _ _ _ _ _ _ _ hz _ => hz

/-- Condition (ii) fails: `()` has no witness and is sent to the true statement `true`.
Condition (i) holds. The derived verifier is not sound with any error below `1`: the honest prover
of the derived protocol is accepted with probability `1` on the false statement. -/
example {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ ((constProtocol Unit).comap (fun x (_ : Unit) => x)
        fun _ => true).toInteractiveVerifier.Sound World.plain
      (language (Function.swap fun (_ : Unit) (_ : Unit) => False)) Set.univ ε := by
  intro h
  let P := (constProtocol Unit).comap (fun x (_ : Unit) => x) fun _ : Unit => true
  have hcommit : P.CommitRealizedBy fun _ _ => pure ((), ()) := fun x y => by
    simp [P, comap, constProtocol]
  have hrun := P.eval_toInteractiveReduction_run hcommit () ()
  have hb := h () (by rintro ⟨w, hw⟩; exact hw) _
    ((P.toInteractiveReduction fun _ _ => pure ((), ())).prover () ())
  change (World.plain.eval ((P.toInteractiveReduction fun _ _ => pure ((), ())).run () ())
    ).toOuterMeasure _ ≤ ε at hb
  rw [hrun, PMF.toOuterMeasure_map_apply] at hb
  have hle : (1 : ℝ≥0∞) ≤ ε := by
    refine le_trans (le_of_eq ?_) hb
    symm
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro x _
    simp [P, comap, constProtocol]
  exact absurd hle (not_le.mpr hε)

/-- Conditions (i) and (ii) hold and still the extractor of the original protocol, run on the
mapped statement, is not an extractor for `R`: a witness of `g y` need not be a witness of `y`.
Composing `(h.comap f g).mapWitness k hk` with a map back repairs this (here the constant
`true`). -/
example :
    LanguageReduction (fun x y : Bool => y = true ∧ x = true) (fun (_ : Bool) y => y = true)
      (fun x _ => x) id ∧
    (constProtocol Bool).SpecialSoundness (fun _ y => y = true) (fun _ _ _ _ _ _ => false) ∧
    ¬ ((constProtocol Bool).comap (fun x (_ : Bool) => x) id).SpecialSoundness
      (fun x y => y = true ∧ x = true) (fun _ _ _ _ _ _ => false) ∧
    ((constProtocol Bool).comap (fun x (_ : Bool) => x) id).SpecialSoundness
      (fun x y => y = true ∧ x = true) (fun _ _ _ _ _ _ => true) := by
  refine ⟨⟨fun _ _ h => h.1, fun y ⟨_, hy⟩ => ⟨true, hy, rfl⟩⟩,
    constProtocol_specialSoundness _ _, fun h => ?_, ?_⟩
  · have := h true () false () true () (by decide) rfl rfl
    simp at this
  · exact ((constProtocol_specialSoundness Bool fun _ _ _ _ _ _ => false).comap
      (fun x _ => x) id).mapWitness (fun _ _ => true) fun _ _ h => ⟨h, rfl⟩

/-! ### B′. Generic verifier knowledge-soundness transfer (`Verifier.KnowledgeSound.comap`) -/

section VerifierPredicates

variable {X Y X' Y' T C Z : Type} [Fintype C] [Nonempty C]
  {P' : SigmaProtocol X' Y' T C Z} {f : X → Y → X'} {g : Y → Y'}

/-- Knowledge soundness of the derived verifier for the relation "`w` is a witness of `g y`", by
`Verifier.KnowledgeSound.comap`. -/
example {W' : Type} {R' : W' → Y' → Prop} {E : Y' → Spec.Transcript P'.interactiveSpec → Unit → W'}
    {ε : ℝ≥0∞} (h : P'.toInteractiveVerifier.KnowledgeSound (Function.swap R') Accept E ε) :
    (P'.comap f g).toInteractiveVerifier.KnowledgeSound (fun y w => R' w (g y)) Accept
      (fun y => E (g y)) ε :=
  Verifier.KnowledgeSound.comap h g

end VerifierPredicates

end Probes

end Cslib.Crypto.Protocols.SigmaProtocol

/-! ### C. Client of the efficiency transfers: Schnorr's protocol on the sum of two statements -/

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal

variable (F : PrimeOrderGroupFamily)

/-- Statement map: a pair of group elements to their sum. -/
def sumStatement (i : ℕ × F.Desc) (y : F.Carrier i.2 × F.Carrier i.2) : F.Carrier i.2 := y.1 + y.2

/-- Pairs of group elements as words. -/
def encSumStatement (i : ℕ × F.Desc) : F.Carrier i.2 × F.Carrier i.2 ↪ List Bool :=
  encProd (F.encodeEmbedding i.2) (F.encodeEmbedding i.2)

/-- The statement map on words: split the pair and add with the family's word addition. -/
def sumStatementWord (p : (ℕ × F.Desc) × List Bool) : List Bool :=
  F.add (p.1.2, undelimit p.2, dropDelimited p.2)

theorem computableInPolyTime_sumStatementWord :
    ComputableInPolyTime F.sumStatementWord (encProd F.schnorrEncoding.index encBits) encBits := by
  have hd : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool => p.1.2)
      (encProd (encProd encUnary F.encDesc) encBits) F.encDesc := by fun_prop
  have hw : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool => p.2)
      (encProd (encProd encUnary F.encDesc) encBits) encBits := by fun_prop
  exact F.computableInPolyTime_add.comp
    (hd.prod ((ComputableInPolyTime.undelimit.comp hw).prod (ComputableInPolyTime.dropDelimited.comp
      hw)))

theorem sumStatementWord_encSumStatement (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × F.Carrier i.2) :
    F.sumStatementWord (i, F.encSumStatement i y) =
      F.schnorrEncoding.statement i (F.sumStatement i y) := by
  obtain ⟨u₀, u₁⟩ := y
  simp only [sumStatementWord, encSumStatement, undelimit_encProd, dropDelimited_encProd,
    schnorrEncoding, encodeEmbedding, Function.Embedding.coeFn_mk, sumStatement]
  exact F.add_encode i.2 u₀ u₁

/-- Schnorr's protocol on `u₀ + u₁`, as a protocol for "both `u₀` and `u₁` have known discrete
logarithms", with witness map `(α₀, α₁) ↦ α₀ + α₁`. -/
noncomputable def schnorrSumFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2) × ZMod (F.order i.2)) (F.Carrier i.2 × F.Carrier i.2)
      (F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2)) :=
  (F.schnorrFamily i).comap (fun x _ => x.1 + x.2) (F.sumStatement i)

/-- Efficient special HVZK against the ideal-sampling honest prover transfers, with the same
error. -/
theorem efficientSpecialHVZK_schnorrSum_ideal :
    EfficientSpecialHVZK F.schnorrSumFamily
      (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
      (F.schnorrEncoding.withStatement F.encSumStatement)
      (fun i y c => linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod (F.order i.2))
        (F.Carrier i.2) (F.generator i.2)) id (Function.Embedding.refl _) (F.sumStatement i y) c)
      (fun i => 1 / 2 ^ i.1) :=
  F.efficientSpecialHVZK_schnorr_ideal.comap
    (fun i x y h => by simp only [sumStatement, add_smul, h.1, h.2])
    F.computableInPolyTime_sumStatementWord F.sumStatementWord_encSumStatement

/-- Efficient special soundness transfers for the relation "`α` is a discrete logarithm of
`u₀ + u₁`": the extracted witness is one for the mapped statement only. -/
theorem efficientSpecialSoundness_schnorrSum :
    EfficientSpecialSoundness F.schnorrSumFamily
      (fun i (α : ZMod (F.order i.2)) y => α • F.generator i.2 = F.sumStatement i y)
      (F.schnorrEncoding.withStatement F.encSumStatement) (fun i => F.encScalar i.2)
      (fun i y => F.schnorrExtract i (F.sumStatement i y)) :=
  F.efficientSpecialSoundness_schnorr.comap _
    F.computableInPolyTime_sumStatementWord F.sumStatementWord_encSumStatement

/-- The hypotheses of `EfficientSpecialSoundness.mapWitness` can be met: the identity witness map,
computed on words by a projection. -/
example :
    EfficientSpecialSoundness F.schnorrFamily (fun i α u => α • F.generator i.2 = u)
      F.schnorrEncoding (fun i => F.encScalar i.2)
      (fun i y t c z c' z' => F.schnorrExtract i y t c z c' z') :=
  F.efficientSpecialSoundness_schnorr.mapWitness (fun _ w _ => w) (fun _ _ _ h => h) _
    (kw := fun p => p.2.1) (by fun_prop) fun _ _ _ => rfl

/-- The relation of `schnorrSumFamily` reduces to Schnorr's: condition (i) by adding the
exponents, condition (ii) because every element is a multiple of the generator. The extractor
above returns a discrete logarithm of `u₀ + u₁`, from which the two discrete logarithms are not
computed: this is the case in which knowledge soundness is not inherited. -/
example (i : ℕ × F.Desc) :
    LanguageReduction
      (fun (x : ZMod (F.order i.2) × ZMod (F.order i.2)) (y : F.Carrier i.2 × F.Carrier i.2) =>
        x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
      (fun (α : ZMod (F.order i.2)) (u : F.Carrier i.2) => α • F.generator i.2 = u)
      (fun x _ => x.1 + x.2) (F.sumStatement i) :=
  ⟨fun x y h => by simp only [sumStatement, add_smul, h.1, h.2], fun y _ => by
    obtain ⟨α₀, h₀⟩ := F.smul_generator_surjective i.2 y.1
    obtain ⟨α₁, h₁⟩ := F.smul_generator_surjective i.2 y.2
    exact ⟨(α₀, α₁), h₀, h₁⟩⟩

end Cslib.Crypto.PrimeOrderGroupFamily

/-! ### D. Encoded counterpart: a `LevinReduction` gives a `LanguageReduction` -/

/-- A Levin reduction of NP relations (instance map, forward and backward witness maps, all
polynomial time) is a language reduction; its backward witness map gives condition (ii). -/
example {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : Cslib.Complexity.NPRelation encA} {S : Cslib.Complexity.NPRelation encB}
    (r : Cslib.Complexity.LevinReduction R S) :
    Cslib.Crypto.Protocols.SigmaProtocol.LanguageReduction (fun w a => R.IsWitness a w)
      (fun w b => S.IsWitness b w) (fun w a => r.forwardWitness (a, w)) r.toFun :=
  .of_witnessMap (fun w a h => r.isWitness_forwardWitness a w h)
    (fun w a => r.backwardWitness (a, w)) fun w a h => r.isWitness_backwardWitness a w h

/-! ### E. Efficient verification under a non-identity statement map -/

section

open Cslib.Crypto.Protocols.SigmaProtocol Turing.MultiTapeTM

/-- Forgetting an auxiliary tag attached to a Lyubashevsky statement yields a polynomial-time
verifier for the derived protocol (`EfficientVerifier.comap` with non-identity `gw`). -/
example :
    EfficientVerifier
      (fun p => (lyubashevskyFamily p).comap (fun x _ => x) (fun y : _ × List Bool => y.1))
      (lyubashevskyEncoding.withStatement fun p =>
        encProd (lyubashevskyEncoding.statement p) encBits) :=
  efficientVerifier_lyubashevsky.comap (fun _ x _ => x) (gw := fun p => undelimit p.2)
    (by fun_prop) fun _ y => undelimit_encProd _ _ y.1 y.2

end

end
