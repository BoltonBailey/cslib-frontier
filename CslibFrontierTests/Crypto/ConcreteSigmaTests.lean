/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.LinearSigmaProtocol.Concrete
import CslibFrontier.Crypto.Computational.ModulusGeneration.Concrete
import CslibFrontier.Crypto.Computational.SchnorrProofOfKnowledge.Concrete
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Concrete Sigma-protocol, Schnorr PoK, and efficient ZK boundary tests

Consolidated concrete Schnorr PoK, parallel soundness, SHVZK, and word-verifier
non-vacuity and sharpness checks.
-/

set_option linter.privateModule false

/-! ## ConcreteSchnorrPoKModGenSigma -/

section ConcreteSchnorrPoKModGenSigmaSection

namespace CslibFrontierTests.Crypto.ConcreteSchnorrPoKModGenSigma

open Cslib Cslib.Crypto Cslib.Probability Cslib.Interactive
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Schnorr PoK and Discrete-Log Concrete Checks (`schnorrGroups`, `d23`, `q = 11`) -/

section SchnorrPoKTests

open Cslib.Crypto.PrimeOrderGroupFamily

private def d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

private local instance : AddCommGroup (schnorrGroups.Carrier d23) := schnorrGroups.addCommGroup d23
private local instance : Module (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) :=
  schnorrGroups.module d23
private local instance : NeZero (schnorrGroups.order d23) :=
  ⟨(schnorrGroups.prime_order d23).ne_zero⟩

private noncomputable def u23 : schnorrGroups.Carrier d23 :=
  (7 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23

private theorem u23_ne_zero : u23 ≠ 0 := by
  intro h
  have hinj := schnorrGroups.smul_generator_injective d23
  have hz : (7 : ZMod (schnorrGroups.order d23)) = 0 := hinj (by simpa [u23] using h)
  revert hz
  decide

private theorem schnorr_concrete_attacks :
    schnorrGroups.schnorrZeroGuessProver.IsPPT (encProd encUnary schnorrGroups.encDesc) ∧
    IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits
      (fun input => schnorrGroups.dlogZeroGuesser input.1 input.2) ∧
    ¬ Game.SuccWithin (schnorrGroups.schnorrAcceptGame d23 u23)
        (fun _ (_ : Unit) A => A = schnorrGroups.schnorrZeroGuessProver)
        (fun _ _ => (22 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23))
        (fun _ (_ : Unit) A => A = schnorrGroups.dlogZeroGuesser)
        (fun _ _ => (22 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (schnorrGroups.schnorrAcceptGame d23 u23)
        (fun _ (_ : Unit) A => A = schnorrGroups.schnorrWitnessProver (fun _ => 7))
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine ⟨schnorrGroups.isPPT_schnorrZeroGuessProver,
    schnorrGroups.isPPTOn_dlogZeroGuesser, ?_, ?_, ?_⟩
  · intro hsucc
    have hle := hsucc 0 () schnorrGroups.schnorrZeroGuessProver rfl
    rw [schnorrGroups.succProbability_schnorrAcceptGame_zeroGuess d23 u23_ne_zero 0,
      show schnorrGroups.order d23 = 11 from rfl] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := (schnorrGroups.inv_le_succProbability_discreteLogGame_zeroGuesser
      (fun _ => PMF.pure d23) (n := 0) (M := 11) fun d hd => by
        rw [(PMF.mem_support_pure_iff _ _).mp hd]; exact le_rfl).trans
      (hsucc 0 () schnorrGroups.dlogZeroGuesser rfl)
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := hsucc 0 () (schnorrGroups.schnorrWitnessProver (fun _ => 7)) rfl
    rw [u23, schnorrGroups.succProbability_schnorrAcceptGame_witness (fun _ => 7) d23 0] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim

/-- Witness-knowing prover emitting the non-canonical response `(z₀.val + q).bits` on `d23`. -/
private def schnorrNonCanonicalWitnessProver : MaliciousProver (ℕ × schnorrGroups.Desc) where
  commit i _ := pure (schnorrGroups.encode i.2 (0 : schnorrGroups.Carrier i.2), [])
  respond i _ cWord :=
    let z₀ : ZMod (schnorrGroups.order i.2) := (ofBits cWord : ZMod (schnorrGroups.order i.2)) * 7
    pure (z₀.val + schnorrGroups.order i.2).bits

/-- Concrete PPT certificates and non-vacuity / cheating bounds for `schnorrProbAcceptExperiment`,
`schnorrProbImpersonationExperiment`, and `schnorrProbImpersonationGame` on `d23` (`q = 11`). -/
example :
    IsPPTOn (encProd (encProd encUnary schnorrGroups.encDesc) encBits) encBool
      (fun p => schnorrGroups.schnorrProbAcceptExperiment schnorrGroups.schnorrZeroGuessProver
        p.1.1 p.1.2 p.2) ∧
    IsPPTOn (encProd encUnary schnorrGroups.encDesc) encBool
      (fun p => schnorrGroups.schnorrProbImpersonationExperiment
        schnorrGroups.schnorrZeroGuessProver p.1 p.2) ∧
    0 < Game.succProbability (ProbComp.eval
      (schnorrGroups.schnorrProbImpersonationExperiment
        schnorrGroups.schnorrZeroGuessProver 0 d23)) ∧
    ¬ Game.SuccWithin (schnorrGroups.schnorrProbImpersonationGame (fun _ => PMF.pure d23))
        (fun _ (_ : Unit) A => A = schnorrGroups.schnorrZeroGuessProver)
        (fun _ _ => (22 : ℝ≥0)⁻¹) ∧
    Game.succProbability (ProbComp.eval
      (schnorrGroups.schnorrProbAcceptExperiment (schnorrGroups.schnorrWitnessProver fun _ => 7)
        0 d23 (schnorrGroups.encode d23 u23))) = 1 := by
  refine ⟨schnorrGroups.isPPTOn_schnorrProbAcceptExperiment
      schnorrGroups.isPPT_schnorrZeroGuessProver,
    schnorrGroups.isPPTOn_schnorrProbImpersonationExperiment
      schnorrGroups.isPPT_schnorrZeroGuessProver,
    schnorrGroups.pos_succProbability_schnorrProbImpersonationExperiment_zeroGuess d23 0,
    ?_, schnorrGroups.succProbability_schnorrProbAcceptExperiment_witness (fun _ => 7) d23 0⟩
  intro hsucc
  have hle := (schnorrGroups.inv_le_succProbability_schnorrProbImpersonationGame_zeroGuess
    (fun _ => PMF.pure d23) (n := 0) (M := 11) fun d hd => by
      rw [(PMF.mem_support_pure_iff _ _).mp hd]; exact le_rfl).trans
    (hsucc 0 () schnorrGroups.schnorrZeroGuessProver rfl)
  exact (not_lt_of_ge hle (by norm_num)).elim

/-- Floor-free `DiscreteLog` security for `schnorrProbImpersonationGame` requires only `hDL` and
`hA` (no group-order lower-bound floor). -/
example {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {A : MaliciousProver (ℕ × F.Desc)} (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    Negligible fun n => Game.succProbability (F.schnorrProbImpersonationGame setup A n) :=
  DiscreteLog.negligible_schnorrProbImpersonationGame hDL hA

/-- Point-level canonical (`encScalar d23 7`) vs non-canonical (`(18 : ℕ).bits` and `[false]`)
response separation between `encodeSchnorrVerify` and `AcceptsWord` on `d23`. -/
example :
    (schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
      (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 1)
      (schnorrGroups.encScalar d23 7) = true ∧
      AcceptsWord schnorrGroups.schnorrFamily schnorrGroups.schnorrEncoding (0, d23) u23
        (schnorrGroups.encode d23 0) 1 (schnorrGroups.encScalar d23 7)) ∧
    (schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
      (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 1) (18 : ℕ).bits = true ∧
      ¬ AcceptsWord schnorrGroups.schnorrFamily schnorrGroups.schnorrEncoding (0, d23) u23
        (schnorrGroups.encode d23 0) 1 (18 : ℕ).bits) ∧
    (schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
      (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 0) [false] = true ∧
      ¬ AcceptsWord schnorrGroups.schnorrFamily schnorrGroups.schnorrEncoding (0, d23) u23
        (schnorrGroups.encode d23 0) 0 [false]) := by
  have hver7 : schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
      (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 1)
      (schnorrGroups.encScalar d23 7) = true :=
    (schnorrGroups.encodeSchnorrVerify_eq_true_iff d23 u23 _ _ _).mpr <| by
      simp [u23, encScalar, encNat_apply, ofBits_bits]
  have hver18 : schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
      (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 1) (18 : ℕ).bits = true :=
    (schnorrGroups.encodeSchnorrVerify_eq_true_iff d23 u23 _ _ _).mpr <| by
      have h18 : (18 : ZMod (schnorrGroups.order d23)) = 7 := by
        change (18 : ZMod 11) = 7; decide
      simp [u23, encScalar, encNat_apply, ofBits_bits, h18]
  have hverFalse : schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
      (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 0) [false] = true :=
    (schnorrGroups.encodeSchnorrVerify_eq_true_iff d23 u23 _ _ _).mpr <| by
      simp [encScalar, encNat_apply, show ofBits [false] = 0 from rfl,
        show ofBits [] = 0 from rfl]
  refine ⟨⟨hver7, (schnorrGroups.acceptsWord_schnorr_iff 0 d23 u23 _ 1 _).mpr ⟨hver7, by decide⟩⟩,
    ⟨hver18, fun h => by
      have hcan := ((schnorrGroups.acceptsWord_schnorr_iff 0 d23 u23 _ 1 _).mp h).2
      revert hcan; decide⟩,
    ⟨hverFalse, fun h => by
      have hcan := ((schnorrGroups.acceptsWord_schnorr_iff 0 d23 u23 _ 0 _).mp h).2
      revert hcan; decide⟩⟩

/-- Prover-level `1` vs `0` separation between `schnorrProbAcceptExperiment` and
`schnorrAcceptGame` on `d23` via `schnorrNonCanonicalWitnessProver`. -/
example :
    Game.succProbability (ProbComp.eval
      (schnorrGroups.schnorrProbAcceptExperiment schnorrNonCanonicalWitnessProver 0 d23
        (schnorrGroups.encode d23 u23))) = 1 ∧
    Game.succProbability
      (schnorrGroups.schnorrAcceptGame d23 u23 schnorrNonCanonicalWitnessProver 0) = 0 := by
  classical
  constructor
  · have hgame : ProbComp.eval (schnorrGroups.schnorrProbAcceptExperiment
        schnorrNonCanonicalWitnessProver 0 d23 (schnorrGroups.encode d23 u23)) =
        PMF.pure true := by
      simp only [schnorrProbAcceptExperiment, schnorrNonCanonicalWitnessProver,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def]
      have hconst : (fun c : ZMod (schnorrGroups.order d23) => PMF.pure
          (schnorrGroups.encodeSchnorrVerify d23 (schnorrGroups.encode d23 u23)
            (schnorrGroups.encode d23 0) (schnorrGroups.encScalar d23 c)
            (((ofBits (schnorrGroups.encScalar d23 c) : ZMod (schnorrGroups.order d23)) *
              7).val + schnorrGroups.order d23).bits)) = fun _ => PMF.pure true := by
        funext c
        exact congrArg PMF.pure <|
          (schnorrGroups.encodeSchnorrVerify_eq_true_iff d23 u23 _ _ _).mpr <| by
            simp [u23, encScalar, encNat_apply, ofBits_bits, mul_smul]
      rw [hconst, PMF.bind_const]
    rw [hgame, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  · have hgame : schnorrGroups.schnorrAcceptGame d23 u23 schnorrNonCanonicalWitnessProver 0 =
        PMF.pure false := by
      simp only [schnorrAcceptGame, acceptanceGame, schnorrNonCanonicalWitnessProver,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
      have hconst : (fun c : ZMod (schnorrGroups.order d23) => PMF.pure (decide (AcceptsWord
          schnorrGroups.schnorrFamily schnorrGroups.schnorrEncoding (0, d23) u23
          (schnorrGroups.encode d23 0) c
          (((ofBits (schnorrGroups.schnorrEncoding.challenge (0, d23) c) :
            ZMod (schnorrGroups.order d23)) * 7).val + schnorrGroups.order d23).bits))) =
          fun _ => PMF.pure false := by
        funext c
        refine congrArg PMF.pure (decide_eq_false_iff_not.mpr fun hacc => ?_)
        have hcan := ((schnorrGroups.acceptsWord_schnorr_iff 0 d23 u23 _ c _).mp hacc).2
        have hof := congrArg ofBits hcan
        have hq : schnorrGroups.order d23 = 11 := rfl
        have hlt := ZMod.val_lt
          ((ofBits (schnorrGroups.schnorrEncoding.challenge (0, d23) c) :
            ZMod (schnorrGroups.order d23)) * 7)
        simp only [ofBits_bits, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hof
        omega
      rw [hconst, PMF.bind_const]
    simp [hgame, Game.succProbability]

end SchnorrPoKTests

/-! ### 2. Modulus Generation Concrete Checks (`n = 3, 5, 10, 12`) -/

section ModulusGenTests

private theorem modgen_concrete_soundness_and_symmetry :
    Game.succProbability (randomPrimeCompositeGame 10) ≤ (300 : ℝ≥0) / 1024 ∧
    Game.succProbability (randomPrimeFailGame 5) ≤ (32 : ℝ≥0)⁻¹ ∧
    Game.succProbability (genModulusInvalidGame 12) ≤ (866 : ℝ≥0) / 4096 ∧
    Game.IndistinguishableWithin (fun D _ => randomPrimeIdGame D 3)
      (fun D _ => randomPrimeSwapGame 5 7 D 3) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show (3 * 10 ^ 2 : ℝ≥0) = 300 by norm_num,
      show (2 ^ 10 : ℝ≥0) = 1024 by norm_num] using
      succProbability_randomPrimeCompositeGame_le 10
  · simpa [show (2 ^ 5 : ℝ≥0) = 32 by norm_num] using
      succProbability_randomPrimeFailGame_le_inv_two_pow (n := 5) (by decide)
  · simpa [show (6 * 12 ^ 2 + 2 : ℝ≥0) = 866 by norm_num,
      show (2 ^ 12 : ℝ≥0) = 4096 by norm_num] using
      succProbability_genModulusInvalidGame_le_inv_two_pow 12
  · exact indistinguishableWithin_randomPrimeSwapGame (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _

end ModulusGenTests

/-! ### 3. Interactive Sigma Protocol Concrete Checks (`ZMod 7` 2D Linear Subspace) -/

section InteractiveSigmaTests

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def linMap7 (_ : ZMod 7 × ZMod 7) : ZMod 7 →ₗ[ZMod 7] ZMod 7 × ZMod 7 :=
  LinearMap.inl (ZMod 7) (ZMod 7) (ZMod 7)

private noncomputable def linProto7 :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  linear linMap7 id (Function.Embedding.refl (ZMod 7))

private noncomputable def linCommit7 :
    ZMod 7 → ZMod 7 × ZMod 7 → ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) :=
  linearCommit linMap7

private noncomputable def linSim7 :
    ZMod 7 × ZMod 7 → ZMod 7 → ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) :=
  linearSimComp linMap7 id (Function.Embedding.refl (ZMod 7))

private def badSim7 (_ : ZMod 7 × ZMod 7) (_ : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) :=
  pure ((0, 1), 0)

private def yTrue7 : ZMod 7 × ZMod 7 := (3, 0)
private def yFalse7 : ZMod 7 × ZMod 7 := (0, 1)

private theorem yFalse7_not_mem_language :
    yFalse7 ∉ Interactive.language
      (Function.swap fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y) := by
  rintro ⟨x, hx⟩
  simp only [Function.swap, linMap7, LinearMap.inl_apply, yFalse7, Prod.mk.injEq] at hx
  exact one_ne_zero hx.2.symm

private theorem linProto7_false_accept : linProto7.Accepts yFalse7 (0, 6) 1 0 := by
  rw [linProto7, linear_accepts_iff]
  decide

private theorem badSim7_rejects (c : ZMod 7) (tz : (ZMod 7 × ZMod 7) × ZMod 7)
    (htz : tz ∈ (ProbComp.eval (badSim7 yTrue7 c)).support) :
    ¬ linProto7.Accepts yTrue7 tz.1 c tz.2 := by
  rw [badSim7, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htz
  subst htz
  rw [linProto7, linear_accepts_iff]
  intro h
  have h2 := congrArg Prod.snd h
  simp only [linMap7, LinearMap.inl_apply, Prod.snd_add, yTrue7] at h2
  exact one_ne_zero h2.symm

private theorem interactive_sigma_hvzk_checks :
    Game.IndistinguishableWithin (linProto7.interactiveHVZKRealGame linCommit7 yTrue7 3)
      (linProto7.interactiveHVZKSimGame linSim7 yTrue7) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin (linProto7.interactiveHVZKRealGame linCommit7 yTrue7 3)
        (linProto7.interactiveHVZKSimGame badSim7 yTrue7)
        (fun _ (_ : Unit) D => D = linProto7.interactiveAcceptDistinguisher yTrue7)
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hcomp : linProto7.Complete fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y :=
    linear_complete linMap7 id (Function.Embedding.refl (ZMod 7))
  have hzk : linProto7.SpecialHVZK (fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y)
      (linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7))) :=
    linear_specialHVZK linMap7 id (Function.Embedding.refl (ZMod 7))
  have hcr : linProto7.CommitRealizedBy linCommit7 :=
    commitRealizedBy_linear linMap7 id (Function.Embedding.refl (ZMod 7))
  have hsr : ∀ y c, ProbComp.eval (linSim7 y c) =
      linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7)) y c :=
    eval_linearSimComp linMap7 id (Function.Embedding.refl (ZMod 7))
  have hxy : linMap7 yTrue7 3 = id yTrue7 := rfl
  refine ⟨indistinguishableWithin_interactiveHVZK_of_hvzk (hzk.hvzk_zero hcr hsr) hxy _, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (linProto7.interactiveAcceptDistinguisher yTrue7) rfl ?_
  rw [linProto7.advantage_interactiveHVZK_accept_rejecting_sim_eq_one
    hcomp hcr hxy badSim7_rejects 0]
  norm_num

private theorem interactive_sigma_soundness_checks :
    Game.SuccWithin (linProto7.soundGame yFalse7)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (linProto7.soundGame yFalse7)
        (fun _ (_ : Unit) A => A = linProto7.interactiveFixedProver (0, 6) 0)
        (fun _ _ => (14 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (linProto7.soundGame yFalse7)
        (fun _ (_ : Unit) A => A = linProto7.interactiveSimGuessProver linSim7 yFalse7 1)
        (fun _ _ => (14 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (linProto7.soundGame yTrue7)
        (fun _ (_ : Unit) A => A = fun _ =>
          linProto7.toInteractiveProver linCommit7 yTrue7 3 >>= fun st =>
            ProverStrategy.bindLeaf linProto7.interactiveSpec st fun _ _ => pure ())
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hcomp : linProto7.Complete fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y :=
    linear_complete linMap7 id (Function.Embedding.refl (ZMod 7))
  have hsound : linProto7.SpecialSoundness (fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y)
      (linearExtract (Function.Embedding.refl (ZMod 7))) :=
    linear_specialSoundness linMap7 id (Function.Embedding.refl (ZMod 7))
  have hzk : linProto7.SpecialHVZK (fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y)
      (linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7))) :=
    linear_specialHVZK linMap7 id (Function.Embedding.refl (ZMod 7))
  have hcr : linProto7.CommitRealizedBy linCommit7 :=
    commitRealizedBy_linear linMap7 id (Function.Embedding.refl (ZMod 7))
  have hsr : ∀ y c, ProbComp.eval (linSim7 y c) =
      linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7)) y c :=
    eval_linearSimComp linMap7 id (Function.Embedding.refl (ZMod 7))
  have hxy : linMap7 yTrue7 3 = id yTrue7 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      hsound.succWithin_soundGame (Within := fun _ (_ : Unit) _ => True) yFalse7_not_mem_language
  · intro hsucc
    have hle := hsucc 0 () (linProto7.interactiveFixedProver (0, 6) 0) rfl
    rw [linProto7.succProbability_soundGame_fixedProver_of_specialSoundness hsound
      yFalse7_not_mem_language linProto7_false_accept 0, ZMod.card] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := hsucc 0 () (linProto7.interactiveSimGuessProver linSim7 yFalse7 1) rfl
    have hacc : ∀ tz ∈ (ProbComp.eval (linSim7 yFalse7 1)).support,
        linProto7.Accepts yFalse7 tz.1 1 tz.2 := fun tz htz => by
      rw [hsr] at htz; exact hzk.accepts yFalse7 1 tz htz
    rw [linProto7.succProbability_soundGame_simGuessProver hsound yFalse7_not_mem_language hacc 0,
      ZMod.card] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := hsucc 0 () _ rfl
    rw [linProto7.succProbability_soundGame_honest hcomp hcr hxy 0] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim

end InteractiveSigmaTests

end CslibFrontierTests.Crypto.ConcreteSchnorrPoKModGenSigma

end ConcreteSchnorrPoKModGenSigmaSection

/-! ## ConcreteSigmaZK -/

section ConcreteSigmaZKSection

namespace CslibFrontierTests.Crypto.ConcreteSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability Cslib.Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete `ZMod 3` Sigma protocol parallel soundness, SHVZK, and refutations -/

private structure ZMod3Witness where
  val : ZMod 3

private noncomputable def zmod3Map : Unit → ZMod 3 →ₗ[ZMod 3] ZMod 3 × ZMod 3 :=
  fun _ =>
    { toFun := fun r => (r, 0)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }

private noncomputable def zmod3Protocol :
    SigmaProtocol (ZMod 3) Unit (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) :=
  SigmaProtocol.linear zmod3Map (fun _ => (0, 1)) (Function.Embedding.refl _)

private lemma zmod3_specialSoundness :
    zmod3Protocol.SpecialSoundness (fun (x : ZMod3Witness) _ => zmod3Map () x.val = (0, 1))
      (fun y t c z c' z' => ⟨linearExtract (Function.Embedding.refl _) y t c z c' z'⟩) := by
  intro y t c z c' z' hc hz hz'
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact linear_specialSoundness zmod3Map (fun _ => (0, 1)) (Function.Embedding.refl _)
    y t c z c' z' hc hz hz'

private lemma zmod3_not_mem :
    () ∉ Interactive.language
      (Function.swap fun (x : ZMod3Witness) _ => zmod3Map () x.val = (0, 1)) := by
  rintro ⟨x, hx⟩
  simp only [Function.swap, zmod3Map, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hx
  exact absurd hx.2 (by decide)

private def encZMod3 : ZMod 3 ↪ List Bool :=
  ⟨fun x => encNat x.val, fun _ _ h => ZMod.val_injective 3 (encNat.injective h)⟩

private def zmod3Encoding :
    Encoding Unit (fun _ => Unit) (fun _ => ZMod 3 × ZMod 3) (fun _ => ZMod 3)
      (fun _ => ZMod 3) where
  index := encUnit
  statement _ := encUnit
  commitment _ := encProd encZMod3 encZMod3
  challenge _ := encZMod3
  response _ := encZMod3

/-- Plain-model concrete `k`-fold parallel soundness `(1 / 3) ^ (k n)` for `zmod3Protocol` on
`SigmaProtocol.soundGame`, with non-`Inhabited` witness type `ZMod3Witness`. -/
example (k : ℕ → ℕ) {Resource : Type}
    (Within : ℕ → Resource →
      (∀ n, ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (zmod3Protocol.parallelRepetition (k n)).interactiveSpec Unit)) → Prop) :
    Game.SuccWithin
      (fun A n => (zmod3Protocol.parallelRepetition (k n)).soundGame () (fun _ => A n) n)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    succWithin_soundGame_parallelRepetition (P := fun _ => zmod3Protocol)
      (fun _ => zmod3_specialSoundness) k (y := fun _ => ()) (fun _ => zmod3_not_mem)
      (Within := Within)

/-- Unconditional 1-round word soundness `1 / 3` and `k`-fold parallel soundness `(1 / 3) ^ k`
for `zmod3Protocol` in `acceptanceGame` (no extractor realization or `Inhabited` witness). -/
example (k : ℕ) {Resource : Type}
    (Within : ℕ → Resource → MaliciousProver Unit → Prop) :
    Game.SuccWithin
        (fun A _ => acceptanceGame (fun _ => zmod3Protocol) zmod3Encoding A () ()
          (PMF.uniformOfFintype (ZMod 3)))
        Within (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      Game.SuccWithin
        (fun A _ => acceptanceGame (fun _ => zmod3Protocol.parallelRepetition k)
          (zmod3Encoding.parallelRepetition fun _ => k) A () ()
          (PMF.uniformOfFintype (Fin k → ZMod 3)))
        Within (fun _ _ => (1 / 3 : ℝ≥0) ^ k) := by
  have hy : ∀ _ : ℕ, ¬ ∃ x : ZMod3Witness, zmod3Map () x.val = (0, 1) := fun _ ⟨x, hx⟩ =>
    zmod3_not_mem ⟨x, hx⟩
  refine ⟨?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      succWithin_acceptanceGame (fun _ => zmod3_specialSoundness) (idx := fun _ => ()) hy
        (Within := Within)
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      succWithin_acceptanceGame_parallelRepetition (fun _ => zmod3_specialSoundness)
        (fun _ => k) (idx := fun _ => ()) hy (Within := Within)

private noncomputable def zmod3ValidProtocol :
    SigmaProtocol (ZMod 3) Unit (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) :=
  SigmaProtocol.linear zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _)

private lemma zmod3Valid_mem : zmod3Map () (1 : ZMod 3) = (1, 0) := by
  simp [zmod3Map]

private noncomputable def zmod3ValidSimComp (_ : Unit) (c : ZMod 3) :
    ProbComp ((ZMod 3 × ZMod 3) × ZMod 3) :=
  (fun z => (zmod3Map () z - c • (1, 0), z)) <$> ProbComp.uniform (ZMod 3)

/-- Unconditional exact concrete Attack Game 20.4 SHVZK (`ε = 0`) for `AND`-composed and
`k`-fold parallel-repeated `zmod3ValidProtocol` on the non-empty relation `zmod3Map () x = (1, 0)`
(witnessed by `1`). -/
example (k : ℕ) {σ Resource : Type}
    (WithinAnd : ℕ → Resource →
      CHVZKAdversary Unit (fun _ => ZMod 3 × ZMod 3) (fun _ => Unit × Unit)
        (fun _ => (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (fun _ => ZMod 3)
        (fun _ => ZMod 3 × ZMod 3) σ → Prop)
    (WithinPar : ℕ → Resource →
      CHVZKAdversary Unit (fun _ => ZMod 3) (fun _ => Unit)
        (fun _ => Fin k → ZMod 3 × ZMod 3) (fun _ => Fin k → ZMod 3)
        (fun _ => Fin k → ZMod 3) σ → Prop) :
    zmod3Map () (1 : ZMod 3) = (1, 0) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame (fun _ => zmod3ValidProtocol.andProof zmod3ValidProtocol)
          (fun _ x _ => zmod3Map () x.1 = (1, 0) ∧ zmod3Map () x.2 = (1, 0)) (fun _ => PMF.pure ()))
        (chvzkSimGame (fun _ x _ => zmod3Map () x.1 = (1, 0) ∧ zmod3Map () x.2 = (1, 0))
          (fun _ => PMF.pure ()) (andSimulator (fun _ => zmod3ValidSimComp)
            (fun _ => zmod3ValidSimComp)))
        WithinAnd (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame (fun _ => zmod3ValidProtocol.parallelRepetition k)
          (fun _ x _ => zmod3Map () x = (1, 0)) (fun _ => PMF.pure ()))
        (chvzkSimGame (fun _ x _ => zmod3Map () x = (1, 0)) (fun _ => PMF.pure ())
          (parallelSimulator (fun _ => zmod3ValidSimComp) (fun _ => k)))
        WithinPar (fun _ _ => 0) := by
  have hreal : SimulatorRealizedBy
      (fun _ : Unit => linearSimulate zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      (fun _ => zmod3ValidSimComp) (fun _ => 0) := fun _ _ _ => by
    simp only [linearSimulate, zmod3ValidSimComp, ProbComp.eval_map, ProbComp.eval_uniform]
    exact CloseTo.refl _
  refine ⟨zmod3Valid_mem, ?_, ?_⟩
  · refine (indistinguishableWithin_chvzkGame_andProof
      (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      hreal hreal (fun _ _ _ _ _ _ _ _ => CloseTo.refl _) (fun _ _ _ _ _ _ _ _ => CloseTo.refl _)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (Within := WithinAnd)).mono fun _ _ => ?_
    simp
  · refine (indistinguishableWithin_chvzkGame_parallelRepetition (fun _ => k) (fun _ => k)
      (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      hreal (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => CloseTo.refl _)
      (fun _ _ _ _ => le_rfl) (Within := WithinPar)).mono fun _ _ => ?_
    simp

private noncomputable def unitChallengeProtocol :
    SigmaProtocol Unit Unit Unit Unit Unit where
  State := Unit
  commit _ _ := PMF.pure ((), ())
  respond _ _ _ _ := ()
  verify _ _ _ _ := true

private def unitEncoding :
    Encoding Unit (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) where
  index := encUnit
  statement _ := encUnit
  commitment _ := encUnit
  challenge _ := encUnit
  response _ := encUnit

private def zmod3NatEncoding :
    Encoding ℕ (fun _ => Unit) (fun _ => ZMod 3 × ZMod 3) (fun _ => ZMod 3)
      (fun _ => ZMod 3) where
  index := encNat
  statement _ := encUnit
  commitment _ := encProd encZMod3 encZMod3
  challenge _ := encZMod3
  response _ := encZMod3

/-- Unconditional non-vacuity refutations (`|C| = 1` via `constantProver`, and non-identically-zero
schedule `id` at `n₀ = 0` against uniform strict-PPT provers via `zeroRepProver`): both refuse
`Game.SuccWithin ... (fun _ _ => 1 / 2)`. -/
example :
    ¬ Game.SuccWithin
        (fun A _ => acceptanceGame (fun _ => unitChallengeProtocol) unitEncoding A () ()
          (PMF.uniformOfFintype Unit))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun A n => acceptanceGame (fun i => zmod3Protocol.parallelRepetition i)
          (zmod3NatEncoding.parallelRepetition id) A n ()
          (PMF.uniformOfFintype (Fin n → ZMod 3)))
        (fun _ (_ : Unit) A => A.IsPPT encNat) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have _hpptFromEqs : (zeroRepProver ℕ).IsPPT encNat := by
    refine ⟨?_, ?_⟩
    · change IsPPTOn (encProd encNat encBits) (encProd encBits encBits) fun p =>
        (zeroRepProver ℕ).commit p.1 p.2
      simp only [zeroRepProver_commit]
      fun_prop
    · change IsPPTOn (encProd encNat (encProd encBits encBits)) encBits fun p =>
        (zeroRepProver ℕ).respond p.1 p.2.1 p.2.2
      simp only [zeroRepProver_respond]
      fun_prop
  refine ⟨not_succWithin_acceptanceGame_of_card_one (fun _ => unitChallengeProtocol) unitEncoding
      (fun _ => ()) (fun _ => ()) (idx := fun _ => ()) (y := fun _ => ())
      (n₀ := 0) (r₀ := ()) rfl () rfl trivial (by norm_num), ?_⟩
  exact not_succWithin_acceptanceGame_parallelRepetition_zero (fun _ => zmod3Protocol)
    zmod3NatEncoding id (idx := id) (y := fun _ => ()) (n₀ := 0) (r₀ := ())
    rfl (isPPT_zeroRepProver encNat) (by norm_num)

/-! ### 2. Concrete Chaum–Pedersen in `schnorrGroups` (`d23`, order `11` mod `23`) -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

private noncomputable def d23BadTriple :
    schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 :=
  ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)

private noncomputable def d23GoodTriple :
    schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 :=
  ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (6 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)

private lemma d23_order_eq : schnorrGroups.order d23 = 11 := rfl

/-- `d23GoodTriple` is a Diffie–Hellman triple, with witness `3`. -/
private lemma d23GoodTriple_dh :
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = d23GoodTriple.2.1 ∧
      (3 : ZMod (schnorrGroups.order d23)) • d23GoodTriple.1 = d23GoodTriple.2.2 := by
  have h : (3 * 2 : ZMod (schnorrGroups.order d23)) = 6 := by
    change (3 * 2 : ZMod 11) = 6
    decide
  refine ⟨rfl, ?_⟩
  change (3 : ZMod (schnorrGroups.order d23)) •
      ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
    (6 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
  rw [smul_smul, h]

private lemma d23BadTriple_not_dh :
    ¬ ∃ β : ZMod (schnorrGroups.order d23),
      β • schnorrGroups.generator d23 = d23BadTriple.2.1 ∧
      β • d23BadTriple.1 = d23BadTriple.2.2 := by
  rintro ⟨β, hv, hw⟩
  change β • schnorrGroups.generator d23 =
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 at hv
  change β • ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
    (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 at hw
  have h1 : (β - 3) • schnorrGroups.generator d23 = 0 := by rw [sub_smul, hv, sub_self]
  have hβ : β = 3 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right
    (schnorrGroups.generator_ne_zero d23))
  rw [hβ, smul_smul] at hw
  have h2 : (3 * 2 - 1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    rw [sub_smul, hw, sub_self]
  have hne : (3 * 2 - 1 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    change (3 * 2 - 1 : ZMod 11) ≠ 0
    decide
  exact (schnorrGroups.generator_ne_zero d23) ((smul_eq_zero.mp h2).resolve_left hne)

/-- Attack Game 20.4 SHVZK for the 3-fold parallel repetition of fair-coin Chaum–Pedersen over
`d23` at security parameter `4`: every adversary has advantage at most
`2 * 3 * (1 / 2) ^ 4 = 3 / 8`, which is below `1`. The relation holds at `d23GoodTriple`. -/
example {σ : Type}
    (A : CHVZKAdversary (ℕ × schnorrGroups.Desc) (fun i => ZMod (schnorrGroups.order i.2))
      (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
      (fun i => Fin 3 → schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
      (fun i => Fin 3 → ZMod (schnorrGroups.order i.2))
      (fun i => Fin 3 → ZMod (schnorrGroups.order i.2)) σ) :
    Game.advantage
        (chvzkRealGame
          (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition 3)
          (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
          (fun n => (PMF.pure d23).map (n, ·)) A 4)
        (chvzkSimGame
          (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
          (fun n => (PMF.pure d23).map (n, ·))
          (parallelSimulator schnorrGroups.chaumPedersenSimulator fun _ => 3) A 4) ≤ 3 / 8 ∧
      (3 / 8 : ℝ≥0) < 1 ∧
      (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = d23GoodTriple.2.1 ∧
      (3 : ZMod (schnorrGroups.order d23)) • d23GoodTriple.1 = d23GoodTriple.2.2 := by
  refine ⟨?_, by norm_num, d23GoodTriple_dh⟩
  refine (schnorrGroups.indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition
    (fun _ => PMF.pure d23) (fun _ => 3) (Within := fun _ (_ : Unit) _ => True) 4 () A
    trivial).trans_eq ?_
  norm_num

/-- Unconditional concrete `k`-fold parallel soundness `(1 / 11) ^ (k n)` for fair-coin
Chaum–Pedersen on the explicit false DH triple `d23BadTriple`. -/
example (k : ℕ → ℕ) {Resource : Type}
    (Within : ℕ → Resource → MaliciousProver (ℕ × schnorrGroups.Desc) → Prop) :
    Game.SuccWithin
      (fun A n => acceptanceGame
        (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun i => k i.1)
        A (n, d23) d23BadTriple
        (PMF.uniformOfFintype (Fin (k n) → ZMod (schnorrGroups.order d23))))
      Within (fun n _ => (1 / 11 : ℝ≥0) ^ (k n)) := by
  simpa only [d23_order_eq, Nat.cast_ofNat] using
    schnorrGroups.succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition
      k (fun _ => d23) (y := fun _ => d23BadTriple) (fun _ => d23BadTriple_not_dh)
      (Within := Within)

/-- Unconditional non-vacuity tightness refutation for `d23` with non-zero challenge `c₀ = 1`
and `k n = 2`: `chaumPedersenZeroProver` is certified uniform strict PPT and refutes any
`Game.SuccWithin` bound strictly below `(1 / 11) ^ 2` when admitted by `Within`. -/
example :
    (schnorrGroups.chaumPedersenZeroProver (fun _ => 2) (fun _ _ => 1)).IsPPT
        schnorrGroups.chaumPedersenEncoding.index ∧
      ¬ Game.SuccWithin
        (fun A n => acceptanceGame
          (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition 2)
          (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
          A (n, d23) d23BadTriple
          (PMF.uniformOfFintype (Fin 2 → ZMod (schnorrGroups.order d23))))
        (fun _ (_ : Unit) A =>
          A = schnorrGroups.chaumPedersenZeroProver (fun _ => 2) (fun _ _ => 1))
        (fun _ _ => ((1 / 11 : ℝ≥0) ^ 2) / 2) := by
  have hc₀ : ComputableInPolyTime
      (fun p : (ℕ × schnorrGroups.Desc) × ℕ =>
        if h : p.2 < 2 then ((1 : ZMod (schnorrGroups.order p.1.2)).val) else 0)
      (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encNat := by
    have hp2 : ComputableInPolyTime
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ => p.2)
        (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ => decide (p.2 < 2))
        (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encBool :=
      ComputableInPolyTime.unary_lt' hp2 (ComputableInPolyTime.const 2)
    have hite : ComputableInPolyTime
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ => if p.2 < 2 then 1 else 0)
        (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encNat := by
      simpa only [decide_eq_true_eq] using hlt.ite (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0)
    have heq :
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ =>
          if _ : p.2 < 2 then ((1 : ZMod (schnorrGroups.order p.1.2)).val) else 0) =
          fun p => if p.2 < 2 then 1 else 0 := by
      funext p
      split_ifs
      · have : Fact (1 < schnorrGroups.order p.1.2) := ⟨(schnorrGroups.prime_order p.1.2).one_lt⟩
        exact ZMod.val_one (schnorrGroups.order p.1.2)
      · rfl
    rw [heq]
    exact hite
  have hppt := schnorrGroups.isPPT_chaumPedersenZeroProver (c₀ := fun _ _ => 1)
    (ComputableInPolyTime.const 2) hc₀
  refine ⟨hppt, ?_⟩
  exact schnorrGroups.not_succWithin_acceptanceGame_chaumPedersenProb_lt
    (fun _ => 2) (fun _ => d23) (fun _ => d23BadTriple) (fun _ _ => 1)
    (n₀ := 0) (r₀ := ()) rfl (by rw [d23_order_eq]; exact half_lt_self (by positivity))

/-- External-`module` transparency check: `chaumPedersenZeroProver` unfolds definitionally
through ordinary public imports (no `import all`). -/
example (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × schnorrGroups.Desc, Fin (k i.1) → ZMod (schnorrGroups.order i.2))
    (i : ℕ × schnorrGroups.Desc) (yWord sWord cWord : List Bool) :
    (schnorrGroups.chaumPedersenZeroProver k c₀).commit i yWord =
      (let vWord := undelimit (dropDelimited yWord)
       let wWord := dropDelimited (dropDelimited yWord)
       let ts := (List.range (k i.1)).map fun j =>
         let e := schnorrGroups.order i.2 - if h : j < k i.1 then (c₀ i ⟨j, h⟩).val else 0
         encProd encBits encBits
           (schnorrGroups.smul (i.2, e, vWord), schnorrGroups.smul (i.2, e, wWord))
       pure (encList encBits ts, [])) ∧
    (schnorrGroups.chaumPedersenZeroProver k c₀).respond i sWord cWord =
      pure (encList encBits (List.replicate (k i.1) (encNat 0))) :=
  ⟨rfl, rfl⟩

/-- External `module` callers can also inspect `chaumPedersenZeroProver`'s encoded commitment and
response directly via `chaumPedersenZeroProver_commit_eq` and `chaumPedersenZeroProver_respond_eq`:
with `c₀ = 0`, the prover commits to the encoded group-identity pair `(0, 0)` on every coordinate
and responds `0` regardless of state and challenge words. -/
example (k : ℕ → ℕ) (i : ℕ × schnorrGroups.Desc)
    (u v w : schnorrGroups.Carrier i.2) (sWord cWord : List Bool) :
    (schnorrGroups.chaumPedersenZeroProver k (fun _ _ => 0)).commit i
        (schnorrGroups.chaumPedersenEncoding.statement i (u, v, w)) =
      pure ((schnorrGroups.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i
        (fun _ => (0, 0)), []) ∧
    (schnorrGroups.chaumPedersenZeroProver k (fun _ _ => 0)).respond i sWord cWord =
      pure
        ((schnorrGroups.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0) := by
  refine ⟨?_, schnorrGroups.chaumPedersenZeroProver_respond_eq k (fun _ _ => 0) i sWord cWord⟩
  simpa only [neg_zero, zero_smul] using
    schnorrGroups.chaumPedersenZeroProver_commit_eq k (fun _ _ => 0) i u v w

private noncomputable def d23StmtMix (_ : ℕ) :
    PMF (schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then d23GoodTriple else d23BadTriple

/-- An extractor succeeds on `d23StmtMix` with probability at most `1 / 2`: the invalid triple
has mass `1 / 2` and no witness. -/
private lemma succProbability_extractionGame_d23StmtMix_le
    (E : (ℕ × schnorrGroups.Desc) × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability ((d23StmtMix n).bind fun y =>
        extractionGame schnorrGroups.chaumPedersenEncoding (fun i => schnorrGroups.encScalar i.2)
          (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w) E (n, d23) y) ≤
      1 / 2 := by
  have hbad : Game.succProbability
      (extractionGame schnorrGroups.chaumPedersenEncoding (fun i => schnorrGroups.encScalar i.2)
        (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w) E (n, d23)
        d23BadTriple) = 0 := by
    have hno (w : List Bool) : ¬ ∃ x : ZMod (schnorrGroups.order d23),
        schnorrGroups.encScalar d23 x = w ∧
          (x • schnorrGroups.generator d23 = d23BadTriple.2.1 ∧
            x • d23BadTriple.1 = d23BadTriple.2.2) :=
      fun ⟨x, _, hx⟩ => d23BadTriple_not_dh ⟨x, hx⟩
    simp only [extractionGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hno, decide_false,
      PMF.bind_const, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero]
  rw [d23StmtMix, PMF.bind_map, Game.succProbability_uniform]
  simp only [Function.comp_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hbad,
    add_zero, Fintype.card_bool, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Game.succProbability_le_one _) zero_le_two

/-- The conditional PoK transfer for Chaum–Pedersen over `d23` with every hypothesis discharged:
on `d23StmtMix`, with all provers and extractors admitted and the extractor bound `1 / 2` of
`succProbability_extractionGame_d23StmtMix_le`, every prover is accepted at security parameter `4`
with probability at most `1 / 11 + 2 * (1 / 2) ^ 4 + √(1 / 2)`, which is below `1`. -/
example (A : MaliciousProver (ℕ × schnorrGroups.Desc)) :
    Game.succProbability ((d23StmtMix 4).bind fun y =>
        acceptanceGame schnorrGroups.chaumPedersenProbFamily
          schnorrGroups.chaumPedersenEncoding A (4, d23) y
          (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23)))) ≤
        (1 / 11 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ 4 +
          ⟨√((1 / 2 : ℝ≥0) : ℝ), Real.sqrt_nonneg _⟩ ∧
      (1 / 11 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ 4 +
        ⟨√((1 / 2 : ℝ≥0) : ℝ), Real.sqrt_nonneg _⟩ < 1 := by
  refine ⟨?_, ?_⟩
  · have h := schnorrGroups.succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within
      (fun _ => d23) d23StmtMix (fun _ (_ : Unit) => ()) (WithinAcc := fun _ _ _ => True)
      (WithinExt := fun _ _ _ => True) (ε_ext := fun _ _ => 1 / 2) (fun _ _ _ _ => trivial)
      (fun n _ E _ => succProbability_extractionGame_d23StmtMix_le E n) 4 () A trivial
    simpa only [d23_order_eq, Nat.cast_ofNat] using h
  · have hs : √((1 : ℝ) / 2) < 69 / 88 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h4 : (2 : ℝ) * (1 / 2) ^ 4 = 1 / 8 := by norm_num
    rw [← NNReal.coe_lt_coe]
    change (1 / 11 + 2 * (1 / 2) ^ 4 + √((1 : ℝ) / 2) : ℝ) < 1
    rw [h4]
    linarith

end CslibFrontierTests.Crypto.ConcreteSigmaZK

end ConcreteSigmaZKSection

/-! ## ConcreteSigmaEfficient -/

section ConcreteSigmaEfficientSection

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

namespace CslibFrontierTests.Crypto.ConcreteSigmaEfficient

private def parityRel (_ : Unit) (x : Bool × Bool) (y : Bool) : Prop :=
  xor x.1 x.2 = y

def parityEnc :
    Encoding Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) where
  index := encUnit
  statement := fun _ => encBool
  commitment := fun _ => encBool
  challenge := fun _ => encBool
  response := fun _ => encProd encBool encBool

private def parityEncW : ∀ _ : Unit, (Bool × Bool) ↪ List Bool :=
  fun _ => encProd encBool encBool

noncomputable def paritySigma :
    ∀ _ : Unit, SigmaProtocol (Bool × Bool) Bool Bool Bool (Bool × Bool)
  | () =>
      { State := Bool × Bool
        commit := fun _ _ =>
          ProbComp.eval do
            let r₁ ← ProbComp.uniform Bool
            let r₂ ← ProbComp.uniform Bool
            pure (xor r₁ r₂, (r₁, r₂))
        respond := fun x _ s c => if c then (xor x.1 s.1, xor x.2 s.2) else s
        verify := fun y t c z => if c then xor z.1 z.2 == xor t y else xor z.1 z.2 == t }

private def x₀ : ∀ _ : Unit, Bool × Bool := fun _ => (true, false)
private def x₁ : ∀ _ : Unit, Bool × Bool := fun _ => (false, true)
def y₀ : ∀ _ : Unit, Bool := fun _ => true

private theorem rel_x₀ : parityRel () (x₀ ()) (y₀ ()) := rfl
private theorem rel_x₁ : parityRel () (x₁ ()) (y₀ ()) := rfl

private def parityVerWord (p : Unit × List Bool × List Bool × List Bool × List Bool) : Bool :=
  let y := p.2.1 == encBool true
  let t := p.2.2.1 == encBool true
  let c := p.2.2.2.1 == encBool true
  let zx := (p.2.2.2.2 == encProd encBool encBool (false, true)) ||
    (p.2.2.2.2 == encProd encBool encBool (true, false))
  if c then zx == xor t y else zx == t

private theorem computable_parityVerWord :
    ComputableInPolyTime parityVerWord
      (encProd parityEnc.index
        (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool := by
  let eval : Bool × Bool × Bool × Bool × Bool → Bool := fun q =>
    let zx := q.2.2.2.1 || q.2.2.2.2
    if q.2.2.1 then zx == xor q.2.1 q.1 else zx == q.2.1
  have hout : ComputableInPolyTime eval
      (encProd encBool (encProd encBool (encProd encBool (encProd encBool encBool)))) encBool :=
    ComputableInPolyTime.of_finite _
  have hprep : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool × List Bool × List Bool =>
        (p.2.1 == encBool true, p.2.2.1 == encBool true, p.2.2.2.1 == encBool true,
         p.2.2.2.2 == encProd encBool encBool (false, true),
         p.2.2.2.2 == encProd encBool encBool (true, false)))
      (encProd parityEnc.index
        (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encProd encBool (encProd encBool (encProd encBool (encProd encBool encBool)))) := by
    unfold parityEnc
    polytime
  exact hout.comp hprep

private theorem verifierRealizedBy_parityVerWord :
    VerifierRealizedBy paritySigma parityEnc parityVerWord := by
  intro i y t c z
  rcases i with ⟨⟩
  rcases z with ⟨z1, z2⟩
  cases y <;> cases t <;> cases c <;> cases z1 <;> cases z2 <;>
    simp [parityVerWord, parityEnc, paritySigma]

noncomputable def parityWordSim :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun input => do
    let z₁ ← ProbComp.uniform Bool
    let z₂ ← ProbComp.uniform Bool
    let y := input.2.1 == encBool true
    let c := input.2.2 == encBool true
    pure (encBool (if c then xor (xor z₁ z₂) y else xor z₁ z₂), encProd encBool encBool (z₁, z₂))

private noncomputable def paritySim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ y c => do
    let z₁ ← ProbComp.uniform Bool
    let z₂ ← ProbComp.uniform Bool
    pure (if c then xor (xor z₁ z₂) y else xor z₁ z₂, (z₁, z₂))

private theorem isPPTOn_parityWordSim :
    IsPPTOn (encSimulatorWordInput parityEnc.index)
      (encProd encBits encBits) parityWordSim := by
  let encodeOut : Bool × Bool × Bool × Bool → List Bool × List Bool := fun q =>
    (encBool (if q.2.1 then xor (xor q.2.2.1 q.2.2.2) q.1 else xor q.2.2.1 q.2.2.2),
     encProd encBool encBool (q.2.2.1, q.2.2.2))
  have hout : ComputableInPolyTime encodeOut
      (encProd encBool (encProd encBool (encProd encBool encBool)))
      (encProd encBits encBits) :=
    ComputableInPolyTime.of_finite _
  have hfn : IsPPTOn (encSimulatorWordInput parityEnc.index) (encProd encBits encBits)
      (fun input => do
        let z₁ ← ProbComp.uniform Bool
        let z₂ ← ProbComp.uniform Bool
        pure (encodeOut (input.2.1 == encBool true, input.2.2 == encBool true, z₁, z₂))) := by
    unfold parityEnc
    ppt
  exact hfn

private theorem wordSim_eval_eq :
    ∀ i y c,
      PMF.map (Prod.map (parityEnc.commitment i) (parityEnc.response i))
          (ProbComp.eval (paritySim i y c)) =
        ProbComp.eval (parityWordSim (i, parityEnc.statement i y, parityEnc.challenge i c)) := by
  intro i y c
  rcases i with ⟨⟩
  have hb : ∀ b : Bool, (encBool b == encBool true) = b := by decide
  simp only [paritySim, parityWordSim, parityEnc, hb, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map]

private theorem isPPT_paritySim : Simulator.IsPPT parityEnc paritySim :=
  Simulator.IsPPT.of_word isPPTOn_parityWordSim wordSim_eval_eq

private noncomputable def paritySimulate : ∀ _ : Unit, Bool → Bool → PMF (Bool × (Bool × Bool)) :=
  fun i y c => ProbComp.eval (paritySim i y c)

private theorem specialHVZK_paritySigma :
    ∀ i, (paritySigma i).SpecialHVZK (parityRel i) (paritySimulate i) := by
  intro i
  rcases i with ⟨⟩
  refine ⟨?_, ?_⟩
  · intro y c tz htz
    simp only [paritySimulate, paritySim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at htz
    rcases htz with ⟨z₁, -, z₂, -, rfl⟩
    cases y <;> cases c <;> cases z₁ <;> cases z₂ <;> simp [paritySigma, Accepts]
  · intro x y hxy c
    ext ⟨t, z⟩
    rcases x with ⟨x1, x2⟩
    rcases z with ⟨z1, z2⟩
    have hxy' : xor x1 x2 = y := hxy
    subst hxy'
    simp only [paritySimulate, paritySim, paritySigma, SigmaProtocol.transcript,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply, Function.comp_def,
      tsum_fintype, Fintype.sum_bool]
    cases c <;> cases t <;> cases x1 <;> cases x2 <;> cases z1 <;> cases z2 <;> norm_num

private theorem complete_paritySigma : ∀ i, (paritySigma i).Complete (parityRel i) :=
  fun i x y hxy c tz htz =>
    (specialHVZK_paritySigma i).accepts y c tz
      ((specialHVZK_paritySigma i).transcript_eq x y hxy c ▸ htz)

private theorem simulatorRealizedBy_paritySim :
    SimulatorRealizedBy paritySimulate paritySim (fun _ => 0) :=
  fun _ _ _ S => by simp [paritySimulate]

private theorem wordSimulatorRealizedBy_parityWordSim :
    WordSimulatorRealizedBy parityEnc paritySimulate parityWordSim (fun _ => 0) :=
  fun i y c S => by simp [← wordSim_eval_eq i y c, paritySimulate]

-- Concrete word-level transcript indistinguishability covering the `7`-bit framed transcript word.
example :
    Game.IndistinguishableWithin
      (wordTranscriptRealGame paritySigma parityEnc () (x₀ ()) (y₀ ()) false)
      (wordTranscriptSimGame parityWordSim parityEnc () (y₀ ()) false)
      (Game.WithinUnboundedControlTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) :=
  wordTranscript_indistinguishableWithin (specialHVZK_paritySigma ())
    wordSimulatorRealizedBy_parityWordSim rel_x₀ false
    (Game.WithinUnboundedControlTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) (fun _ _ => le_rfl)

example :
    ∃ program : Unit × List Bool × List Bool → ProbComp (List Bool × List Bool),
      IsPPTOn (encSimulatorWordInput parityEnc.index) (encProd encBits encBits) program ∧
      Game.IndistinguishableWithin
        (wordTranscriptRealGame paritySigma parityEnc () (x₀ ()) (y₀ ()) false)
        (wordTranscriptSimGame program parityEnc () (y₀ ()) false)
        (Game.WithinUnboundedControlTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) := by
  obtain ⟨program, hprog, hwithin⟩ := wordTranscript_indistinguishableWithin_of_simulator
    (specialHVZK_paritySigma ()) isPPT_paritySim simulatorRealizedBy_paritySim
  exact ⟨program, hprog, hwithin rel_x₀ false
    (Game.WithinUnboundedControlTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) (fun _ _ => le_rfl)⟩

-- Local concrete halting-step predicate over `(r.1, r.2)` input-length time envelopes for
-- statistical CHVZK recovery testing (`paritySigma` has `δ = 0`).
private def parityCHVZKStepWithin {τ : Type} (encτ : τ ↪ List Bool) (_ : ℕ)
    (r : (ℕ → ℕ) × (ℕ → ℕ))
    (A : CHVZKAdversary Unit (fun _ => Bool × Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) τ) : Prop :=
  ComputesInTimeOn (encProd encUnary parityEnc.index)
    (encProd (encSilentOption (encProd encBits encBits)) encτ)
    (fun p => r.1 (encProd encUnary parityEnc.index p).length)
    (fun ⟨n, i⟩ => (Prod.map (Option.map (Prod.map (parityEncW i) (parityEnc.statement i))) id) <$>
      (A n i).choose ()) ∧
  ComputesInTimeOn (encCHVZKGuessInput parityEnc encτ) encBool
    (fun g => r.2 (encCHVZKGuessInput parityEnc encτ g).length)
    (fun g => (A g.secParam g.index).guess g.state (g.commitment, g.challenge, g.response))

example :
    Game.IndistinguishableWithin
      (chvzkRealGame paritySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
      (chvzkSimGame parityRel (fun _ => PMF.pure ()) paritySim (σ := Unit))
      (parityCHVZKStepWithin encUnit) (fun _ _ => 0) :=
  chvzk_indistinguishableWithin specialHVZK_paritySigma simulatorRealizedBy_paritySim
    (parityCHVZKStepWithin encUnit) (fun _ _ => 0) (fun _ _ _ _ => le_rfl)

example :
    ComputationalSpecialHVZK paritySigma parityRel parityEnc parityEncW (fun _ => PMF.pure ())
      paritySim (fun _ => 0) := by
  refine chvzk_computationalSpecialHVZK_of_indistinguishableWithin isPPT_paritySim
    (simulatorRealizedBy_paritySim.one_sub_le_accepts specialHVZK_paritySigma)
    parityCHVZKStepWithin
    (fun s => ∃ rc rg, s = (fun _ => (rc, rg)) ∧ PolyBounded id rc ∧ PolyBounded id rg)
    (fun _ _ => 0)
    (fun encτ => chvzk_indistinguishableWithin specialHVZK_paritySigma
      simulatorRealizedBy_paritySim (parityCHVZKStepWithin encτ) (fun _ _ => 0)
      (fun _ _ _ _ => le_rfl))
    ?_
    (fun _ _ => Cslib.Crypto.negligible_zero)
  intro τ encτ A hA
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  let rc : ℕ → ℕ := fun m => cc * (m + 1) ^ dc
  let rg : ℕ → ℕ := fun m => cg * (m + 1) ^ dg
  have hrc : PolyBounded id rc := PolyBounded.of_forall_le cc dc fun _ => le_rfl
  have hrg : PolyBounded id rg := PolyBounded.of_forall_le cg dg fun _ => le_rfl
  exact ⟨fun _ => (rc, rg), ⟨rc, rg, rfl, hrc, hrg⟩,
    fun _ => ⟨hcompC.mono hlec, hcompG.mono hleg⟩⟩

-- Exercise `EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin` feeding straight into
-- `chvzk_computationalSpecialHVZK_of_indistinguishableWithin` (witnessing uniform `sim` across
-- all state types `τ`).
example :
    ∃ sim : Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool),
      ComputationalSpecialHVZK paritySigma parityRel parityEnc parityEncW (fun _ => PMF.pure ())
        sim (fun _ => 0) := by
  have heff : EfficientSpecialHVZK paritySigma parityRel parityEnc paritySimulate (fun _ => 0) :=
    ⟨specialHVZK_paritySigma, paritySim, isPPT_paritySim, simulatorRealizedBy_paritySim⟩
  obtain ⟨sim, hppt, hacc, hbound⟩ := heff.exists_chvzk_indistinguishableWithin
    (Resource := (ℕ → ℕ) × (ℕ → ℕ))
  refine ⟨sim, chvzk_computationalSpecialHVZK_of_indistinguishableWithin hppt hacc
    parityCHVZKStepWithin
    (fun s => ∃ rc rg, s = (fun _ => (rc, rg)) ∧ PolyBounded id rc ∧ PolyBounded id rg)
    (fun _ _ => 0)
    (fun encτ => hbound (fun _ => PMF.pure ()) (parityCHVZKStepWithin encτ) (fun _ _ => 0)
      (fun _ _ _ _ => le_rfl))
    ?_
    (fun _ _ => Cslib.Crypto.negligible_zero)⟩
  intro τ encτ A hA
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  let rc : ℕ → ℕ := fun m => cc * (m + 1) ^ dc
  let rg : ℕ → ℕ := fun m => cg * (m + 1) ^ dg
  exact ⟨fun _ => (rc, rg), ⟨rc, rg, rfl, PolyBounded.of_forall_le cc dc fun _ => le_rfl,
    PolyBounded.of_forall_le cg dg fun _ => le_rfl⟩,
    fun _ => ⟨hcompC.mono hlec, hcompG.mono hleg⟩⟩

noncomputable def paritySampleChallenge : Unit → ProbComp Bool :=
  fun _ => ProbComp.uniform Bool

private noncomputable def parityConstChallenge : Unit → ProbComp Bool :=
  fun _ => pure true

private theorem isPPT_parityGuessingProver :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) := by
  refine isPPT_wordGuessingProver ?_ isPPTOn_parityWordSim
  unfold paritySampleChallenge parityEnc
  ppt

private theorem isPPT_parityConstGuessingProver :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc parityConstChallenge parityWordSim) := by
  refine isPPT_wordGuessingProver ?_ isPPTOn_parityWordSim
  unfold parityConstChallenge parityEnc
  have hpure : ComputableInPolyTime (fun _ : Unit => encBool true) encUnit encBits :=
    ComputableInPolyTime.const _
  ppt

private theorem paritySimulate_accepts_unique :
    ∀ c₀ : Bool, ∀ tz ∈ (paritySimulate () (y₀ ()) c₀).support,
      ∀ c : Bool, (paritySigma ()).Accepts (y₀ ()) tz.1 c tz.2 ↔ c = c₀ := by
  intro c₀ ⟨t, z⟩ htz c
  simp only [paritySimulate, paritySim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at htz
  rcases htz with ⟨z₁, -, z₂, -, htz⟩
  cases htz
  cases c₀ <;> cases c <;> cases z₁ <;> cases z₂ <;> simp [paritySigma, Accepts, y₀]

theorem parity_wordAcceptanceGame_eq (n : ℕ) :
    Game.succProbability
      (wordAcceptanceGame paritySigma parityEnc () (y₀ ())
        (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) n) = 1 / 2 := by
  have h := wordAcceptanceGame_wordGuessingProver_eq_inv_card
    (P := paritySigma) (enc := parityEnc) (simulate := paritySimulate)
    (sampleChallenge := paritySampleChallenge) (wordSim := parityWordSim)
    (i := ()) (y := y₀ ())
    (fun c₀ _ => (wordSim_eval_eq () (y₀ ()) c₀).symm)
    (fun c₀ _ => paritySimulate_accepts_unique c₀) n
  simpa [Fintype.card_bool] using h

/-- Exact `1 / 2` acceptance sharpness and strict PPT certification for the parity
word-guessing prover on `paritySigma` and `parityEnc`. -/
theorem parity_wordGuessing_sharpness_witness :
    MaliciousProver.IsPPT parityEnc.index
        (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) ∧
      ∀ n, Game.succProbability
        (wordAcceptanceGame paritySigma parityEnc () (y₀ ())
          (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) n) =
          1 / 2 :=
  ⟨isPPT_parityGuessingProver, parity_wordAcceptanceGame_eq⟩

-- Exact `1 / 2` sharpness and PPT certification also hold for a deterministic challenge sampler.
example (n : ℕ) :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc parityConstChallenge parityWordSim) ∧
    Game.succProbability
      (wordAcceptanceGame paritySigma parityEnc () (y₀ ())
        (wordGuessingProver parityEnc parityConstChallenge parityWordSim) n) = 1 / 2 := by
  have h := wordAcceptanceGame_wordGuessingProver_eq_inv_card
    (P := paritySigma) (enc := parityEnc) (simulate := paritySimulate)
    (sampleChallenge := parityConstChallenge) (wordSim := parityWordSim)
    (i := ()) (y := y₀ ())
    (fun c₀ _ => (wordSim_eval_eq () (y₀ ()) c₀).symm)
    (fun c₀ _ => paritySimulate_accepts_unique c₀) n
  exact ⟨isPPT_parityConstGuessingProver, by simpa [Fintype.card_bool] using h⟩

private def parityProverTimeWithin (_ : ℕ) (t : ℕ) (A : MaliciousProver Unit) : Prop :=
  (∃ Tc, (∀ p : Unit × List Bool, (encProd parityEnc.index encBits p).length ≤ 2 → Tc p ≤ t) ∧
    ComputesInTimeOn (encProd parityEnc.index encBits) (encProd encBits encBits) Tc
      fun (i, y) => A.commit i y) ∧
  (∃ Tr, (∀ p : Unit × List Bool × List Bool,
      (encProd parityEnc.index (encProd encBits encBits) p).length ≤ 11 → Tr p ≤ t) ∧
    ComputesInTimeOn (encProd parityEnc.index (encProd encBits encBits)) encBits Tr
      fun (i, s, c) => A.respond i s c)

private theorem exists_parityProverTimeWithin_zero :
    ∃ t : ℕ, parityProverTimeWithin 0 t
      (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) := by
  obtain ⟨Tc, hTc, hcompC⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPT_parityGuessingProver.commit
  obtain ⟨Tr, hTr, hcompR⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPT_parityGuessingProver.respond
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cr, dr, hler⟩ := hTr.exists_le
  refine ⟨max (cc * (2 + 1) ^ dc) (cr * (11 + 1) ^ dr),
    ⟨Tc, fun p hp => (hlec p).trans ((Nat.mul_le_mul_left cc
        (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) dc)).trans (le_max_left _ _)), hcompC⟩,
    ⟨Tr, fun p hp => (hler p).trans ((Nat.mul_le_mul_left cr
        (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) dr)).trans (le_max_right _ _)), hcompR⟩⟩

example :
    ¬ Game.SuccWithin (wordAcceptanceGame paritySigma parityEnc () (y₀ ()))
        parityProverTimeWithin (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨t, ht⟩ := exists_parityProverTimeWithin_zero
  exact not_wordAcceptanceGame_succWithin_lt_one_sub_div_card (y₀ ())
    (fun c _ tz htz => (specialHVZK_paritySigma ()).accepts (y₀ ()) c tz htz)
    wordSimulatorRealizedBy_parityWordSim (errBound := 0) le_rfl
    (ε := fun _ _ => (1 / 4 : ℝ≥0)) (κ := 0) (r := t) ht
    (by norm_num [Fintype.card_bool])

private def parityImpWithin (_ : ℕ) (sim : ∀ _ : Unit, Bool → Bool → PMF (Bool × (Bool × Bool)))
    (A : ℕ → (i : Unit) → Impersonator Bool Bool Bool (Bool × Bool)) : Prop :=
  A = familyGuessingImpersonator sim

example :
    ¬ Game.SuccWithin
        (impersonationDirectGame paritySigma (fun _ => PMF.pure (x₀ (), y₀ ()))
          (fun _ => PMF.pure ()))
        parityImpWithin (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_impersonationDirectGame_succWithin_lt_inv_card
    (fun _ => PMF.pure (x₀ (), y₀ ())) (fun _ => PMF.pure ())
    (fun _ _ y c tz htz => (specialHVZK_paritySigma ()).accepts y c tz htz)
    (M := 2) (κ := 0) (r := paritySimulate)
    (fun _ _ => by simp)
    rfl
    (by norm_num)

private noncomputable def leakParitySigma :
    ∀ _ : Unit, SigmaProtocol (Bool × Bool) Bool Bool Bool (Bool × Bool)
  | () =>
      { State := Unit
        commit := fun x _ => PMF.pure (x.1, ())
        respond := fun x _ _ _ => x
        verify := fun y t _ z => (t == z.1) && (xor z.1 z.2 == y) }

private def leakPredWord : Unit × List Bool × List Bool × List Bool → Bool
  | (_, tW, _, _) => tW == encBool true

private def parityVerConvPred : Unit × List Bool × List Bool × List Bool → Bool
  | (i, tW, cW, zW) => parityVerWord (i, parityEnc.statement i (y₀ i), tW, cW, zW)

private theorem computable_leakPredWord :
    ComputableInPolyTime leakPredWord
      (encProd parityEnc.index (encProd encBits (encProd encBits encBits)))
      encBool := by
  unfold leakPredWord parityEnc
  polytime

private theorem computable_parityVerConvPred :
    ComputableInPolyTime parityVerConvPred
      (encProd parityEnc.index (encProd encBits (encProd encBits encBits)))
      encBool := by
  have hc := computable_parityVerWord
  unfold parityEnc at hc
  have hprep : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool × List Bool =>
        (p.1, parityEnc.statement p.1 (y₀ p.1), p.2.1, p.2.2.1, p.2.2.2))
      (encProd encUnit (encProd encBits (encProd encBits encBits)))
      (encProd encUnit (encProd encBits (encProd encBits (encProd encBits encBits)))) := by
    unfold parityEnc y₀
    polytime
  exact hc.comp hprep

private theorem computable_x₀_word :
    ComputableInPolyTime (fun i : Unit => parityEncW i (x₀ i))
      parityEnc.index encBits :=
  ComputableInPolyTime.const (encProd encBool encBool (true, false))

private theorem computable_x₁_word :
    ComputableInPolyTime (fun i : Unit => parityEncW i (x₁ i))
      parityEnc.index encBits :=
  ComputableInPolyTime.const (encProd encBool encBool (false, true))

private theorem computable_y₀_word :
    ComputableInPolyTime (fun i : Unit => parityEnc.statement i (y₀ i))
      parityEnc.index encBits :=
  ComputableInPolyTime.const (encBool true)

private noncomputable def falseSimWord :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun _ => pure (encBool false, encProd encBool encBool (false, true))

example :
    ¬ Game.IndistinguishableWithin
        (wordTranscriptRealGame leakParitySigma parityEnc () (x₀ ()) (y₀ ()) false)
        (wordTranscriptSimGame falseSimWord parityEnc () (y₀ ()) false)
        (Game.WithinUnboundedControlTimeUpTo encBool (fun _ => 7))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hreal :
      (leakParitySigma ()).transcript (x₀ ()) (y₀ ()) false = PMF.pure (true, (true, false)) := by
    simp [leakParitySigma, SigmaProtocol.transcript, x₀]
  have hsim : (parityEnc.commitment () true, parityEnc.response () (true, false)) ∉
      (ProbComp.eval (falseSimWord ((), parityEnc.statement () (y₀ ()),
        parityEnc.challenge () false))).support := by
    intro hmem
    simp [falseSimWord, parityEnc] at hmem
  have hppt : IsPPT encBool (fun _ w => pure (decide (w =
      encProd encBits encBits
        (parityEnc.commitment () true, parityEnc.response () (true, false))))) := by
    ppt
  obtain ⟨T, hT, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hppt
  obtain ⟨c, d, hle⟩ := hT.exists_le
  exact not_wordTranscript_indistinguishableWithin_of_eq hreal hsim
    (Within := Game.WithinUnboundedControlTimeUpTo encBool (fun _ => 7))
    (κ := 0) (r := c * (0 + 7 + 1) ^ d)
    ⟨T, fun m hm => (hle (0, m)).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hm 0) 1) d)), hcomp⟩
    (by norm_num)

private def parityCHVZKTimeWithin (n t : ℕ)
    (A : CHVZKAdversary Unit (fun _ => Bool × Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) Unit) : Prop :=
  (∃ Tc, (∀ p : ℕ × Unit, p.1 = n → Tc p ≤ t) ∧
    ComputesInTimeOn (encProd encUnary parityEnc.index)
      (encProd (encSilentOption (encProd encBits encBits)) encUnit) Tc (fun ⟨n', i⟩ =>
        (Prod.map (Option.map (Prod.map (parityEncW i) (parityEnc.statement i))) id) <$>
          (A n' i).choose ())) ∧
  (∃ Tg, (∀ g : CHVZKGuessInput Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) Unit,
      (encCHVZKGuessInput parityEnc encUnit g).length ≤ 2 * n + 13 → Tg g ≤ t) ∧
    ComputesInTimeOn (encCHVZKGuessInput parityEnc encUnit) encBool Tg
      fun g => (A g.secParam g.index).guess g.state (g.commitment, g.challenge, g.response))

private theorem exists_parityCHVZKTimeWithin_zero
    {A : CHVZKAdversary Unit (fun _ => Bool × Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) Unit}
    (hA : CHVZKAdversary.IsPPT parityEnc parityEncW encUnit A) :
    ∃ t, parityCHVZKTimeWithin 0 t A := by
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  refine ⟨max (cc * (1 + 1) ^ dc) (cg * (13 + 1) ^ dg),
    ⟨Tc, fun ⟨n', i⟩ hn => ?_, hcompC⟩, ⟨Tg, fun g hg => ?_, hcompG⟩⟩
  · subst hn
    have hlen : (encProd encUnary parityEnc.index (0, i)).length = 1 := by
      rcases i with ⟨⟩
      simp [parityEnc]
    exact (hlec (0, i)).trans ((Nat.mul_le_mul_left cc
      (Nat.pow_le_pow_left (by omega) dc)).trans (le_max_left _ _))
  · exact (hleg g).trans ((Nat.mul_le_mul_left cg
      (Nat.pow_le_pow_left (by omega) dg)).trans (le_max_right _ _))

private noncomputable def badRejectSim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ y c => pure (!(if c then y else false), (false, false))

example :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame paritySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) badRejectSim (σ := Unit))
        parityCHVZKTimeWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨t, ht⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₀_word computable_y₀_word
      computable_parityVerConvPred)
  refine not_chvzk_indistinguishableWithin_of_rejecting_sim verifierRealizedBy_parityVerWord
    (fun _ _ => complete_paritySigma ()) (fun _ _ => rel_x₀) ?_ (κ := 0) (r := t) ht
    (by norm_num)
  intro _ _ c tz htz
  simp only [badRejectSim, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at htz
  cases htz
  cases c <;> simp [paritySigma, Accepts, y₀]

private theorem leakParity_conv_mem {x : Bool × Bool} {y : Bool}
    {conv : Bool × Bool × (Bool × Bool)}
    (hconv : conv ∈ ((leakParitySigma ()).conversation x y).support) :
    conv.1 = x.1 ∧ conv.2.2 = x := by
  rw [SigmaProtocol.conversation] at hconv
  obtain ⟨ts, hts, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hconv
  obtain ⟨c, -, hpure⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrest
  simp only [pure, PMF.mem_support_pure_iff] at hpure
  subst hpure
  simp only [leakParitySigma, PMF.support_pure] at hts
  cases hts
  exact ⟨rfl, rfl⟩

example
    (sim : Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool)) :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame leakParitySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) sim (σ := Unit))
        parityCHVZKTimeWithin (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨t₀, ht₀⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₀_word computable_y₀_word computable_leakPredWord)
  obtain ⟨t₁, ht₁⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₁_word computable_y₀_word computable_leakPredWord)
  let t := max t₀ t₁
  have hmono : ∀ {A t'}, parityCHVZKTimeWithin 0 t' A → t' ≤ t → parityCHVZKTimeWithin 0 t A := by
    rintro A t' ⟨⟨Tc, hTc, hcompC⟩, ⟨Tg, hTg, hcompG⟩⟩ hle
    exact ⟨⟨Tc, fun p hp => (hTc p hp).trans hle, hcompC⟩,
      ⟨Tg, fun g hg => (hTg g hg).trans hle, hcompG⟩⟩
  refine not_chvzk_indistinguishableWithin_of_witnessLeak (fun _ _ => rel_x₀) (fun _ _ => rel_x₁)
    ?_ ?_ sim (κ := 0) (r := t) (hmono ht₀ (le_max_left _ _)) (hmono ht₁ (le_max_right _ _))
    (by norm_num)
  · intro _ _ t' c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₀] using h1
  · intro _ _ t' c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₁] using h1

private noncomputable def falseWitnessSim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ _ _ => pure (false, (false, true))

example :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame leakParitySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) falseWitnessSim (σ := Unit))
        parityCHVZKTimeWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨t, ht⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₀_word computable_y₀_word computable_leakPredWord)
  refine not_chvzk_indistinguishableWithin_of_conversationPred (fun _ _ => rel_x₀) ?_
    (sim := falseWitnessSim) ?_ (κ := 0) (r := t) ht (by norm_num)
  · intro _ _ t' c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₀] using h1
  · intro _ _ c tz htz
    simp only [falseWitnessSim, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at htz
    cases htz
    simp [leakPredWord, parityEnc]

end CslibFrontierTests.Crypto.ConcreteSigmaEfficient

end ConcreteSigmaEfficientSection

/-! ## ConcreteLyubashevsky -/

section ConcreteLyubashevskySection

namespace CslibFrontierTests.Crypto.ConcreteLyubashevsky

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open scoped ENNReal NNReal _root_.Matrix

/-- Concrete `2`-query continuation making two random-oracle queries against the simulated signing
result. -/
private def testSignCont (A : Matrix (Fin 1) (Fin 2) (ZMod 43)) (_ : Unit)
    (sig : Option ((Fin 1 → ZMod 43) × (Fin 2 → ℤ))) :
    OracleComp (fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3) Bool := do
  let w := match sig with | some (w, _) => w | none => fun _ => 0
  let c₁ ← OracleComp.query (spec := fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3) ((), w)
  let c₂ ← OracleComp.query (spec := fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3)
    ((), A *ᵥ fun _ => 1)
  return decide (c₁ 0 && c₂ 0)

/-- Concrete `K = 1` visible ROM simulation `Game.IndistinguishableWithin` instantiation at
`(n, m, k, q, η, γ, β) = (1, 2, 3, 43, 1, 20, 3)` witnessed by the explicit `2`-query continuation
`testSignCont` (zero uninstantiated hypotheses, concrete advantage ≤ 1 / 5 < 1). -/
private theorem lyub_simulation_indistinguishable_one :
    WithinLyubashevskyContQueries 1 2 3 43 (fun _ => PMF.pure ()) 0 2 testSignCont ∧
    Game.advantage
      (lyubashevskySignAttemptsProgGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ => 0)
        (fun _ _ => 0) (fun _ => ()) (fun _ => []) testSignCont 0)
      (lyubashevskySignAttemptsSimGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ _ => 0)
        (fun _ => ()) (fun _ => []) testSignCont 0) ≤ (1 / 5 : ℝ≥0) := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hvalid : ∀ (A : Matrix (Fin 1) (Fin 2) (ZMod 43)) (h : Unit),
      h ∈ (PMF.pure ()).support → lyubashevskyRelation (k := 3) 1 0 (A, 0) := by
    intro A _ _
    simp [lyubashevskyRelation]
  have hcont : WithinLyubashevskyContQueries 1 2 3 43 (fun _ => PMF.pure ()) 0 2 testSignCont := by
    intro A _ sig _
    unfold testSignCont
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hadv := indistinguishableWithin_lyubashevskySignAttempts_le_one 1 2 3 43 1 20 3 1
    (by decide) (by decide) (by decide) le_rfl (fun _ => PMF.pure ()) (fun _ => 0)
    (fun _ _ => 0) hvalid (fun _ => ()) (fun _ => []) 0 2 testSignCont hcont
  have hsqrt : Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) < 7 / 41 := by
    have h43 : Real.sqrt (43 : ℝ) < 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [pow_one, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith
  have hadv' :
      Game.advantage
        (lyubashevskySignAttemptsProgGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ => 0)
          (fun _ _ => 0) (fun _ => ()) (fun _ => []) testSignCont 0)
        (lyubashevskySignAttemptsSimGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ _ => 0)
          (fun _ => ()) (fun _ => []) testSignCont 0) ≤
        ((2 : ℝ≥0∞) / 43 +
          ENNReal.ofReal
            (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2)).toNNReal := by
    simpa [Finset.sum_range_one, ENNReal.add_sub_cancel_right ENNReal.one_ne_top] using hadv
  refine ⟨hcont, hadv'.trans (NNReal.coe_le_coe.mp ?_)⟩
  have hreal :
      (((2 : ℝ≥0∞) / 43 +
          ENNReal.ofReal
            (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2)).toNNReal : ℝ) =
        2 / 43 + Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2 := by
    change ((2 : ℝ≥0∞) / 43 +
        ENNReal.ofReal
          (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2)).toReal = _
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity)]
  rw [hreal]
  push_cast
  linarith [hsqrt]

end CslibFrontierTests.Crypto.ConcreteLyubashevsky

end ConcreteLyubashevskySection

/-! ## ConcreteLinearSigma -/

section ConcreteLinearSigmaSection

namespace CslibFrontierTests.Crypto.ConcreteLinearSigma

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability
open scoped ENNReal NNReal

private noncomputable def linSetup : ℕ → PMF schnorrGroups.Desc :=
  fun _ => PMF.pure ConcreteSigmaZK.d23

private noncomputable def cpLinMap (j : ℕ × schnorrGroups.Desc)
    (s : schnorrGroups.Carrier j.2 × schnorrGroups.Carrier j.2 × schnorrGroups.Carrier j.2) :
    ZMod (schnorrGroups.order j.2) →ₗ[ZMod (schnorrGroups.order j.2)]
      schnorrGroups.Carrier j.2 × schnorrGroups.Carrier j.2 :=
  (LinearMap.toSpanSingleton (ZMod (schnorrGroups.order j.2)) (schnorrGroups.Carrier j.2)
      (schnorrGroups.generator j.2)).prod
    (LinearMap.toSpanSingleton (ZMod (schnorrGroups.order j.2)) (schnorrGroups.Carrier j.2) s.1)

private noncomputable def cpBadTriple (d : schnorrGroups.Desc) :
    schnorrGroups.Carrier d × schnorrGroups.Carrier d × schnorrGroups.Carrier d :=
  ((2 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d,
   (3 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d,
   (1 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d)

private lemma cpBadTriple_d23 :
    cpBadTriple ConcreteSigmaZK.d23 = ConcreteSigmaZK.d23BadTriple :=
  rfl

private lemma cpLinMap_target_ne_zero :
    (ConcreteSigmaZK.d23BadTriple.2 :
      schnorrGroups.Carrier ConcreteSigmaZK.d23 ×
        schnorrGroups.Carrier ConcreteSigmaZK.d23) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod (schnorrGroups.order ConcreteSigmaZK.d23)) •
      schnorrGroups.generator ConcreteSigmaZK.d23 = 0 := by
    simpa [ConcreteSigmaZK.d23BadTriple] using congrArg Prod.snd h
  exact (schnorrGroups.generator_ne_zero ConcreteSigmaZK.d23) (by simpa using h1)

/-- Concrete Attack Game 20.4 SHVZK transfers (`chvzkRealGame` vs `chvzkSimGame`) for `k`-fold
parallel-repeated (`k = 2`) and `AND`-composed fair-coin `linearProbFamily` on `schnorrGroups` at
`ConcreteSigmaZK.d23`, plus concrete `< 1` non-vacuity at `n = 4`. -/
example {σ : Type}
    (Within₂ : ℕ → Unit →
      CHVZKAdversary (ℕ × schnorrGroups.Desc) (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => schnorrGroups.Carrier i.2)
        (fun i => Fin 2 → schnorrGroups.Carrier i.2)
        (fun i => Fin 2 → ZMod (schnorrGroups.order i.2))
        (fun i => Fin 2 → ZMod (schnorrGroups.order i.2)) σ → Prop)
    (Within₃ : ℕ → Unit →
      CHVZKAdversary (ℕ × schnorrGroups.Desc)
        (fun i => ZMod (schnorrGroups.order i.2) × ZMod (schnorrGroups.order i.2))
        (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => ZMod (schnorrGroups.order i.2) × ZMod (schnorrGroups.order i.2)) σ → Prop) :
    Game.IndistinguishableWithin
        (chvzkRealGame
          (fun i => (schnorrGroups.schnorrProbFamily i).parallelRepetition 2)
          (fun (i : ℕ × schnorrGroups.Desc) x y => x • schnorrGroups.generator i.2 = y)
          (fun n => (linSetup n).map (n, ·)))
        (chvzkSimGame
          (fun (i : ℕ × schnorrGroups.Desc) x y => x • schnorrGroups.generator i.2 = y)
          (fun n => (linSetup n).map (n, ·))
          (parallelSimulator schnorrGroups.schnorrSimulator fun _ => 2))
        Within₂ (fun n _ => (2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame
          (fun i =>
            (schnorrGroups.schnorrProbFamily i).andProof (schnorrGroups.schnorrProbFamily i))
          (fun (i : ℕ × schnorrGroups.Desc) x y => x.1 • schnorrGroups.generator i.2 = y.1 ∧
            x.2 • schnorrGroups.generator i.2 = y.2)
          (fun n => (linSetup n).map (n, ·)))
        (chvzkSimGame
          (fun (i : ℕ × schnorrGroups.Desc) x y => x.1 • schnorrGroups.generator i.2 = y.1 ∧
            x.2 • schnorrGroups.generator i.2 = y.2)
          (fun n => (linSetup n).map (n, ·))
          (andSimulator schnorrGroups.schnorrSimulator schnorrGroups.schnorrSimulator))
        Within₃
        (fun n _ => 2 * (1 / 2 : ℝ≥0) ^ n + ((1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ n)) ∧
      ((2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 4 + (2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 4 < 1) := by
  have hS : ∀ (i : ℕ × schnorrGroups.Desc),
      (linear (fun _ => LinearMap.toSpanSingleton (ZMod (schnorrGroups.order i.2))
        (schnorrGroups.Carrier i.2) (schnorrGroups.generator i.2))
        id (Function.Embedding.refl _)).SpecialHVZK
        (fun x y => x • schnorrGroups.generator i.2 = y)
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod (schnorrGroups.order i.2))
          (schnorrGroups.Carrier i.2) (schnorrGroups.generator i.2))
          id (Function.Embedding.refl _)) :=
    fun _ => schnorrGroups.efficientSpecialHVZK_schnorr_ideal.specialHVZK _
  have hδ : ∀ n (_ : Unit), ∀ d ∈ (linSetup n).support,
      ((1 / 2 ^ (n, d).1 : ℝ≥0∞)) ≤ (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro n _ d _
    simp
  refine ⟨?_, ?_, by norm_num⟩
  · exact schnorrGroups.indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition
      linSetup (fun _ => 2) (fun _ => 2) hS schnorrGroups.simulatorRealizedBy_schnorrSimulator
      (fun _ _ _ => le_rfl) hδ
  · exact schnorrGroups.indistinguishableWithin_chvzkGame_linearProbFamily_andProof
      linSetup hS hS schnorrGroups.simulatorRealizedBy_schnorrSimulator
      schnorrGroups.simulatorRealizedBy_schnorrSimulator hδ hδ

/-- Concrete zero-response challenge-guessing `soundGame` equality, `(1 / 11) ^ 2` parallel
`acceptanceGame` lower bound, and `Game.SuccWithin.not_of_lt` refutations for
`linearProbFamily` on `(p, q, g) = (23, 11, 2)` (`ConcreteSigmaZK.d23BadTriple`). -/
example :
    Game.succProbability
      ((schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
        (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)).soundGame
        ConcreteSigmaZK.d23BadTriple
        ((schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
          (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)).interactiveFixedProver
          (-((1 : ZMod (schnorrGroups.order (0, ConcreteSigmaZK.d23).2)) •
            ConcreteSigmaZK.d23BadTriple.2)) 0) 0) =
      (11 : ℝ≥0)⁻¹ ∧
    ¬ Game.SuccWithin
        (fun A n => (schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
          (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)).soundGame
          ConcreteSigmaZK.d23BadTriple A n)
        (fun _ (_ : Unit) A => A =
          (schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
            (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)).interactiveFixedProver
            (-((1 : ZMod (schnorrGroups.order (0, ConcreteSigmaZK.d23).2)) •
              ConcreteSigmaZK.d23BadTriple.2)) 0)
        (fun _ _ => (12 : ℝ≥0)⁻¹) ∧
    ((11 : ℝ≥0)⁻¹) ^ 2 ≤
      Game.succProbability
        (acceptanceGame
          (fun i => (schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
            (fun _ => Function.Embedding.refl _) i).parallelRepetition 2)
          (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
          (constantProver (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
            (fun (i : ℕ × schnorrGroups.Desc) _ =>
              -((1 : ZMod (schnorrGroups.order i.2)) • (cpBadTriple i.2).2))
            (fun _ _ => 0))
          (0, ConcreteSigmaZK.d23) ConcreteSigmaZK.d23BadTriple (PMF.uniformOfFintype _)) ∧
    ¬ Game.SuccWithin
        (fun A n => acceptanceGame
          (fun i => (schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
            (fun _ => Function.Embedding.refl _) i).parallelRepetition 2)
          (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2) A
          (n, ConcreteSigmaZK.d23) ConcreteSigmaZK.d23BadTriple (PMF.uniformOfFintype _))
        (fun _ (_ : Unit) A => A =
          constantProver (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
            (fun (i : ℕ × schnorrGroups.Desc) _ =>
              -((1 : ZMod (schnorrGroups.order i.2)) • (cpBadTriple i.2).2))
            (fun _ _ => 0))
        (fun _ _ => (122 : ℝ≥0)⁻¹) := by
  have hcard : Fintype.card (ZMod (schnorrGroups.order (0, ConcreteSigmaZK.d23).2)) = 11 := by
    rw [ZMod.card, ConcreteSigmaZK.d23_order_eq]
  have hsound_eq :
      Game.succProbability
        ((schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
          (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)).soundGame
          ConcreteSigmaZK.d23BadTriple
          ((schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
            (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)).interactiveFixedProver
            (-((1 : ZMod (schnorrGroups.order (0, ConcreteSigmaZK.d23).2)) •
              ConcreteSigmaZK.d23BadTriple.2)) 0) 0) =
        (11 : ℝ≥0)⁻¹ := by
    simpa only [hcard, Nat.cast_ofNat, Function.Embedding.refl_apply] using
      schnorrGroups.succProbability_soundGame_linearProbFamily_zeroGuess cpLinMap
        (fun _ => Prod.snd) (fun _ => Function.Embedding.refl _) (0, ConcreteSigmaZK.d23)
        cpLinMap_target_ne_zero 1 0
  have hpar_le :
      ((11 : ℝ≥0)⁻¹) ^ 2 ≤
        Game.succProbability
          (acceptanceGame
            (fun i => (schnorrGroups.linearProbFamily cpLinMap (fun _ => Prod.snd)
              (fun _ => Function.Embedding.refl _) i).parallelRepetition 2)
            (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
            (constantProver (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
              (fun (i : ℕ × schnorrGroups.Desc) _ =>
                -((1 : ZMod (schnorrGroups.order i.2)) • (cpBadTriple i.2).2))
              (fun _ _ => 0))
            (0, ConcreteSigmaZK.d23) ConcreteSigmaZK.d23BadTriple (PMF.uniformOfFintype _)) := by
    simpa only [hcard, Nat.cast_ofNat, Function.Embedding.refl_apply, cpBadTriple_d23] using
      schnorrGroups.inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess cpLinMap
        (fun _ => Prod.snd) (fun _ => Function.Embedding.refl _)
        schnorrGroups.chaumPedersenEncoding (fun _ => 2)
        (fun i => cpBadTriple i.2) (fun _ _ => 1) (0, ConcreteSigmaZK.d23)
  refine ⟨hsound_eq, ?_, hpar_le, ?_⟩
  · exact Game.SuccWithin.not_of_lt 0 () _ rfl
      (lt_of_lt_of_eq (by norm_num) hsound_eq.symm)
  · exact Game.SuccWithin.not_of_lt 0 () _ rfl
      (lt_of_lt_of_le (by norm_num) hpar_le)

end CslibFrontierTests.Crypto.ConcreteLinearSigma

end ConcreteLinearSigmaSection
