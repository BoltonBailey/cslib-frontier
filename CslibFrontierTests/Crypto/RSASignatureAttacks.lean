/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RSASignature.Concrete
import CslibFrontier.Crypto.Computational.ThresholdRSA.Scheme
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Attacks on Unhashed RSA Signatures

Exercises `RSASignatureAttacks` on `N = 33` and the even modulus `N = 6`, plus word-level Shoup
threshold RSA verification and combination validation boundaries on `N = 253`:
1. Blinding/unblinding arithmetic, non-unit signing, and exact uniform-unit universal forger
   failure probabilities (`1 / 20` mod `33`, `1 / 2` mod `6`).
2. Failing-hypothesis and convention boundaries (P1–P8): out-of-range signature rejection,
   non-unit / `N = 0` blinding failure, `r = 1` freshness loss, non-unit fixed points, non-fresh
   multiplicative query, wrong product, and `H m ≥ N` reduction modulo `N`.
3. Positive `(2, 3)` Shoup threshold RSA signing and negative key, digest, non-unit, and coalition
   rejection checks for `thresholdVerifyWord` and `thresholdCombineWord`.
-/

namespace CslibFrontierTests.Crypto.RSASignatureAttacks

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private def rsa33 : RSADesc :=
  { p := 3, q := 11, e := 3, d := 7, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

private def rsa6 : RSADesc :=
  { p := 2, q := 3, e := 3, d := 1, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

/-! ### 1. Concrete arithmetic, uniform-unit failure probabilities, and multiplicative forgeries -/

example :
    rsaInvert 33 7 4 = 16 ∧
    (unhashedRSASignature rsa33).verify rsa33.publicKey 4 16 = true ∧
    rsaBlind 33 3 4 2 = 32 ∧
    rsaUnblind 33 2 32 = 16 ∧
    rsaBlind 33 3 4 32 = 29 ∧
    rsaNonUnitRoot 33 3 3 = 9 ∧
    rsaNonUnitRoot 33 3 4 = 1 ∧
    rsaEval 33 3 (16 + 33) = 4 % 33 ∧
    (unhashedRSASignature rsa33).verify rsa33.publicKey 4 (16 + 33) = false ∧
    (¬ Nat.Coprime 3 33 ∧
      rsaEval 33 3 (rsaUnblind 33 3 (rsaInvert 33 7 (rsaBlind 33 3 4 3))) ≠ 4 % 33) ∧
    (Nat.Coprime 1 0 ∧ rsaEval 0 1 5 = rsaBlind 0 1 5 1 ∧
      rsaEval 0 1 (rsaUnblind 0 1 5) ≠ 5 % 0) ∧
    (unhashedRSASignature rsa33).verify rsa33.publicKey 4
      (rsaUnblind 33 1 (rsaInvert 33 7 (rsaBlind 33 3 4 1))) = true ∧
    (∀ r < 6, Nat.Coprime r 6 → rsaBlind 6 3 3 r = 3) ∧
    (Nat.Coprime 23 33 ∧ ¬ 23 ≡ 1 [MOD 33] ∧ rsaBlind 33 3 3 23 = 3) ∧
    rsaEval 33 3 (rsaInvert 33 7 2 * rsaInvert 33 7 5 % 33) ≠ 11 % 33 ∧
    (rsaSignature rsa33 fun m : ℕ => m).verify rsa33.publicKey 37 (rsaInvert 33 7 37) = true := by
  unfold rsaUnblind rsaNonUnitRoot BinaryGcd.modInv
  decide

example :
    ProbComp.eval ((unhashedRSASignature rsa33).eufCmaExperiment fun _ =>
      unhashedRSAUniversalForger rsa33.publicKey 4
        ((fun u => (rsa33.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa33.modulus)ˣ)) false =
      (20 : ENNReal)⁻¹ ∧
    ProbComp.eval ((unhashedRSASignature rsa6).eufCmaExperiment fun _ =>
      unhashedRSAUniversalForger rsa6.publicKey 5
        ((fun u => (rsa6.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa6.modulus)ˣ)) false =
      (2 : ENNReal)⁻¹ := by
  constructor
  · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform rsa33 (m := 4) (by decide)]
    have h : Nat.totient rsa33.modulus = 20 := by decide
    rw [h, Nat.cast_ofNat]
  · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform rsa6 (m := 5) (by decide)]
    have h : Nat.totient rsa6.modulus = 2 := by decide
    rw [h, Nat.cast_ofNat]

/-! ### 2. Freshness boundaries (`r = 1`, duplicate query, and `H m ≥ N` alias) -/

example :
    ProbComp.eval ((unhashedRSASignature rsa33).eufCmaExperiment
      fun _ => unhashedRSAUniversalForger rsa33.publicKey 4 (pure 1)) = PMF.pure false ∧
    ProbComp.eval ((rsaSignature rsa33 fun m : ℕ => m).eufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 4 1 4) = PMF.pure false ∧
    ProbComp.eval ((rsaSignature rsa33 fun m : ℕ => m).eufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 37 1 4) = PMF.pure true := by
  refine ⟨?_, ?_, eval_eufCmaExperiment_rsaMultiplicativeForger rsa33 _ (by decide) (by decide)
    (by decide)⟩
  · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger rsa33 (m := 4) (by decide) (pure 1)
      (by simp)]
    simp [Nat.ModEq]
  · simp [forgeExperiment, ProbOracleComp.runLogWith, rsaMultiplicativeForger, rsaSignature,
      freshMessage]

/-! ### 3. Concrete domain-map collisions, random-target reduction, and blinding separations -/

private noncomputable def constGen33 : RSAGen := fun _ => PMF.pure rsa33
private def hashId : ℕ → ℕ := fun m => m
private def injFin4 : Fin 4 → ℕ := Fin.val
private def collFin4 : Fin 4 → ℕ := fun i => i.val % 2

private noncomputable def coinCollFin4Forger : ℕ → Signature.Forger RSAPublicKey (Fin 4) ℕ :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := fun _ : Fin 4 => ℕ) 0
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    return (if b then 2 else 0, 0)

private def idRandomTargetForger :
    ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ :=
  fun _ _ m₀ => pure m₀.val

example :
    (∀ σ : ℕ, (rsaSignature rsa33 hashId).verify rsa33.publicKey 4 σ = true → σ = 16) ∧
    ProbComp.eval ((rsaSignature rsa33 hashId).sufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 2 3 6) = PMF.pure true := by
  have h16 : (rsaSignature rsa33 hashId).verify rsa33.publicKey 4 16 = true := by decide
  refine ⟨fun σ hσ => rsaSignature_verify_unique rsa33 hashId 4 hσ h16, ?_⟩
  rw [sufCmaExperiment_rsaSignature_eq_eufCmaExperiment]
  exact eval_eufCmaExperiment_rsaMultiplicativeForger rsa33 hashId (by decide)
    (by decide) (by decide)

example :
    (∀ pk, (rsaSignatureMapForger collFin4 (coinCollFin4Forger 0) pk).IsQueryBounded 1) ∧
    Game.succProbability (rsaDigestMapCollisionGame constGen33 hashId collFin4
      coinCollFin4Forger 0) = 1 / 2 ∧
    rsaDigestMapCollisionGame constGen33 hashId injFin4 coinCollFin4Forger 0 = PMF.pure false := by
  have hqb : ∀ pk, (rsaSignatureMapForger collFin4 (coinCollFin4Forger 0) pk).IsQueryBounded 1 :=
    fun pk => isQueryBounded_rsaSignatureMapForger collFin4 (coinCollFin4Forger 0) pk
      (ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0)
  have hcoll :
      rsaDigestMapCollisionGame constGen33 hashId collFin4 coinCollFin4Forger 0 =
        PMF.uniformOfFintype Bool := by
    simp only [rsaDigestMapCollisionGame, constGen33, coinCollFin4Forger, collFin4, rsaSignature,
      rsa33, RSADesc.modulus, freshMessage, ProbOracleComp.runLogWith,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_pure, ProbOracleComp.logOracle_run, Signer.ofSign_apply,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine Eq.trans ?_ (PMF.map_id _)
    change PMF.map _ _ = PMF.map id _
    congr 1
    funext a
    cases a <;> decide
  have hhalf : Game.succProbability (PMF.uniformOfFintype Bool) = (1 / 2 : ℝ≥0) := by
    simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
  exact ⟨hqb, by rw [hcoll, hhalf],
    rsaDigestMapCollisionGame_of_injective constGen33 hashId (f := injFin4) Fin.val_injective
      coinCollFin4Forger 0⟩

example :
    Game.succProbability (rsaSignatureEufCmaGame constGen33 (hashId ∘ collFin4)
      coinCollFin4Forger 0) = 1 / 2 ∧
    Game.succProbability (rsaSignatureEufCmaGame constGen33 hashId
      (fun k => rsaSignatureMapForger collFin4 (coinCollFin4Forger k)) 0) = 0 ∧
    Game.succProbability (rsaSignatureEufCmaGame constGen33 (hashId ∘ collFin4)
      coinCollFin4Forger 0) ≤
      Game.succProbability (rsaSignatureEufCmaGame constGen33 hashId
        (fun k => rsaSignatureMapForger collFin4 (coinCollFin4Forger k)) 0) +
      Game.succProbability (rsaDigestMapCollisionGame constGen33 hashId collFin4
        coinCollFin4Forger 0) := by
  have hwin :
      rsaSignatureEufCmaGame constGen33 (hashId ∘ collFin4) coinCollFin4Forger 0 =
        PMF.uniformOfFintype Bool := by
    simp only [rsaSignatureEufCmaGame, constGen33, forgeExperiment, coinCollFin4Forger, collFin4,
      hashId, rsaSignature, rsa33, RSADesc.modulus, rsaEval, freshMessage,
      ProbOracleComp.runLogWith, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, ProbOracleComp.logOracle_run,
      Signer.ofSign_apply, StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine Eq.trans ?_ (PMF.map_id _)
    change PMF.map _ _ = PMF.map id _
    congr 1
    funext a
    cases a <;> decide
  have hlose :
      rsaSignatureEufCmaGame constGen33 hashId
        (fun k => rsaSignatureMapForger collFin4 (coinCollFin4Forger k)) 0 = PMF.pure false := by
    have hsig : Signer.ofSign (rsaSignature rsa33 hashId).sign rsa33 =
        fun _ m => some ((rsaSignature rsa33 hashId).sign rsa33 m) := by
      funext _ _
      exact Signer.ofSign_apply _ _ _ _
    simp only [rsaSignatureEufCmaGame, constGen33, forgeExperiment, rsaSignatureMapForger,
      ProbOracleComp.runLogWith_map, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    rw [show (rsaSignature rsa33 hashId).keyGen = pure (rsa33.publicKey, rsa33) from rfl,
      ProbComp.eval_pure, PMF.pure_bind, hsig, ProbOracleComp.runLogWith_some,
      ProbOracleComp.runLog_simulate_query]
    simp only [coinCollFin4Forger, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure]
    simp only [StateT.run, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def,
      collFin4, hashId, rsaSignature, rsa33, RSADesc.modulus, rsaEval, freshMessage, Prod.map,
      id_eq]
    refine Eq.trans ?_ (PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure false))
    exact congrArg (PMF.uniformOfFintype Bool).bind
      (funext fun b => congrArg PMF.pure (by cases b <;> decide))
  have hhalf : Game.succProbability (PMF.uniformOfFintype Bool) = (1 / 2 : ℝ≥0) := by
    simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
  exact ⟨by rw [hwin, hhalf], by simp [Game.succProbability, hlose],
    succProbability_rsaSignatureEufCmaGame_comp_le_add constGen33 hashId collFin4
      coinCollFin4Forger 0⟩

example :
    ¬ Game.SuccWithin (rsaSignatureEufCmaGame constGen33 hashId)
      (fun n q A => ∀ pk : RSAPublicKey, (A n pk).IsQueryBounded q)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hH : ∀ desc ∈ (constGen33 0).support,
      hashId 6 ≡ hashId 2 * hashId 3 [MOD desc.modulus] := fun desc hdesc => by
    simp only [constGen33, PMF.support_pure, Set.mem_singleton_iff] at hdesc
    subst hdesc; decide
  exact Game.SuccWithin.not_of_lt (ε := fun _ _ => (3 / 4 : ℝ≥0)) 0 2
    (fun _ pk => rsaMultiplicativeForger pk 2 3 6)
    (fun pk => isQueryBounded_rsaMultiplicativeForger pk 2 3 6)
    (by rw [succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one constGen33 hashId 0 hH
      (by decide) (by decide)]; norm_num)

example :
    (zeroQueryRandomTargetToRSAInverter idRandomTargetForger).IsPPT ∧
    (∀ gen : RSAGen, RSAOneWay gen →
      Negligible fun n =>
        Game.succProbability (rsaRandomTargetCmaGame gen idRandomTargetForger n)) ∧
    Game.succProbability (rsaRandomTargetCmaGame constGen33 idRandomTargetForger 0) = 3 / 11 ∧
    Game.succProbability (rsaInversionGame constGen33
      (zeroQueryRandomTargetToRSAInverter idRandomTargetForger) 0) = 3 / 11 ∧
    Game.succProbability (rsaRandomTargetCmaGame constGen33 idRandomTargetForger 0) ≤
      Game.succProbability (rsaInversionGame constGen33
        (zeroQueryRandomTargetToRSAInverter idRandomTargetForger) 0) := by
  have hpptRun : IsPPTOn encRSAInput encNat fun x =>
      (idRandomTargetForger x.secParam x.publicKey x.challenge).run fun _ => pure 0 := by
    simpa [idRandomTargetForger] using
      (RSAInput.computableInPolyTime_challenge_val ComputableInPolyTime.id').isPPTOn
  have hzero : ∀ n, rsaRandomTargetWithinQueries n 0 idRandomTargetForger :=
    fun _ _ _ => OracleComp.IsCostBounded.pure _ 0
  have hsum :
      (∑ x : Fin (3 * 11), (33 : ℝ≥0∞)⁻¹ *
          if x.val ^ 3 % 33 = x.val then 1 else 0) = (9 : ℝ≥0∞) * 33⁻¹ := by
    have hcard :
        (Finset.univ.filter fun x : Fin (3 * 11) => x.val ^ 3 % 33 = x.val).card = 9 := by decide
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcard]
    norm_num
  have hprob (p : Game) (hp : p true = (9 : ℝ≥0∞) * 33⁻¹) :
      Game.succProbability p = 3 / 11 := by
    simp only [Game.succProbability, hp, ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat,
      ENNReal.toNNReal_inv]
    norm_num
  have hmod33 : ∀ a : Fin (3 * 11),
      a.val ^ 3 % (3 * 11) % (3 * 11) = a.val ^ 3 % (3 * 11) :=
    fun a => Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  refine ⟨isPPT_zeroQueryRandomTargetToRSAInverter idRandomTargetForger hpptRun,
    fun _ hRSA => RSAOneWay.negligible_rsaRandomTargetCmaGame_of_isQueryBounded_zero hRSA
      idRandomTargetForger hzero hpptRun,
    hprob _ ?_, hprob _ ?_,
    succProbability_rsaRandomTargetCmaGame_le_of_isQueryBounded_zero constGen33
      idRandomTargetForger 0 (hzero 0)⟩
  · simpa [rsaRandomTargetCmaGame, constGen33, idRandomTargetForger, unhashedRSASignature,
      rsaSignature, rsa33, RSADesc.modulus, rsaEval, freshMessage, ProbOracleComp.runLogWith,
      ProbOracleComp.runState, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      fun a : Fin (3 * 11) => Nat.mod_eq_of_lt a.isLt, eq_comm] using hsum
  · rw [rsaInversionGame_eq]
    simpa [constGen33, zeroQueryRandomTargetToRSAInverter, idRandomTargetForger, rsa33,
      RSADesc.modulus, RSAPublicKey.eval, rsaEval, ProbOracleComp.run_pure, PMF.bind_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fin.ext_iff, hmod33] using hsum

example :
    ¬ Game.SuccWithin (rsaRandomTargetCmaGame constGen33) rsaRandomTargetWithinQueries
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (rsaRandomTargetCmaGame fun _ => PMF.pure rsa6) rsaRandomTargetWithinQueries
      (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    Game.succProbability (rsaRandomTargetCmaGame (fun _ => PMF.pure rsa33)
      (rsaRandomTargetBlindForger fun _ =>
        (fun u => (rsa33.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa33.modulus)ˣ) 0) =
      32 / 33 ∧
    Game.succProbability (rsaRandomTargetCmaGame (fun _ => PMF.pure rsa6)
      (rsaRandomTargetBlindForger fun _ =>
        (fun u => (rsa6.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa6.modulus)ˣ) 0) =
      5 / 6 := by
  have h56 : 1 - (rsa6.modulus : ℝ≥0)⁻¹ = 5 / 6 := by
    simp only [RSADesc.modulus, rsa6]; norm_cast; exact (eq_tsub_of_add_eq (by norm_num)).symm
  have h3233 : 1 - (rsa33.modulus : ℝ≥0)⁻¹ = 32 / 33 := by
    simp only [RSADesc.modulus, rsa33]; norm_cast; exact (eq_tsub_of_add_eq (by norm_num)).symm
  exact ⟨Game.SuccWithin.not_of_lt (ε := fun _ _ => (1 / 2 : ℝ≥0)) 0 1
      (rsaRandomTargetBlindForger fun pk => pure (pk.N - 1))
      (isQueryBounded_rsaRandomTargetBlindForger _ 0)
      (by rw [succProbability_rsaRandomTargetCmaGame_blindSubOne_eq_one]; norm_num),
    Game.SuccWithin.not_of_lt (ε := fun _ _ => (3 / 4 : ℝ≥0)) 0 1
      (rsaRandomTargetBlindForger fun _ =>
        (fun u => (rsa6.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa6.modulus)ˣ)
      (isQueryBounded_rsaRandomTargetBlindForger _ 0)
      (by rw [succProbability_rsaRandomTargetCmaGame_uniformUnit_eq, h56]; norm_num),
    (succProbability_rsaRandomTargetCmaGame_uniformUnit_eq rsa33 0).trans h3233,
    (succProbability_rsaRandomTargetCmaGame_uniformUnit_eq rsa6 0).trans h56⟩

private def bitListNatCodec : OracleCodec Unit (List Bool) (fun _ => ℕ) where
  encodeQuery w := ((), w)
  decodeQuery req := some req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ q
    simp [eq_comm]
  encodeReply _ := encNat

private def wordRsaMapTestForger :
    ℕ × RSAPublicKey → FunctionOracleComp Unit (List Bool × ℕ) :=
  fun ⟨n, pk⟩ => do
    let reply ← List.take 8 <$> ProbOracleComp.query ((), List.replicate n true)
    return (decide (pk.N % 2 = 1) :: List.replicate n true, reply.length)

example :
    (∀ pk, (rsaSignatureMapForger List.length
      (fun pk' => bitListNatCodec.adapt (wordRsaMapTestForger (2, pk'))) pk).IsQueryBounded 1) ∧
    IsPPTOn (encProd encUnary encRSAPublicKey)
      (encProd (encProd encNat encNat) (encList (encProd encNat encNat)))
      fun g : ℕ × RSAPublicKey =>
        (rsaSignatureMapForger List.length
          (fun pk' => bitListNatCodec.adapt (wordRsaMapTestForger (g.1, pk'))) g.2).runLogWith
          (Signer.ofSign (fun (_ : ℕ × RSAPublicKey) m =>
            (rsaSignature rsa33 hashId).sign rsa33 m) g) := by
  have hdecode : ComputableInPolyTime bitListNatCodec.decodeQuery
      (encProd encUnit encBits) (encSilentOption encBits) := by
    change ComputableInPolyTime (fun req : Unit × List Bool => some req.2)
      (encProd encUnit encBits) (encSilentOption encBits)
    realize_ppt
  have hencReply :
      ComputableInPolyTime (fun p : List Bool × ℕ => bitListNatCodec.encodeReply p.1 p.2)
        (encProd encBits encNat) encBits := by
    change ComputableInPolyTime (fun p : List Bool × ℕ => encNat p.2)
      (encProd encBits encNat) encBits
    realize_ppt
  have hW : IsOraclePPTOn (encProd encUnary encRSAPublicKey) (encProd encBits encNat)
      wordRsaMapTestForger := by
    unfold wordRsaMapTestForger
    realize_ppt
  have hf : ComputableInPolyTime (List.length : List Bool → ℕ) encBits encNat := by
    realize_ppt
  have hsign : IsPPTOn (encProd (encProd encUnary encRSAPublicKey) encNat) encNat
      fun p : (ℕ × RSAPublicKey) × ℕ => (rsaSignature rsa33 hashId).sign rsa33 p.2 := by
    change IsPPTOn (encProd (encProd encUnary encRSAPublicKey) encNat) encNat
      fun p : (ℕ × RSAPublicKey) × ℕ => pure (rsaInvert 33 7 (hashId p.2))
    have hinv :
        ComputableInPolyTime (fun p : (ℕ × RSAPublicKey) × ℕ => rsaInvert 33 7 (hashId p.2))
          (encProd (encProd encUnary encRSAPublicKey) encNat) encNat :=
      computableInPolyTime_rsaInvert (by realize_ppt) (by realize_ppt)
        (by unfold hashId; realize_ppt) fun _ => by decide
    exact hinv.isPPTOn
  refine ⟨fun pk => isQueryBounded_rsaSignatureMapForger List.length _ pk
      (bitListNatCodec.isQueryBounded_adapt
        (OracleComp.IsCostBounded.bind
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
          fun _ => .pure _ 0)), ?_⟩
  exact isPPTOn_runLogWith_rsaSignatureMapForger bitListNatCodec hdecode hencReply hW hf
    (by realize_ppt) (by realize_ppt) hsign

/-! ### 4. Word-level Shoup threshold RSA verification and combination validation boundaries -/

section ThresholdRSAGuards

open Cslib.Crypto.ThresholdRSA Cslib.Crypto.Protocols.ThresholdRSA

private def threshPk253 : ThresholdRSAPublicKey := ⟨⟨253, 7⟩, 3, 2⟩

-- Positive round-trip across all three `(2, 3)` coalitions and the full `3`-party coalition on
-- `N = 253 = 11 * 23` (`e = 7`, `d = 63`, `f(X) = 63 + 17X`, shares `80, 97, 114`), plus theorem
-- instantiation of `thresholdVerifyWord_thresholdExtractSigWord` and
-- `thresholdExtractSigWord_eq_pow_secret`.
example :
    let x : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let xVal : ℕ := (x : ZMod 253).val
    let parts : List ThresholdPartialSig :=
      [thresholdPartialSignWord threshPk253 ⟨0, 80⟩ xVal,
       thresholdPartialSignWord threshPk253 ⟨1, 97⟩ xVal,
       thresholdPartialSignWord threshPk253 ⟨2, 114⟩ xVal]
    let verifyCoal (c : List ℕ) :=
      (thresholdCombineWord threshPk253 ⟨c⟩ parts).map fun w =>
        (thresholdVerifyWord threshPk253 xVal (thresholdExtractSigWord threshPk253 w xVal),
         (thresholdExtractSigWord threshPk253 w xVal).value)
    let target := ((x ^ 63 : (ZMod 253)ˣ) : ZMod 253).val
    verifyCoal [0, 1] = some (true, target) ∧
      verifyCoal [0, 2] = some (true, target) ∧
      verifyCoal [1, 2] = some (true, target) ∧
      verifyCoal [0, 1, 2] = some (true, target) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

example :
    let x : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let parts : List ThresholdPartialSig :=
      [thresholdPartialSignWord threshPk253 ⟨0, 80⟩ (x : ZMod 253).val,
       thresholdPartialSignWord threshPk253 ⟨2, 114⟩ (x : ZMod 253).val]
    ((thresholdCombineWord threshPk253 ⟨[0, 2]⟩ parts).map fun w =>
      thresholdVerifyWord threshPk253 (x : ZMod 253).val
        (thresholdExtractSigWord threshPk253 w (x : ZMod 253).val)) = some true ∧
    ((thresholdCombineWord threshPk253 ⟨[0, 2]⟩ parts).map fun w =>
      (thresholdExtractSigWord threshPk253 w (x : ZMod 253).val).value) =
        some ((x ^ 63 : (ZMod 253)ˣ) : ZMod 253).val := by
  intro x parts
  let f : Polynomial ℤ := Polynomial.C 63 + Polynomial.C 17 * Polynomial.X
  let S : Finset (Fin 3) := {0, 2}
  have hS : ∀ i : Fin 3, i ∈ S ↔ i.val ∈ ([0, 2] : List ℕ) := by decide
  have hdeg : f.degree < S.card := by
    have hle : f.degree ≤ 1 := by
      dsimp only [f]
      refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.degree_C_le.trans (by decide)
      · simpa using Polynomial.degree_C_mul_X_le (17 : ℤ)
    exact lt_of_le_of_lt hle (by decide)
  have hpart : ∀ i ∈ S, partialSigLookup parts i.val =
      some ((partialSigShoup 3 x (f.eval ((i.val : ℤ) + 1)) : (ZMod 253)ˣ) : ZMod 253).val := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi2
    · have h0 : f.eval 1 = 80 := by simp [f]
      rw [show (0 : Fin 3).val = 0 from rfl]
      simp only [Nat.cast_zero, zero_add, h0]
      change some (thresholdPartialSignWord threshPk253 ⟨0, 80⟩ (x : ZMod 253).val).value = _
      exact congrArg some
        (thresholdPartialSignWord_eq_partialSigShoup (N := 253) threshPk253 rfl 0 80 x)
    · rcases Finset.mem_singleton.mp hi2 with rfl
      have h2 : f.eval 3 = 114 := by
        simp only [f, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X]
        norm_num
      rw [show (2 : Fin 3).val = 2 from rfl]
      simp only [Nat.cast_ofNat, show (2 : ℤ) + 1 = 3 by norm_num, h2]
      change some (thresholdPartialSignWord threshPk253 ⟨2, 114⟩ (x : ZMod 253).val).value = _
      exact congrArg some
        (thresholdPartialSignWord_eq_partialSigShoup (N := 253) threshPk253 rfl 2 114 x)
  have : NeZero threshPk253.rsa.N := ⟨by decide⟩
  have htot : threshPk253.rsa.N.totient ∣ 4 * 55 := by decide +kernel
  have hed220 : threshPk253.rsa.e * 63 ≡ 1 [MOD threshPk253.rsa.N.totient] := by decide +kernel
  exact ⟨thresholdVerifyWord_thresholdExtractSigWord (m := 55) (d := 63) (S := S)
      (by decide) htot (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hS x hdeg (by simp [f]) parts hpart,
    thresholdExtractSigWord_eq_pow_secret (m := 55) (d := 63) (S := S)
      htot hed220 (by decide) (by decide) (by decide) (by decide)
      (by decide) hS x hdeg (by simp [f]) parts hpart⟩

-- Negative regressions for `thresholdVerifyWord`:
-- (1) degenerate moduli `N ≤ 1` (`N = 0` and `N = 1`) universally reject;
-- (2) unreduced shifted digests `digest + k * N` (`0 < k`) universally reject;
-- (3) zero/non-unit signatures (`⟨0⟩`, non-coprime `⟨v⟩`, `⟨1⟩` on `1 + k * N` for `0 < k`) reject;
-- (4) zero public exponent `e = 0` universally rejects every signature and digest.
example (N e parties threshold digest : ℕ) (hN : N ≤ 1) (sig : ThresholdRSASig) :
    thresholdVerifyWord ⟨⟨N, e⟩, parties, threshold⟩ digest sig = false := by
  rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
  rintro ⟨hgt, -⟩
  dsimp only at hgt
  omega

example (pk : ThresholdRSAPublicKey) (digest k : ℕ) (hk : 0 < k)
    (sig : ThresholdRSASig) :
    thresholdVerifyWord pk (digest + k * pk.rsa.N) sig = false ∧
      thresholdVerifyWord pk digest ⟨sig.value + k * pk.rsa.N⟩ = false := by
  have hd : thresholdVerifyWord pk (digest + k * pk.rsa.N) sig = false := by
    rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
    rintro ⟨_, _, hlt, -⟩
    have : pk.rsa.N ≤ k * pk.rsa.N := Nat.le_mul_of_pos_left _ hk
    omega
  have hs : thresholdVerifyWord pk digest ⟨sig.value + k * pk.rsa.N⟩ = false := by
    rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
    rintro ⟨_, _, _, hlt, -⟩
    dsimp only at hlt
    have : pk.rsa.N ≤ k * pk.rsa.N := Nat.le_mul_of_pos_left _ hk
    omega
  exact ⟨hd, hs⟩

example (pk : ThresholdRSAPublicKey) (digest k v : ℕ) (hk : 0 < k)
    (hnotcop : ¬ Nat.Coprime v pk.rsa.N) :
    thresholdVerifyWord pk digest ⟨0⟩ = false ∧
      thresholdVerifyWord pk (k * pk.rsa.N) ⟨0⟩ = false ∧
      thresholdVerifyWord pk (1 + k * pk.rsa.N) ⟨1⟩ = false ∧
      thresholdVerifyWord pk digest ⟨v⟩ = false ∧
      thresholdVerifyWord threshPk253 (rsaEval 253 7 11) ⟨11⟩ = false ∧
      thresholdVerifyWord threshPk253 (rsaEval 253 7 23) ⟨23⟩ = false ∧
      thresholdVerifyWord threshPk253 2 ⟨1⟩ = false := by
  have hzero (d : ℕ) : thresholdVerifyWord pk d ⟨0⟩ = false := by
    rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
    rintro ⟨hN1, _, _, _, hcop, -⟩
    rw [Nat.coprime_zero_left] at hcop
    omega
  have hshift1 : thresholdVerifyWord pk (1 + k * pk.rsa.N) ⟨1⟩ = false := by
    rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
    rintro ⟨_, _, hlt, -⟩
    have : pk.rsa.N ≤ k * pk.rsa.N := Nat.le_mul_of_pos_left _ hk
    omega
  have hnonunit : thresholdVerifyWord pk digest ⟨v⟩ = false := by
    rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
    rintro ⟨_, _, _, _, hcop, -⟩
    exact hnotcop hcop
  exact ⟨hzero digest, hzero (k * pk.rsa.N), hshift1, hnonunit, by decide, by decide, by decide⟩

example (N parties threshold digest : ℕ) (sig : ThresholdRSASig) :
    thresholdVerifyWord ⟨⟨N, 0⟩, parties, threshold⟩ digest sig = false := by
  rw [Bool.eq_false_iff, ne_eq, thresholdVerifyWord_eq_true_iff]
  rintro ⟨_, he, -⟩
  dsimp only at he
  omega

-- Negative regressions for `thresholdCombineWord`:
-- (1) empty coalition `⟨[]⟩` returns `none` for every key and share list;
-- (2) missing coalition member share `[0, 1]` with `[⟨1, v⟩]` returns `none` (no `.getD 0`);
-- (3) duplicate party index `[0, 0]` returns `none`;
-- (4) `threshold = 0`, under-threshold `length < threshold`, `N = 0`, and out-of-range party
--     `pk.parties ≤ i` all return `none`.
example (pk : ThresholdRSAPublicKey) (partials : List ThresholdPartialSig) (v : ℕ) :
    thresholdCombineWord pk ⟨[]⟩ partials = none ∧
      thresholdCombineWord pk ⟨[0, 1]⟩ [⟨1, v⟩] = none ∧
      thresholdCombineWord pk ⟨[0, 0]⟩ [⟨0, v⟩] = none ∧
      thresholdCombineWord ⟨pk.rsa, pk.parties, 0⟩ ⟨[0]⟩ [⟨0, v⟩] = none ∧
      thresholdCombineWord ⟨⟨0, pk.rsa.e⟩, pk.parties, 1⟩ ⟨[0]⟩ [⟨0, v⟩] = none ∧
      thresholdCombineWord threshPk253 ⟨[0]⟩ [⟨0, v⟩] = none ∧
      thresholdCombineWord threshPk253 ⟨[0, 3]⟩ [⟨0, v⟩, ⟨3, v⟩] = none := by
  refine ⟨(thresholdCombineWord_eq_none_iff ..).mpr ?_,
    (thresholdCombineWord_eq_none_iff ..).mpr (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨0, by simp, by simp [partialSigLookup]⟩),
    (thresholdCombineWord_eq_none_iff ..).mpr (Or.inr <| Or.inr <| Or.inr <| Or.inl (by decide)),
    (thresholdCombineWord_eq_none_iff ..).mpr (Or.inr <| Or.inl rfl),
    (thresholdCombineWord_eq_none_iff ..).mpr (Or.inl rfl),
    (thresholdCombineWord_eq_none_iff ..).mpr (Or.inr <| Or.inr <| Or.inl (by decide)),
    (thresholdCombineWord_eq_none_iff ..).mpr (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨3, by simp, by decide⟩)⟩
  by_cases h0 : pk.threshold = 0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr (Or.inl (by simp; omega)))

end ThresholdRSAGuards

end CslibFrontierTests.Crypto.RSASignatureAttacks
