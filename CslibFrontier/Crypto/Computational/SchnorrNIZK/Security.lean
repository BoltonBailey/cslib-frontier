/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrNIZK.ForkPass
public import CslibFrontier.Crypto.Computational.SchnorrNIZK.Security.Extractors
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.SchnorrNIZK.Security.LazyPi
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Schnorr Fiat–Shamir NIZK extractors under discrete log

Re-exports the uniform strict-PPT discrete-logarithm extractors and sampled simulator from
`SchnorrNIZK.Security.Extractors`, pairs them with the lazy two-pass `PMF.pi` equivalence in
`SchnorrNIZK.Security.LazyPi`, and proves exact `discreteLogGame` equalities, unified native-to-
ideal statistical transport, concrete single-parameter bounds, and asymptotic security under
`F.DiscreteLog` for `schnorrNativeNIZKRealExtGame{,On}` and `schnorrNativeNIZKSimExtGame{,On}`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimExtExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimPiExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimExtPiExtractor`: exact
  `discreteLogGame` equalities for all four extractors.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKRealExtGameOn_bound`
  and `succProbability_schnorrNativeNIZKRealExtGame_bound`,
  `succProbability_schnorrNativeNIZKSimExtGameOn_bound`,
  `succProbability_schnorrNativeNIZKSimExtGame_bound`: concrete single-parameter extraction bounds.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DiscreteLog.negligible_schnorrNativeNIZKRealExtGame`,
  `DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn`,
  `DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn`,
  `DiscreteLog.negligible_schnorrNativeNIZKSimExtGame`: asymptotic extraction and
  simulation-extractability under `F.DiscreteLog`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 20.3.3–20.3.5.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature PrimeOrderGroupFamily
open scoped BigOperators ENNReal NNReal

variable {F : DecodablePrimeOrderGroupFamily}

/-! ### Exact `discreteLogGame` equalities -/

section DiscreteLogGames

variable {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
  (c e keyC keyD : ℕ) (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimExtractor` (witness-gated mode,
statement-independent coins). -/
theorem discreteLogGame_schnorrNIZKSimExtractor (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtractWith (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimCoinSource n (description n) (width n))
          (F.schnorrOptExtract (description n) hm)
          (fun x y => decide (x • F.generator (description n) = y)) (fun y => decide (y = u))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true true u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKExtractorCore machine c e keyC keyD true width description n hm

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimExtExtractor` (witness-free
simulation-extractability mode, statement-independent coins). -/
theorem discreteLogGame_schnorrNIZKSimExtExtractor (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimExtExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtractWith (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimCoinSource n (description n) (width n))
          (F.schnorrOptExtract (description n) hm)
          (fun _ _ => true) (fun y => decide (y = u))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true false u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKExtractorCore machine c e keyC keyD false width description n hm

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimPiExtractor` (witness-gated mode, lazy
two-pass `PMF.pi` simulation). -/
theorem discreteLogGame_schnorrNIZKSimPiExtractor [Fintype (F.Carrier (description n))]
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtract (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimulate n (description n))
          (F.schnorrOptExtract (description n) hm)
          (fun x y => decide (x • F.generator (description n) = y))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false true u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKPiExtractorCore true machine c e keyC keyD width description n hm

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimExtPiExtractor` (witness-free
simulation-extractability mode, lazy two-pass `PMF.pi` simulation). -/
theorem discreteLogGame_schnorrNIZKSimExtPiExtractor [Fintype (F.Carrier (description n))]
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtract (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimulate n (description n))
          (F.schnorrOptExtract (description n) hm)
          (fun _ _ => true)
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false false u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKPiExtractorCore false machine c e keyC keyD width description n hm

end DiscreteLogGames

/-! ### Native-to-ideal handler transport and Jensen averaging -/

private abbrev ExtState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) :=
  List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
    List (F.Carrier d × Option (F.Carrier d))

private noncomputable abbrev nativeExtGame (F : DecodablePrimeOrderGroupFamily)
    (decodeOuter checkWitness : Bool) (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  if checkWitness then
    if decodeOuter then F.schnorrNativeNIZKRealExtGameOn n d m prover
    else F.schnorrNativeNIZKRealExtGame n d m prover
  else
    if decodeOuter then F.schnorrNativeNIZKSimExtGameOn n d m prover
    else F.schnorrNativeNIZKSimExtGame n d m prover

private noncomputable abbrev nativeExtHandler (F : DecodablePrimeOrderGroupFamily)
    (checkWitness : Bool) (n : ℕ) (d : F.Desc) (m : ℕ) :
    Bool × List Bool → StateT (ExtState F d m) PMF (List Bool) :=
  if checkWitness then
    F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)
  else
    F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)

section HandlerTransport

variable (d : F.Desc) {m : ℕ}

private theorem closeTo_runWith_schnorrNIZKRealHandler (n : ℕ)
    {α : Type} {prog : OracleComp RawWordSpec α} {B : ℕ} (hB : IsQueryBounded prog B)
    (state : ExtState F d m) :
    CloseTo
      (OracleComp.runWith
        (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) prog state)
      (OracleComp.runWith
        (F.schnorrNIZKRealHandler d m (PMF.uniformOfFintype (ZMod (F.order d)))) prog state)
      (B * (1 / 2 ^ n : ℝ≥0)) := by
  apply hB.closeTo_runWith
  rintro ⟨_ | _, word⟩ ⟨cache, proved⟩
  · simp only [schnorrNIZKRealHandler]
    cases F.decode d ((Decoder.bits.pair Decoder.bits).decode word).2 with
    | none => exact (CloseTo.refl _).mono zero_le
    | some y =>
      dsimp only
      split_ifs with hv
      · simpa only [Nat.cast_one, one_mul, PMF.monad_bind_eq_bind] using
          (F.closeTo_uniform_sampleExp n d).symm.bind_left _
      · exact (CloseTo.refl _).mono zero_le
  · exact (CloseTo.refl _).mono zero_le

private theorem runWith_schnorrNIZKHandler_eq (checkWitness : Bool)
    (rawProve : List Bool → StateT (ExtState F d m) PMF (List Bool))
    (typedH : (q : (ZMod (F.order d) × F.Carrier d) ⊕ (F.Carrier d × Option (F.Carrier d))) →
      StateT (ExtState F d m) PMF
        (NIZKDistinguisherSpec (ZMod (F.order d)) (F.Carrier d) (Option (F.Carrier d))
          (BitString m) (ZMod (F.order d)) q))
    (htypedHash : ∀ pt cache proved, typedH (.inr pt) (cache, proved) =
      (ROMSignature.oracle (BitString m) pt cache).map fun (c, cache') => (c, (cache', proved)))
    (hnone : ∀ word cache proved,
      F.decode d (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
        else ([], word)).2 = none →
      rawProve word (cache, proved) = PMF.pure ([], (cache, proved)))
    (hsome : ∀ word y cache proved,
      F.decode d (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
        else ([], word)).2 = some y →
      rawProve word (cache, proved) =
        (OracleComp.interpret typedH (F.schnorrNIZKSimRoute d m checkWitness false word)).run
          (cache, proved))
    {α : Type} (prog : OracleComp RawWordSpec α) (state : ExtState F d m) :
    OracleComp.runWith
        (fun q : Bool × List Bool => match q with
          | (false, word) => rawProve word
          | (true, word) => fun (cache, proved) =>
            (F.schnorrNIZKHashHandler d m word cache).map fun (r, c') => (r, (c', proved)))
        prog state =
      (OracleComp.interpret typedH
        (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m checkWitness q.1 q.2) prog)).run
        state := by
  rw [OracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  congr 2 with ⟨_ | _, word⟩ : 1
  · funext ⟨cache, proved⟩
    cases hdec : F.decode d (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
        else ([], word)).2 with
    | none =>
      dsimp only
      rw [hnone word cache proved hdec]
      simp only [schnorrNIZKSimRoute, hdec, OracleComp.interpret_pure]
      rfl
    | some y => exact hsome word y cache proved hdec
  · funext ⟨cache, proved⟩
    change _ = StateT.run (OracleComp.interpret _ _) (cache, proved)
    simp only [schnorrNIZKHashHandler, schnorrNIZKSimRoute]
    cases F.decodeNIZKPoint d word with
    | none => simp [OracleComp.interpret_pure]
    | some yt =>
      dsimp only
      rw [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
      simp only [StateT.run, htypedHash, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]

private theorem runWith_schnorrNIZKRealHandler_ideal (hm : 2 ^ m ≤ F.order d)
    {α : Type} (prog : OracleComp RawWordSpec α) (state : ExtState F d m) :
    OracleComp.runWith (F.schnorrNIZKRealHandler d m (PMF.uniformOfFintype (ZMod (F.order d))))
        prog state =
      (OracleComp.interpret
        (nizkRealExtHandler (F.schnorrOptSigma d hm) (fun x y => decide (x • F.generator d = y)))
        (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m true q.1 q.2) prog)).run
        state := by
  refine runWith_schnorrNIZKHandler_eq d true _ _ (fun _ _ _ => rfl)
    (fun w _ _ h => by simp_all) (fun w y c p h => ?_) prog state
  simp only [schnorrNIZKSimRoute, ↓reduceIte]
  set xy := (Decoder.bits.pair Decoder.bits).decode w
  rw [show (if true then xy else ([], w)) = xy from rfl] at h ⊢
  simp only [h]
  by_cases hv : decide ((ofBits xy.1 : ZMod (F.order d)) • F.generator d = y) = true
  · simp only [nizkRealExtHandler, hv, ite_true, fiatShamirNIZKProve, schnorrOptSigma,
      schnorrBitSigma, schnorr, linear, LinearMap.toSpanSingleton_apply, interp_norm, pmf_norm,
      smul_eq_mul]
    simp only [StateT.run, pmf_norm]
    rfl
  · simp only [nizkRealExtHandler, interp_norm, hv]
    simp [StateT.run, pmf_norm]

private theorem runWith_schnorrNIZKSimHandler (n : ℕ) {α : Type} (prog : OracleComp RawWordSpec α)
    (state : ExtState F d m) :
    OracleComp.runWith
        (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) prog state =
      (OracleComp.interpret
        (nizkSimExtHandler (F.schnorrOptSampledSimulate n d (m := m))
          (fun (_ : ZMod (F.order d)) _ => true))
        (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m false q.1 q.2) prog)).run
        state := by
  refine runWith_schnorrNIZKHandler_eq d false _ _ (fun _ _ _ => rfl)
    (fun w _ _ h => by simp_all) (fun w y c p h => ?_) prog state
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  simp only [schnorrNIZKSimRoute, Bool.false_eq_true, ↓reduceIte, h, nizkSimExtHandler,
    nizkSimProve, schnorrOptSampledSimulate, interp_norm, pmf_norm]
  simp only [StateT.run, pmf_norm]

private theorem game_bind_schnorrKeyGen_le_add_sqrt (G H : F.Carrier d → Game) (c k : ℝ)
    (hk : 0 ≤ k)
    (hle : ∀ u : F.Carrier d,
      (Game.succProbability (G u) : ℝ) ≤ c + √(k * (Game.succProbability (H u) : ℝ))) :
    (Game.succProbability
        ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
          G p.2) : ℝ) ≤
      c + √(k * (Game.succProbability
        ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
          H p.2) : ℝ)) := by
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, schnorrKeyGen, PMF.bind_map,
    Probability.PMF.bind_apply_toReal, Function.comp_apply]
  have hsq := Probability.PMF.sq_tsum_le_tsum_sq (PMF.uniformOfFintype (ZMod (F.order d)))
    (g := fun α => √(Game.succProbability (H (α • F.generator d)) : ℝ))
    (fun _ => Real.sqrt_nonneg _)
    (fun α => Real.sqrt_le_one.mpr (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)))
  simp only [tsum_fintype, Real.sq_sqrt (NNReal.coe_nonneg _)] at hsq
  refine (Probability.PMF.sum_le_affine _ fun α => by
    simpa only [Real.sqrt_mul hk, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
      hle (α • F.generator d)).trans ?_
  rw [Real.sqrt_mul hk]
  have hle' := Real.le_sqrt_of_sq_le hsq
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] at hle'
  gcongr

private theorem succProbability_simExtractGame_le_oneWay
    (admissible : F.Carrier d → F.Carrier d → Bool)
    (ext : F.Carrier d → PMF (Option (F.Carrier d × ZMod (F.order d))))
    (hmsg : ∀ u y w, some (y, w) ∈ (ext u).support → admissible u y = true → y = u) :
    Game.succProbability
        ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
          fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y) (admissible p.2)
            (ext p.2)) ≤
      Game.succProbability (oneWayGame (schnorrKeyGen (F.generator d))
        (fun α u => α • F.generator d = u)
        (fun u => (ext u).map fun r => (r.map Prod.snd).getD 0)) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [oneWayGame, fiatShamirNIZKSimExtractGame, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨α, u⟩ _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun r hr => ?_
  rcases r with _ | ⟨y, w⟩
  · simp
  · by_cases hadm : admissible u y = true
    · have hyu := hmsg u y w hr hadm
      subst hyu
      simp [hadm]
    · simp [hadm]

end HandlerTransport

/-! ### Concrete single-parameter bounds -/

section ConcreteBounds

variable {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
  (c e keyC keyD : ℕ) (description : ℕ → F.Desc) (width : ℕ → ℕ)
  (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
  (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
  (hkey : ∀ u : F.Carrier (description n),
    (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
  (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
    ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) s)

private theorem runWith_savedCoins_decode {Store : Type}
    (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (pk : List Bool) (init : Store)
    (hpk : pk.length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) init =
      (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
            (encProd encUnary encBits (n, pk))) init) :
    ProbOracleComp.runWith oracle (prover pk) init =
      (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        OracleComp.runWith oracle
          (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
            (op, word)) c e keyC keyD (n, pk, coins)) init := by
  have h := congrArg (PMF.map (Prod.map (Decoder.bits.pair Decoder.bits).decode id)) hrun
  simp only [PMF.map_bind, ← ProbOracleComp.runWith_map, Functor.map_map, Decoder.decode_enc,
    id_map'] at h
  rw [h]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [← ROMSignature.runWith_savedWordReplay machine c e keyC keyD (n, pk, coins) oracle init]
  simp only [savedWordReplay, savedRawWordReplay, hpk, ite_true]

private theorem post_schnorrNativeNIZKExt_eq (decodeOuter checkWitness : Bool)
    (handler : (q : (ZMod (F.order (description n)) × F.Carrier (description n)) ⊕
        (F.Carrier (description n) × Option (F.Carrier (description n)))) →
      StateT (ExtState F (description n) (width n)) PMF
        (NIZKDistinguisherSpec (ZMod (F.order (description n))) (F.Carrier (description n))
          (Option (F.Carrier (description n))) (BitString (width n))
          (ZMod (F.order (description n))) q))
    (u : F.Carrier (description n)) (coins : List Bool) :
    let d := description n
    let m := width n
    ((OracleComp.interpret handler
      (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m checkWitness q.1 q.2)
        (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c e keyC keyD (n, F.encode d u, coins)))).run
        ([], [])).bind (F.schnorrNativeNIZKPost d decodeOuter (F.encode d u)) =
    ((OracleComp.interpret handler
      (F.decodeNIZKOutput d decodeOuter u <$>
        savedWordReplay machine (F.schnorrNIZKSimRoute d m checkWitness) c e keyC keyD
          (n, F.encode d u, coins))).run ([], [])).bind fun ((y, prf), (cache, proved)) =>
        ((OracleComp.interpret (ROMSignature.oracle (BitString m))
          (fiatShamirNIZKVerify (F.schnorrOptSigma d hm) y prf)).run cache).bind
            fun (acc, _) =>
              PMF.pure ((if decodeOuter then decide (y = u) else true) && acc &&
                !@List.contains _ instBEqOfDecidableEq proved (y, prf.1)) := by
  dsimp only
  conv_rhs =>
    rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, StateT.run_map,
      PMF.monad_map_eq_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ((a, b), (cache, proved)) => ?_)
  simp only [schnorrNativeNIZKPost, decodeNIZKOutput, fiatShamirNIZKVerify,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map,
    PMF.bind_map, Function.comp_def]
  have hct (pt : F.Carrier (description n) × Option (F.Carrier (description n))) :
      proved.contains pt = @List.contains _ instBEqOfDecidableEq proved pt :=
    Bool.eq_iff_iff.mpr (by simp)
  cases decodeOuter with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, F.decode_encode, Bool.true_and]
    cases ht : F.decode (description n) a with
    | none => simp [PMF.bind_const]
    | some t =>
      refine congrArg (PMF.bind _) (funext fun (ch, _) => congrArg PMF.pure ?_)
      rw [← hct, ← ht, F.schnorrOptSigma_verify_decode]
      simp [DecodablePrimeOrderGroupFamily.isElem, ht]
  | true =>
    simp only [↓reduceIte]
    cases hy : F.decode (description n) a with
    | none => simp [PMF.bind_const]
    | some y =>
      cases ht : F.decode (description n) ((Decoder.bits.pair Decoder.bits).decode b).1 with
      | none => simp [PMF.bind_const]
      | some t =>
        refine congrArg (PMF.bind _) (funext fun (ch, _) => congrArg PMF.pure ?_)
        rw [← hct, ← ht, F.schnorrOptSigma_verify_decode, F.encode_eq_of_decode_eq_some hy]
        exact Bool.eq_iff_iff.mpr
          (by simp [DecodablePrimeOrderGroupFamily.isElem, ht, (F.encode_injective _).eq_iff])

private theorem msg_of_mem_support_simExtract [Fintype (F.Carrier (description n))]
    (checkWitness : Bool)
    (valid : ZMod (F.order (description n)) → F.Carrier (description n) → Bool)
    (u y : F.Carrier (description n)) (w : ZMod (F.order (description n)))
    (hr : some (y, w) ∈ (fiatShamirNIZKSimExtract (F.schnorrOptSigma (description n) hm)
      (F.schnorrOptSampledSimulate n (description n)) (F.schnorrOptExtract (description n) hm) valid
      (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false
        checkWitness u)
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).support) :
    y = u := by
  supp_cases hr [fiatShamirNIZKSimExtract, fiatShamirNIZKSimExtractWith, Probability.Forking.fork]
    with ⟨res, ⟨s, -, ans, ans', htap⟩, heq⟩
  rcases res with _ | ⟨j, ⟨⟨_, o⟩, _⟩, ⟨⟨_, o'⟩, _⟩⟩
  · simp at heq
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp only [Probability.Forking.onTapes] at htap
    generalize hfa : OracleComp.forkingAlgorithm (Classical.arbitrary _) _ _ s ans = fa at htap
    rcases fa with ⟨_ | j₀, ⟨_, out⟩, _⟩
    · simp at htap
    · dsimp only at htap
      split_ifs at htap
      simp only [Option.some.injEq, Prod.mk.injEq] at htap
      obtain ⟨-, ⟨⟨-, rfl⟩, -⟩, -⟩ := htap
      simp only [OracleComp.forkingAlgorithm, simForkingProg, ForkingReduction.program,
        schnorrNIZKSimProver, OracleComp.runWithAnswers_bind, OracleComp.interpret_map,
        StateT.run_map, OracleComp.runWithAnswers_map] at hfa
      generalize OracleComp.runWithAnswers (Classical.arbitrary _) _ (List.ofFn ans) = r at hfa
      rcases r with ⟨⟨_, st⟩, _⟩
      simp only [decodeNIZKOutput, Bool.false_eq_true, ↓reduceIte, ForkingReduction.finish,
        FiatShamirNIZK.check] at hfa
      split at hfa <;>
        (simp only [OracleComp.runWithAnswers_pure, OracleComp.runWithAnswers_map_query,
          ForkingReduction.verdict, Prod.mk.injEq] at hfa
         obtain ⟨-, ⟨-, ho⟩, -⟩ := hfa
         exact (congrArg ForkingReduction.Outcome.message ho).symm)

private noncomputable abbrev idealExtGame (decodeOuter checkWitness : Bool)
    (u : F.Carrier (description n)) : Game :=
  if checkWitness then
    fiatShamirNIZKRealExtGameOn (fun y => if decodeOuter then decide (y = u) else true)
      (F.schnorrOptSigma (description n) hm)
      (fun x y => decide (x • F.generator (description n) = y))
      (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) decodeOuter true u)
  else
    fiatShamirNIZKSimExtGameOn (fun y => if decodeOuter then decide (y = u) else true)
      (F.schnorrOptSigma (description n) hm) (F.schnorrOptSampledSimulate n (description n))
      (fun (_ : ZMod (F.order (description n))) _ => true)
      (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) decodeOuter false u)

include hm hkey hsaved

private theorem closeTo_schnorrNativeNIZKExt (decodeOuter checkWitness : Bool) :
    CloseTo (nativeExtGame F decodeOuter checkWitness n (description n) (width n) prover)
      ((schnorrKeyGen (F.generator (description n))).bind
        fun (p : ZMod (F.order (description n)) × F.Carrier (description n)) =>
          idealExtGame machine c e keyC keyD description width n hm decodeOuter checkWitness p.2)
      ((if checkWitness then
        (((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))
      else (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [show nativeExtGame F decodeOuter checkWitness n (description n) (width n) prover =
      (ProbComp.eval (F.schnorrSigKeyGen n (description n))).bind fun (pk, _) =>
        (ProbOracleComp.runWith (nativeExtHandler F checkWitness n (description n) (width n))
          (prover pk) ([], [])).bind (F.schnorrNativeNIZKPost (description n) decodeOuter pk) from
    by cases checkWitness <;> cases decodeOuter <;> rfl]
  refine (((F.closeTo_schnorrSigKeyGen n (description n)).symm.bind_left _).trans
    (show CloseTo _ _ (if checkWitness then savedCoinBudget c e keyC keyD n * (1 / 2 ^ n : ℝ≥0)
      else 0) from ?_)).mono ?_
  · simp only [schnorrIdealKeyGen, schnorrKeyGen, pmf_norm]
    peel_binds α
    rw [runWith_savedCoins_decode machine c e keyC keyD prover n _ _ ([], [])
        (hkey _) (hsaved _ (hkey _) _ _ _), PMF.bind_bind]
    cases checkWitness <;>
      simp only [nativeExtHandler, idealExtGame, Bool.false_eq_true, ↓reduceIte,
        fiatShamirNIZKRealExtGameOn, fiatShamirNIZKSimExtGameOn, schnorrNIZKSimProver, pmf_norm] <;>
      refine CloseTo.bind_right _ fun coins _ => ?_
    · rw [runWith_schnorrNIZKSimHandler _ n,
        post_schnorrNativeNIZKExt_eq machine c e keyC keyD description width n hm
          decodeOuter false _ _ coins]
      exact CloseTo.refl _
    · rw [← post_schnorrNativeNIZKExt_eq machine c e keyC keyD description width n hm decodeOuter
        true _ _ coins, ← runWith_schnorrNIZKRealHandler_ideal _ hm]
      exact (closeTo_runWith_schnorrNIZKRealHandler _ n (isQueryBounded_savedWordReplay machine _
        (fun _ _ => IsCostBounded.query _) c e keyC keyD n _ coins) ([], [])).bind_left _
  · cases checkWitness <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · exact le_rfl
    · exact le_of_eq (by
        push_cast
        ring)

private theorem succProbability_schnorrNativeNIZKExt_step (decodeOuter checkWitness : Bool)
    (G_dl : Game)
    (ext : F.Carrier (description n) →
      PMF (Option (F.Carrier (description n) × ZMod (F.order (description n)))))
    (hpt : ∀ u : F.Carrier (description n),
      let B := savedCoinBudget c e keyC keyD n
      (Game.succProbability (idealExtGame machine c e keyC keyD description width n hm
        decodeOuter checkWitness u) : ℝ) ≤
        (if checkWitness then
          (B : ℝ) * (B + B) / F.order (description n) + B / 2 ^ n + (B + 1) / 2 ^ width n
        else (B + 1 : ℝ) / 2 ^ width n) +
          √((B + 1) * (Game.succProbability (fiatShamirNIZKSimExtractGame
            (fun α y => α • F.generator (description n) = y)
            (fun y => if decodeOuter then decide (y = u) else true) (ext u)) : ℝ)))
    (hmsg : ∀ u y w, some (y, w) ∈ (ext u).support →
      (if decodeOuter then decide (y = u) else true) = true → y = u)
    (hdl : G_dl = oneWayGame (schnorrKeyGen (F.generator (description n)))
      (fun α u => α • F.generator (description n) = u)
      (fun u => (ext u).map fun r => (r.map Prod.snd).getD 0)) :
    let B := savedCoinBudget c e keyC keyD n
    (Game.succProbability (nativeExtGame F decodeOuter checkWitness n (description n) (width n)
        prover) : ℝ) ≤
      (if checkWitness then
        (B : ℝ) * (B + B) / 2 ^ width n + B / 2 ^ n + (B + 1) / 2 ^ width n +
          √((B + 1) * (Game.succProbability G_dl : ℝ)) + (B + 1) / 2 ^ n
      else
        (B + 1 : ℝ) / 2 ^ width n + √((B + 1) * (Game.succProbability G_dl : ℝ)) + 1 / 2 ^ n) := by
  subst hdl
  let d := description n
  let m := width n
  let B := savedCoinBudget c e keyC keyD n
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr
    (succProbability_simExtractGame_le_oneWay d
      (fun u y => if decodeOuter then decide (y = u) else true) ext hmsg))
    (by positivity : (0 : ℝ) ≤ B + 1))
  have hworld := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp (closeTo_schnorrNativeNIZKExt machine c e keyC keyD
      description width prover n hm hkey hsaved decodeOuter checkWitness)))
  have havg := game_bind_schnorrKeyGen_le_add_sqrt d
    (idealExtGame machine c e keyC keyD description width n hm decodeOuter checkWitness)
    (fun u => fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y)
      (fun y => if decodeOuter then decide (y = u) else true) (ext u)) _ (B + 1) (by positivity) hpt
  cases checkWitness
  · simp only [Bool.false_eq_true, ↓reduceIte, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
      NNReal.coe_ofNat] at hworld havg ⊢
    linarith
  · have hq : (B * (B + B) : ℝ) / F.order d ≤ (B * (B + B) : ℝ) / 2 ^ m :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hm)
    simp only [↓reduceIte, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one, mul_one_div] at hworld havg ⊢
    linarith

/-- Quantitative single-parameter witness-gated real-prove extraction bound for
`schnorrNativeNIZKRealExtGameOn` in terms of `schnorrNIZKSimExtractor`. -/
theorem succProbability_schnorrNativeNIZKRealExtGameOn_bound :
    (Game.succProbability
      (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) prover) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        savedCoinBudget c e keyC keyD n / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimExtractor machine c e keyC keyD width) n)) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n :=
  succProbability_schnorrNativeNIZKExt_step machine c e keyC keyD description width prover n hm
    hkey hsaved true true _ _
    (fun u => by
      simpa only [idealExtGame, ↓reduceIte, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div] using
        succProbability_fiatShamirNIZKRealExtGameOn_le_of_closeTo
          (fun _ _ hv => of_decide_eq_true hv) (F.schnorrOptSigma_specialSoundness _ hm)
          (F.schnorrOptSigma_specialHVZK _ hm)
          (F.schnorrOptSigma_unpredictableCommitments _ hm)
          (fun _ y _ => F.closeTo_simulateConversation_schnorrOptSampledSimulate n _ hm y)
          (F.schnorrOptSampledSimCoinSource n _ (width n)) (fun y => decide (y = u))
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n _ (width n) true true u))
    (fun _ _ _ _ hadm => of_decide_eq_true (by simpa using hadm))
    (discreteLogGame_schnorrNIZKSimExtractor machine c e keyC keyD width description n hm)

/-- Quantitative single-parameter witness-gated real-prove extraction bound for
`schnorrNativeNIZKRealExtGame` in terms of `schnorrNIZKSimPiExtractor`. -/
theorem succProbability_schnorrNativeNIZKRealExtGame_bound :
    (Game.succProbability
      (F.schnorrNativeNIZKRealExtGame n (description n) (width n) prover) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        savedCoinBudget c e keyC keyD n / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width) n)) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n := by
  let _ : Fintype (F.Carrier (description n)) :=
    Fintype.ofBijective _ (F.smul_generator_bijective (description n))
  exact succProbability_schnorrNativeNIZKExt_step machine c e keyC keyD description width prover n
    hm hkey hsaved false true _ _
    (fun u => by
      simpa only [idealExtGame, fiatShamirNIZKRealExtGame, Bool.false_eq_true, ↓reduceIte,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_natCast,
        NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div] using
        succProbability_fiatShamirNIZKRealExtGame_le_of_closeTo
          (fun _ _ hv => of_decide_eq_true hv) (F.schnorrOptSigma_specialSoundness _ hm)
          (F.schnorrOptSigma_specialHVZK _ hm)
          (F.schnorrOptSigma_unpredictableCommitments _ hm)
          (fun _ y _ => F.closeTo_simulateConversation_schnorrOptSampledSimulate n _ hm y)
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n _ (width n) false true u))
    (fun u y w hr _ => msg_of_mem_support_simExtract machine c e keyC keyD description width n hm
      true _ u y w hr)
    (discreteLogGame_schnorrNIZKSimPiExtractor machine c e keyC keyD width description n hm)

/-- Quantitative single-parameter witness-free adaptive simulation-extractability bound for
`schnorrNativeNIZKSimExtGameOn` in terms of `schnorrNIZKSimExtExtractor`. -/
theorem succProbability_schnorrNativeNIZKSimExtGameOn_bound :
    (Game.succProbability
      (F.schnorrNativeNIZKSimExtGameOn n (description n) (width n) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimExtExtractor machine c e keyC keyD width) n)) +
        1 / 2 ^ n :=
  succProbability_schnorrNativeNIZKExt_step machine c e keyC keyD description width prover n hm
    hkey hsaved true false _ _
    (fun u => by
      simpa only [idealExtGame, Bool.false_eq_true, ↓reduceIte, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        succProbability_fiatShamirNIZKSimExtGameOn_le (F.schnorrOptSigma_specialSoundness _ hm)
          (F.schnorrOptSampledSimCoinSource n _ (width n)) (fun _ _ => true)
          (fun y => decide (y = u))
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n _ (width n) true false u))
    (fun _ _ _ _ hadm => of_decide_eq_true (by simpa using hadm))
    (discreteLogGame_schnorrNIZKSimExtExtractor machine c e keyC keyD width description n hm)

/-- Quantitative single-parameter witness-free adaptive simulation-extractability bound for
`schnorrNativeNIZKSimExtGame` in terms of `schnorrNIZKSimExtPiExtractor`. -/
theorem succProbability_schnorrNativeNIZKSimExtGame_bound :
    (Game.succProbability
      (F.schnorrNativeNIZKSimExtGame n (description n) (width n) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width) n)) +
        1 / 2 ^ n := by
  let _ : Fintype (F.Carrier (description n)) :=
    Fintype.ofBijective _ (F.smul_generator_bijective (description n))
  exact succProbability_schnorrNativeNIZKExt_step machine c e keyC keyD description width prover n
    hm hkey hsaved false false _ _
    (fun u => by
      simpa only [idealExtGame, fiatShamirNIZKSimExtGame, Bool.false_eq_true, ↓reduceIte,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        succProbability_fiatShamirNIZKSimExtGame_le (F.schnorrOptSigma_specialSoundness _ hm)
          (fun _ _ => true)
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n _ (width n) false false u))
    (fun u y w hr _ =>
      msg_of_mem_support_simExtract machine c e keyC keyD description width n hm
        false _ u y w hr)
    (discreteLogGame_schnorrNIZKSimExtPiExtractor machine c e keyC keyD width description n hm)

end ConcreteBounds

/-! ### Asymptotic `F.DiscreteLog` security -/

section Asymptotic

variable {description : ℕ → F.Desc}
  (hDL : F.DiscreteLog fun n => PMF.pure (description n))
  (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
  {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
  (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
  (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
  {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
  (hprover : IsOraclePPT (encProd encBits encBits) prover)

private theorem negligible_schnorrNativeNIZK_of_step {P : ℕ → ℝ≥0}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (hprover : IsOraclePPT (encProd encBits encBits) prover)
    (hstep : ∀ {k : ℕ} {Control : Type} [Finite Control]
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      (∀ n (u : F.Carrier (description n)),
        (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD) →
      (∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
        ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
          ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover n pk) s =
            (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
              ProbOracleComp.runWith oracle
                (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                  (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                  (encProd encUnary encBits (n, pk))) s) →
      PolynomiallyBounded (savedCoinBudget c e keyC keyD) →
      Negligible P) :
    Negligible P := by
  obtain ⟨cE, dE, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨keyC, keyD, hpoly⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => cE * ((F.encDesc (description n)).length + 1) ^ dE by
      fun_prop)
  have hkey : ∀ n (u : F.Carrier (description n)),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD :=
    fun n u => (henc (description n) u).trans (hpoly n)
  obtain ⟨k, Control, _, machine, c, e, -, -, hrun⟩ :=
    hprover.exists_savedCoins_of_length_le keyC keyD
  exact hstep machine c e keyC keyD hkey hrun (polynomiallyBounded_savedCoinBudget c e keyC keyD)

include hDL hdescription hwidth hwq hchallenge hprover

/-- Asymptotic witness-gated real-prove extraction for `schnorrNativeNIZKRealExtGameOn` under
`F.DiscreteLog` (derived from [BonehShoup2023], Sections 20.3.4–20.3.5, and [BellareNeven2006],
Lemma 1; see `DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn` for witness-free
simulation-extractability). -/
theorem DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) (prover n)) := by
  refine negligible_schnorrNativeNIZK_of_step hdescription hprover
    fun machine c e keyC keyD hkey hrun hbudget => ?_
  have hbreak := hDL _ (F.isPPTOn_schnorrNIZKSimExtractor machine c e keyC keyD hwidth)
  have hstep := fun n => F.succProbability_schnorrNativeNIZKRealExtGameOn_bound machine c e keyC
    keyD description width (prover n) n (hwq n) (hkey n) (hrun n)
  negligible using hstep

/-- Asymptotic witness-gated real-prove extraction for `schnorrNativeNIZKRealExtGame` via lazy
two-pass `PMF.pi` simulation under `F.DiscreteLog` (derived from [BonehShoup2023], Sections
20.3.4–20.3.5, and [BellareNeven2006], Lemma 1; see
`DiscreteLog.negligible_schnorrNativeNIZKSimExtGame` for witness-free
simulation-extractability). -/
theorem DiscreteLog.negligible_schnorrNativeNIZKRealExtGame :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKRealExtGame n (description n) (width n) (prover n)) := by
  refine negligible_schnorrNativeNIZK_of_step hdescription hprover
    fun machine c e keyC keyD hkey hrun hbudget => ?_
  have hbreak := hDL _ (F.isPPTOn_schnorrNIZKSimPiExtractor machine c e keyC keyD hwidth)
  have hstep := fun n => F.succProbability_schnorrNativeNIZKRealExtGame_bound machine c e keyC
    keyD description width (prover n) n (hwq n) (hkey n) (hrun n)
  negligible using hstep

/-- Asymptotic witness-free adaptive simulation-extractability for `schnorrNativeNIZKSimExtGameOn`
under `F.DiscreteLog` (derived from [BonehShoup2023], Sections 20.3.4–20.3.5, and
[BellareNeven2006], Lemma 1). -/
theorem DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKSimExtGameOn n (description n) (width n) (prover n)) := by
  refine negligible_schnorrNativeNIZK_of_step hdescription hprover
    fun machine c e keyC keyD hkey hrun hbudget => ?_
  have hbreak := hDL _ (F.isPPTOn_schnorrNIZKSimExtExtractor machine c e keyC keyD hwidth)
  have hstep := fun n => F.succProbability_schnorrNativeNIZKSimExtGameOn_bound machine c e keyC
    keyD description width (prover n) n (hwq n) (hkey n) (hrun n)
  negligible using hstep

/-- Asymptotic witness-free adaptive simulation-extractability for `schnorrNativeNIZKSimExtGame`
via lazy two-pass `PMF.pi` simulation under `F.DiscreteLog` (derived from [BonehShoup2023],
Sections 20.3.4–20.3.5, and [BellareNeven2006], Lemma 1). -/
theorem DiscreteLog.negligible_schnorrNativeNIZKSimExtGame :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKSimExtGame n (description n) (width n) (prover n)) := by
  refine negligible_schnorrNativeNIZK_of_step hdescription hprover
    fun machine c e keyC keyD hkey hrun hbudget => ?_
  have hbreak := hDL _ (F.isPPTOn_schnorrNIZKSimExtPiExtractor machine c e keyC keyD hwidth)
  have hstep := fun n => F.succProbability_schnorrNativeNIZKSimExtGame_bound machine c e keyC keyD
    description width (prover n) n (hwq n) (hkey n) (hrun n)
  negligible using hstep

end Asymptotic

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
