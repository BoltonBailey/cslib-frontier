/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Module-mode client tests for strict-PPT UC Coin Tossing

Exercises concrete bit-level round-trips and off-image fallback decoding for all four certified
word ports (`coinTossPartyPort`, `coinTossBackPort`, `coinTossIdealNetPort`,
`coinTossRealNetPort`), instantiates `coinTossSimCertificate`, `coinTossSim_isReplyBounded`,
`coinTossSim_boundedState`, `isPPT_compSim_coinTossSim`, `eval_exec_coinToss_compSim_eq`,
`coinToss_witness`, and `coinToss_emulatesOn` with both `dummyAdversary` (at
`ctl := coinTossRealNetPort`) and a concrete stateful non-dummy strict-PPT scheduler adversary (at
a `Bool` control port), and checks non-vacuous fair-coin execution (`2⁻¹` probability for both
`some (.coin false)` and `some (.coin true)`) for honest-party (`C = ∅`) strict-PPT environments
(#8377, #5293).
-/

public section

namespace CslibFrontierTests.Crypto.UCCoinTossingPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

private abbrev RealNetQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev RealNetR := RoutedNetR CoinTossOutput CoinTossFullNetR

/-! ### 1. Concrete bit-level encodings, round-trips, and off-image fallbacks -/

-- Universal round-trip laws on every port.
example (q₁ : Fin 2 × CoinTossInput) (r₁ : Option CoinTossOutput)
    (q₂ : CoinTossBackdoor) (r₂ : Option CoinTossStatus)
    (q₃ : RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (r₃ : RoutedNetR CoinTossOutput (Option CoinTossStatus))
    (q₄ : RealNetQ) (r₄ : RealNetR) :
    coinTossPartyPort.queryDecoder.decode (coinTossPartyPort.query q₁) = q₁ ∧
    coinTossPartyPort.replyDecoder.decode (coinTossPartyPort.reply r₁) = r₁ ∧
    coinTossBackPort.queryDecoder.decode (coinTossBackPort.query q₂) = q₂ ∧
    coinTossBackPort.replyDecoder.decode (coinTossBackPort.reply r₂) = r₂ ∧
    coinTossIdealNetPort.queryDecoder.decode (coinTossIdealNetPort.query q₃) = q₃ ∧
    coinTossIdealNetPort.replyDecoder.decode (coinTossIdealNetPort.reply r₃) = r₃ ∧
    coinTossRealNetPort.queryDecoder.decode (coinTossRealNetPort.query q₄) = q₄ ∧
    coinTossRealNetPort.replyDecoder.decode (coinTossRealNetPort.reply r₄) = r₄ :=
  ⟨coinTossPartyPort.queryDecoder.decode_enc q₁,
   coinTossPartyPort.replyDecoder.decode_enc r₁,
   coinTossBackPort.queryDecoder.decode_enc q₂,
   coinTossBackPort.replyDecoder.decode_enc r₂,
   coinTossIdealNetPort.queryDecoder.decode_enc q₃,
   coinTossIdealNetPort.replyDecoder.decode_enc r₃,
   coinTossRealNetPort.queryDecoder.decode_enc q₄,
   coinTossRealNetPort.replyDecoder.decode_enc r₄⟩

-- Explicit bit-level encodings and off-image fallback decoding for `coinTossPartyPort`.
example :
    coinTossPartyPort.query (0, .toss) = [false, false] ∧
    coinTossPartyPort.query (0, .query) = [false, true] ∧
    coinTossPartyPort.query (1, .toss) = [true, true, false, false] ∧
    coinTossPartyPort.query (1, .query) = [true, true, false, true] ∧
    coinTossPartyPort.queryDecoder.decode [] = (0, .toss) ∧
    coinTossPartyPort.queryDecoder.decode [true, true] = (1, .toss) ∧
    coinTossPartyPort.queryDecoder.decode [true, true, true, true, false, true] = (0, .query) ∧
    coinTossPartyPort.reply none = [] ∧
    coinTossPartyPort.reply (some .abort) = [true] ∧
    coinTossPartyPort.reply (some (.coin false)) = [true, true, false] ∧
    coinTossPartyPort.reply (some (.coin true)) = [true, true, true] ∧
    coinTossPartyPort.replyDecoder.decode [false] = some .abort ∧
    coinTossPartyPort.replyDecoder.decode [true, false] = some (.coin false) ∧
    coinTossPartyPort.replyDecoder.decode [true, true] = some (.coin false) := by
  decide

-- Explicit bit-level encodings and off-image fallback decoding for `coinTossBackPort`.
example :
    coinTossBackPort.query .query = [] ∧
    coinTossBackPort.query .deliver0 = [true, false, false] ∧
    coinTossBackPort.query .deliver1 = [true, false, true] ∧
    coinTossBackPort.query .abort0 = [true, true, false] ∧
    coinTossBackPort.query .abort1 = [true, true, true] ∧
    coinTossBackPort.queryDecoder.decode [false] = .deliver0 ∧
    coinTossBackPort.queryDecoder.decode [true] = .deliver0 ∧
    coinTossBackPort.queryDecoder.decode [true, true] = .abort0 ∧
    coinTossBackPort.reply none = [] ∧
    coinTossBackPort.reply (some ⟨false, false, none⟩) =
      [true, true, false, false, true, false, false] ∧
    coinTossBackPort.reply (some ⟨true, false, some true⟩) =
      [true, true, true, false, true, false, false, true, true] ∧
    coinTossBackPort.replyDecoder.decode [false] = some ⟨false, false, none⟩ ∧
    coinTossBackPort.replyDecoder.decode [true] = some ⟨false, false, none⟩ := by
  decide

-- Explicit bit-level checks and off-image fallbacks for `coinTossIdealNetPort`.
example :
    coinTossIdealNetPort.query (.inl (0, .toss)) = [false, false, false] ∧
    coinTossIdealNetPort.query (.inl (1, .query)) = [false, true, true, false, true] ∧
    coinTossIdealNetPort.query (.inr .query) = [true] ∧
    coinTossIdealNetPort.query (.inr .deliver0) = [true, true, false, false] ∧
    coinTossIdealNetPort.query (.inr .abort1) = [true, true, true, true] ∧
    coinTossIdealNetPort.queryDecoder.decode [] = .inl (0, .toss) ∧
    coinTossIdealNetPort.queryDecoder.decode [true, false] = .inr .deliver0 ∧
    coinTossIdealNetPort.reply (.inl none) = [false] ∧
    coinTossIdealNetPort.reply (.inl (some (.coin true))) = [false, true, true, true] ∧
    coinTossIdealNetPort.reply (.inr none) = [true] ∧
    coinTossIdealNetPort.reply (.inr (some ⟨true, true, some false⟩)) =
      [true, true, true, true, false, true, true, false, true, false] ∧
    coinTossIdealNetPort.replyDecoder.decode [] = .inl none ∧
    coinTossIdealNetPort.replyDecoder.decode [true, false] = .inr (some ⟨false, false, none⟩) := by
  decide

-- Explicit bit-level query checks and off-image fallbacks for `coinTossRealNetPort`.
example :
    coinTossRealNetPort.query (.inl (0, .toss)) = [false, false, false] ∧
    coinTossRealNetPort.query (.inr (.inl .readBit)) = [true, false] ∧
    coinTossRealNetPort.query (.inr (.inl (.deliverBit false))) =
      [true, false, true, false, false] ∧
    coinTossRealNetPort.query (.inr (.inl (.deliverBit true))) = [true, false, true, false, true] ∧
    coinTossRealNetPort.query (.inr (.inl .abort0)) = [true, false, true, true, false] ∧
    coinTossRealNetPort.query (.inr (.inl .abort1)) = [true, false, true, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .commit false)))) =
      [true, true, false, false, false, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .commit true)))) =
      [true, true, false, false, false, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .openCom)))) =
      [true, true, false, false, true, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (1, .query)))) =
      [true, true, false, true, true, false, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .query))) = [true, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit))) =
      [true, true, true, true, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))) = [true, true, true, true, true] ∧
    coinTossRealNetPort.queryDecoder.decode [] = .inl (0, .toss) ∧
    coinTossRealNetPort.queryDecoder.decode [true] = .inr (.inl .readBit) ∧
    coinTossRealNetPort.queryDecoder.decode [true, true] = .inr (.inr (.inl (0, .commit false))) ∧
    coinTossRealNetPort.queryDecoder.decode [true, true, true, false] =
      .inr (.inr (.inr .deliverCommit)) := by
  repeat first | apply And.intro | rfl

-- Explicit bit-level reply checks and off-image fallbacks for `coinTossRealNetPort`.
example :
    coinTossRealNetPort.reply (.inl none) = [false] ∧
    coinTossRealNetPort.reply (.inl (some .abort)) = [false, true] ∧
    coinTossRealNetPort.reply (.inl (some (.coin true))) = [false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inl .ack)) = [true, false] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg none))) = [true, false, true] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg (some false)))) =
      [true, false, true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg (some true)))) =
      [true, false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl none))) = [true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some .receipt)))) = [true, true, false, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some (.opened false))))) =
      [true, true, false, true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some (.opened true))))) =
      [true, true, false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr none))) = [true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr (some .receipt)))) = [true, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr (some (.opened true))))) =
      [true, true, true, true, true, true] ∧
    coinTossRealNetPort.replyDecoder.decode [] = .inl none ∧
    coinTossRealNetPort.replyDecoder.decode [true] = .inr (.inl .ack) ∧
    coinTossRealNetPort.replyDecoder.decode [true, true] = .inr (.inr (.inl none)) ∧
    coinTossRealNetPort.replyDecoder.decode [true, true, true, false] =
      .inr (.inr (.inr (some .receipt))) := by
  repeat first | apply And.intro | rfl

/-! ### 2. Concrete non-dummy strict-PPT adversary and honest environments (`C = ∅`) -/

private def bitCtlPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def extractBit : RealNetR → Bool
  | .inr (.inl (.bitMsg (some b))) => b
  | _ => false

private def isCoin (target : Bool) : Option CoinTossOutput → Bool
  | some (.coin b) => b == target
  | _ => false

/-- Stateful non-dummy real adversary over `bitCtlPort`: on `false`, schedules the complete honest
Blum message sequence and caches receiver `1`'s bit; on `true`, returns the cached bit. -/
private def scheduleAdv :
    ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Bool Bool :=
  fun _ _ => {
    State := Bool
    init := pure false
    handle q s :=
      if q then
        pure (s, s)
      else do
        let _ ← queryNet (.inr (.inr (.inr .deliverCommit)))
        let r ← queryNet (.inr (.inl .readBit))
        let b := extractBit r
        let _ ← queryNet (.inr (.inl (.deliverBit b)))
        let _ ← queryNet (.inr (.inr (.inr .deliverOpen)))
        return (b, b) }

private def scheduleEnv (target : Bool) : Environment 2 CoinTossInput CoinTossOutput Bool Bool :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv false
    let o0 ← queryParty 0 .query
    return isCoin target o0

private def honestDummyEnv (target : Bool) :
    Environment 2 CoinTossInput CoinTossOutput RealNetQ RealNetR :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv (.inr (.inr (.inr .deliverCommit)))
    let r ← queryAdv (.inr (.inl .readBit))
    let b := extractBit r
    let _ ← queryAdv (.inr (.inl (.deliverBit b)))
    let _ ← queryAdv (.inr (.inr (.inr .deliverOpen)))
    let o0 ← queryParty 0 .query
    return isCoin target o0

private abbrev chParty : Unit ⊕ Unit := .inl ()
private abbrev chAdv : Unit ⊕ Unit := .inr ()

private theorem finite_realNetR : Finite RealNetR := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossNetR := finite_coinTossNetR
  have : Finite CommitmentOutput := finite_commitmentOutput
  infer_instance

private theorem isPPT_constQuery {Op α : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} (op : Op) (req : List Bool) {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) :
    IsOraclePPTOn (Operation := Op) encIn encBits
      (fun a => List.take (lim a) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)) :=
  IsOraclePPTOn.query_take op
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encBits) req) hlim

private theorem isPPT_ignoreThen {Op α β : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (op : Op) (req : List Bool) {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) {k : α → WordOracleComp Op β}
    (hk : IsOraclePPTOn (Operation := Op) encIn encOut k) :
    IsOraclePPTOn (Operation := Op) encIn encOut (fun a => do
      let _ ← List.take (lim a) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)
      k a) :=
  (isPPT_constQuery op req hlim).bind_with (hk.preprocess (ComputableInPolyTime.fst encIn encBits))

private theorem scheduleAdv_isPPT : scheduleAdv.IsPPT coinTossRealNetPort bitCtlPort := by
  have : Finite RealNetR := finite_realNetR
  let CallT := PPTParam 2 × (Unit × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime (fun x : CallT => x.1.replyBound) encCall encUnary := by
    unfold CallT encCall encHandlerCall; fun_prop
  have hq : ComputableInPolyTime (fun x : CallT => Decoder.bool.decode x.2.1.2) encCall encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold CallT encCall encHandlerCall; fun_prop)
  have hs : ComputableInPolyTime (fun x : CallT => Decoder.bool.decode x.2.2) encCall encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold CallT encCall encHandlerCall; fun_prop)
  have hextract : ComputableInPolyTime
      (fun w : List Bool => extractBit (coinTossRealNetPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite extractBit).comp
      coinTossRealNetPort.replyDecoder.computableInPolyTime
  have hlim' : ComputableInPolyTime (fun p : CallT × Bool => p.1.1.replyBound)
      (encPair encCall encBool) encUnary :=
    hlim.comp (ComputableInPolyTime.fst encCall encBool)
  let cont : CallT → Bool → WordOracleComp Unit (List Bool × List Bool) := fun x b => do
    let _ ← List.take x.1.replyBound <$> ProbOracleComp.query
      ((), coinTossRealNetPort.query (.inr (.inl (.deliverBit b))))
    let _ ← List.take x.1.replyBound <$> ProbOracleComp.query
      ((), coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))))
    return (encBool b, encBool b)
  have hCont : IsOraclePPTOn (Operation := Unit) (encPair encCall encBool)
      (encPair encBits encBits) (fun p => cont p.1 p.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := Prod.snd)
      (branch := fun b p => cont p.1 b) (ComputableInPolyTime.snd encCall encBool) fun b =>
        isPPT_ignoreThen () (coinTossRealNetPort.query (.inr (.inl (.deliverBit b)))) hlim' <|
          isPPT_ignoreThen () (coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen)))) hlim' <|
            (ComputableInPolyTime.const (encIn := encPair encCall encBool)
              (encOut := encPair encBits encBits) (encBool b, encBool b)).isPPTOn.isOraclePPTOn
                (Operation := Unit) |>.congr fun _ _ _ _ => rfl
  let hRead := (isPPT_constQuery () (coinTossRealNetPort.query (.inr (.inl .readBit))) hlim).map
    hextract
  have hFalse := isPPT_ignoreThen ()
    (coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit)))) hlim
    (hRead.bind_with (second := cont) hCont)
  have hTrue : IsOraclePPTOn (Operation := Unit) encCall (encPair encBits encBits)
      (fun x => pure (encBool (Decoder.bool.decode x.2.2), encBool (Decoder.bool.decode x.2.2))) :=
    ((hs.encoding_comp.prod hs.encoding_comp).isPPTOn.isOraclePPTOn (Operation := Unit)).congr
      fun _ _ _ _ => rfl
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    normalize := Decoder.bool.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
    handle := (IsOraclePPTOn.cond hq hTrue hFalse).congr fun x _ _ _ => by
      dsimp only [wordHandle]
      erw [ProbOracleComp.runWith_map]
      cases hqb : Decoder.bool.decode x.2.1.2 <;>
        (simp only [hqb, ↓reduceIte, Bool.false_eq_true, cont, scheduleAdv, bitCtlPort,
          StateT.run, ProbOracleComp.lowerWith, WordInterface.net, WordInterface.lowerQuery,
          queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
          PMF.bind_map, Function.comp_def]
         rfl)
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ r hr := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact le_rfl }⟩

private theorem scheduleEnv_isPPT (target : Bool) :
    (scheduleEnv target).IsPPT coinTossPartyPort bitCtlPort := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hcoin : ComputableInPolyTime
      (fun w : List Bool => isCoin target (coinTossPartyPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (isCoin target)).comp
      coinTossPartyPort.replyDecoder.computableInPolyTime
  have hprog :=
    isPPT_ignoreThen chParty (coinTossPartyPort.query (0, .toss)) hlim <|
      isPPT_ignoreThen chParty (coinTossPartyPort.query (1, .toss)) hlim <|
        isPPT_ignoreThen chAdv (bitCtlPort.query false) hlim <|
          (isPPT_constQuery chParty (coinTossPartyPort.query (0, .query)) hlim).map hcoin
  exact hprog.congr fun _ _ _ _ => by
    simp [scheduleEnv, chParty, chAdv, queryParty, queryAdv, ProbOracleComp.lowerWith,
      WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]

private theorem honestDummyEnv_isPPT (target : Bool) :
    (honestDummyEnv target).IsPPT coinTossPartyPort coinTossRealNetPort := by
  have : Finite RealNetR := finite_realNetR
  have : Finite CoinTossOutput := finite_coinTossOutput
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hextract : ComputableInPolyTime
      (fun w : List Bool => extractBit (coinTossRealNetPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite extractBit).comp
      coinTossRealNetPort.replyDecoder.computableInPolyTime
  have hcoin : ComputableInPolyTime
      (fun w : List Bool => isCoin target (coinTossPartyPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (isCoin target)).comp
      coinTossPartyPort.replyDecoder.computableInPolyTime
  have hlim' : ComputableInPolyTime (fun p : EnvParam × Bool => p.1.replyBound)
      (encPair encEnvParam encBool) encUnary :=
    hlim.comp (ComputableInPolyTime.fst encEnvParam encBool)
  let cont : EnvParam → Bool → WordOracleComp (Unit ⊕ Unit) Bool := fun e b => do
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (chAdv, coinTossRealNetPort.query (.inr (.inl (.deliverBit b))))
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (chAdv, coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))))
    (fun w => isCoin target (coinTossPartyPort.replyDecoder.decode w)) <$>
      (List.take e.replyBound <$> ProbOracleComp.query
        (chParty, coinTossPartyPort.query (0, .query)))
  have hCont : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encPair encEnvParam encBool) encBool
      (fun p => cont p.1 p.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := Prod.snd)
      (branch := fun b p => cont p.1 b) (ComputableInPolyTime.snd encEnvParam encBool) fun b =>
        isPPT_ignoreThen chAdv (coinTossRealNetPort.query (.inr (.inl (.deliverBit b)))) hlim' <|
          isPPT_ignoreThen chAdv
            (coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen)))) hlim' <|
            (isPPT_constQuery chParty (coinTossPartyPort.query (0, .query)) hlim').map hcoin
  let hRead := (isPPT_constQuery chAdv
    (coinTossRealNetPort.query (.inr (.inl .readBit))) hlim).map hextract
  have hprog :=
    isPPT_ignoreThen chParty (coinTossPartyPort.query (0, .toss)) hlim <|
      isPPT_ignoreThen chParty (coinTossPartyPort.query (1, .toss)) hlim <|
        isPPT_ignoreThen chAdv
          (coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit)))) hlim
          (hRead.bind_with (second := cont) hCont)
  exact hprog.congr fun _ _ _ _ => by
    simp [honestDummyEnv, cont, chParty, chAdv, queryParty, queryAdv, ProbOracleComp.lowerWith,
      WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]

private theorem absorb_scheduleEnv (target : Bool) :
    absorbAdversary (∅ : Finset (Fin 2)) scheduleAdv (scheduleEnv target) =
      honestDummyEnv target := by
  funext κ z
  simp only [absorbAdversary, scheduleEnv, honestDummyEnv, scheduleAdv, liftAdversary,
    Machine.link, Machine.liftRight, queryParty, queryAdv, queryNet, StateT.run,
    ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc,
    map_pure]
  rfl

private theorem eval_honestDummyEnv (target : Bool) (κ : ℕ) (z : List Bool) :
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestDummyEnv target) κ z).eval true =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [eval_exec_coinToss_eq, eval_exec_fcoin_coinTossSim]
  simp only [honestDummyEnv, queryParty, queryAdv, extractBit, isCoin,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    coinTossIdealStep_inl, coinTossIdealStep_inr_inr,
    runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inr,
    pollFcoin, coinTossSim, simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
    CommitmentState.applyDeliverCommit, CommitmentState.applyDeliverOpen, fcoin, StateT.run,
    CommitmentState.committed, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, Finset.notMem_empty,
    not_false_eq_true, ↓reduceIte, decide_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Bool.and_true, Bool.or_true, Bool.false_or, Option.bind_some,
    Option.getD_some, Option.map_some, Option.isNone_none, show (1 : Fin 2) ≠ 0 by decide,
    and_self, false_or, eq_self, Function.comp_def]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases target <;> simp [PMF.pure_apply]

/-! ### 3. End-to-end instantiation of `coinToss_emulatesOn` and certificates -/

-- Direct check of `coinTossSimCertificate` bounds, `compSim` closure, and the `handle true`
-- cache-read branch of `scheduleAdv` from an arbitrary supplied state bit `b`.
example (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossSimState) (b : Bool) :
    ((coinTossSimCertificate.codec κ C).enc s).length ≤ 25 ∧
    Machine.IsReplyBounded coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) ∧
    (compSim coinTossSim scheduleAdv).IsPPT coinTossIdealNetPort bitCtlPort ∧
    ((scheduleAdv κ C).handle true).run b = pure (b, b) :=
  ⟨coinTossSim_boundedState κ C s, coinTossSim_isReplyBounded,
    isPPT_compSim_coinTossSim bitCtlPort scheduleAdv_isPPT, rfl⟩

-- Non-vacuous instantiation with `dummyAdversary` at `ctl := coinTossRealNetPort`, confirming
-- probability `2⁻¹` for both `some (.coin false)` and `some (.coin true)` under `C = ∅`.
example (target : Bool) (κ : ℕ) (z : List Bool) :
    (∃ S, Computational.Witness coinTossPartyPort coinTossRealNetPort
        (coinTossSource RealNetQ RealNetR) (coinTossTarget RealNetQ RealNetR)
        coinTossProtocol fcoin.toProtocol (dummyAdversary 2 RealNetQ RealNetR) S ∧
      (coinTossTarget RealNetQ RealNetR).Tests coinTossPartyPort coinTossRealNetPort S ∅
        (honestDummyEnv target) ∧
      Computational.Close
        (exec coinTossProtocol (dummyAdversary 2 RealNetQ RealNetR) ∅ (honestDummyEnv target))
        (exec fcoin.toProtocol S ∅ (honestDummyEnv target))) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestDummyEnv target) κ z).eval true =
      (2 : ℝ≥0∞)⁻¹ :=
  ⟨let hElig : (coinTossSource RealNetQ RealNetR).Eligible coinTossRealNetPort
      (dummyAdversary 2 RealNetQ RealNetR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 coinTossRealNetPort, trivial⟩
   let hTest : (coinTossSource RealNetQ RealNetR).Tests coinTossPartyPort coinTossRealNetPort
      (dummyAdversary 2 RealNetQ RealNetR) ∅ (honestDummyEnv target) :=
    ⟨honestDummyEnv_isPPT target, trivial⟩
   match coinToss_emulatesOn coinTossRealNetPort (dummyAdversary 2 RealNetQ RealNetR) hElig with
   | ⟨S, hW⟩ =>
     ⟨S, hW, hW.carry ∅ (honestDummyEnv target) hTest, hW.close ∅ (honestDummyEnv target) hTest⟩,
   eval_honestDummyEnv target κ z⟩

-- Existential instantiation of `coinToss_emulatesOn` with the non-dummy `scheduleAdv` at
-- `ctl := bitCtlPort` for both `target : Bool`.
example (target : Bool) :
    ∃ S, Computational.Witness coinTossPartyPort bitCtlPort
        (coinTossSource Bool Bool) (coinTossTarget Bool Bool)
        coinTossProtocol fcoin.toProtocol scheduleAdv S ∧
      (coinTossTarget Bool Bool).Eligible bitCtlPort S ∧
      (coinTossTarget Bool Bool).Tests coinTossPartyPort bitCtlPort S ∅ (scheduleEnv target) ∧
      Computational.Close
        (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target))
        (exec fcoin.toProtocol S ∅ (scheduleEnv target)) := by
  have hElig : (coinTossSource Bool Bool).Eligible bitCtlPort scheduleAdv :=
    ⟨scheduleAdv_isPPT, trivial⟩
  have hTest : (coinTossSource Bool Bool).Tests coinTossPartyPort bitCtlPort
      scheduleAdv ∅ (scheduleEnv target) :=
    ⟨scheduleEnv_isPPT target, trivial⟩
  obtain ⟨S, hW⟩ := coinToss_emulatesOn bitCtlPort scheduleAdv hElig
  exact ⟨S, hW, hW.eligible, hW.carry ∅ (scheduleEnv target) hTest,
    hW.close ∅ (scheduleEnv target) hTest⟩

/-- Non-vacuous fair-coin execution witness on a non-dummy `Bool` control port (`C = ∅`, honest
schedule without invoking the separate cache-read command): exhibits a strict-PPT adversary `A`,
its designated `compSim coinTossSim A` simulator witness `S`, and strict-PPT environments
`Z target` checking `some (.coin target)` with exact pointwise law equality
(`eval_exec_coinToss_compSim_eq`), zero sampled advantage on empty auxiliary input, and probability
`2⁻¹` for both `target = false` and `target = true` (#8377, #5293). -/
theorem coinToss_nonvacuous_fairCoin :
    let ctl : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩
    ∃ (A : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossFullNetQ CoinTossFullNetR Bool Bool)
      (S : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossBackdoor (Option CoinTossStatus) Bool Bool)
      (Z : Bool → Environment 2 CoinTossInput CoinTossOutput Bool Bool),
      (coinTossSource Bool Bool).Eligible ctl A ∧
      Computational.Witness coinTossPartyPort ctl
        (coinTossSource Bool Bool) (coinTossTarget Bool Bool)
        coinTossProtocol fcoin.toProtocol A S ∧
      ∀ target κ z,
        (coinTossSource Bool Bool).Tests coinTossPartyPort ctl A ∅ (Z target) ∧
        (coinTossTarget Bool Bool).Tests coinTossPartyPort ctl S ∅ (Z target) ∧
        (exec coinTossProtocol A ∅ (Z target) κ z).eval =
          (exec fcoin.toProtocol S ∅ (Z target) κ z).eval ∧
        Game.advantage
          (Computational.sampled (exec coinTossProtocol A ∅ (Z target)) (fun _ => pure []) κ)
          (Computational.sampled (exec fcoin.toProtocol S ∅ (Z target)) (fun _ => pure []) κ) = 0 ∧
        (exec coinTossProtocol A ∅ (Z target) κ z).eval true = (2 : ℝ≥0∞)⁻¹ ∧
        (exec fcoin.toProtocol S ∅ (Z target) κ z).eval true = (2 : ℝ≥0∞)⁻¹ := by
  have hElig : (coinTossSource Bool Bool).Eligible bitCtlPort scheduleAdv :=
    ⟨scheduleAdv_isPPT, trivial⟩
  have hW := coinToss_witness bitCtlPort hElig
  refine ⟨scheduleAdv, compSim coinTossSim scheduleAdv, scheduleEnv, hElig, hW,
    fun target κ z => ?_⟩
  have hTest : (coinTossSource Bool Bool).Tests coinTossPartyPort bitCtlPort
      scheduleAdv ∅ (scheduleEnv target) :=
    ⟨scheduleEnv_isPPT target, trivial⟩
  have hEq := eval_exec_coinToss_compSim_eq scheduleAdv ∅ (scheduleEnv target) κ z
  have hReal :
      (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [exec_eq_exec_dummy coinTossProtocol scheduleAdv, absorb_scheduleEnv]
    exact eval_honestDummyEnv target κ z
  have hAdv :
      Game.advantage
        (Computational.sampled (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target))
          (fun _ => pure []) κ)
        (Computational.sampled
          (exec fcoin.toProtocol (compSim coinTossSim scheduleAdv) ∅ (scheduleEnv target))
          (fun _ => pure []) κ) = 0 := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_coinToss_compSim_eq scheduleAdv ∅ (scheduleEnv target) κ [], Game.advantage_self]
  exact ⟨hTest, hW.carry ∅ (scheduleEnv target) hTest, hEq, hAdv, hReal, hEq ▸ hReal⟩

end CslibFrontierTests.Crypto.UCCoinTossingPPT

end
