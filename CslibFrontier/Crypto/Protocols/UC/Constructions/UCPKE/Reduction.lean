/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreBound
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.SuppCases

/-!
# UC Public-Key Encryption: Saved-Coin 1CCA Hybrid-Hop and Averaging Identities

This module establishes the saved-coin hybrid Boolean game `hybridWordGame` and proves the three
semantic identities linking `hybridOracle`, `pkeCCA2AdversaryAt`, and `pkeCCA2Adversary` (defined
and certified strict-PPT in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary`).
These identities are intermediate steps toward the computational UC PKE realization tracked in
#8377; no asymptotic security statement is proved here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hybridWordGame`: pre-key saved-coin hybrid Boolean game at `split`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_runWith_hybridOracle_eq_hybridWordGame`: auxiliary-averaged
  lowered execution against `hybridOracle` equals `hybridWordGame`.
* `Cslib.Crypto.Protocols.UC.succProbability_hybridWordGame_sub_eq`: exact adjacent-hop identity.
* `Cslib.Crypto.Protocols.UC.eval_cca2GameOn_pkeCCA2Adversary`: dyadic-averaging identity.
* `Cslib.Crypto.Protocols.UC.advantage_pkeProtocol_eq_cca2`: exact concrete multiplicative equality
  relating UC distinguishing advantage (`0 ∉ C`) to `dyadicSize (hops κ)` times the 1CCA advantage
  of `pkeCCA2Adversary`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UCPKEInternal
open scoped NNReal

/-! ### Saved-coin hybrid game, adjacent-hop identity, and dyadic averaging -/

/-- Pre-key saved-coin hybrid Boolean game at threshold `split` and security parameter `κ`. -/
noncomputable def hybridWordGame (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (split κ : ℕ) : Game :=
  (E.keyGen κ).eval.bind fun keys =>
    (draw κ).eval.bind fun aux =>
      (BitString.uniformList (clk κ aux)).bind fun coins =>
        (ProbOracleComp.runWith (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
            coins (encProd encUnary encBits (κ, aux))) {}).map fun p => Decoder.bool.decode p.1

/-- Auxiliary-averaged lowered execution against `hybridOracle` equals `hybridWordGame` whenever
`machine` is a saved-coin realization of `encBool <$> prog` at `κ` on `(draw κ).eval.support`. -/
theorem eval_runWith_hybridOracle_eq_hybridWordGame (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (prog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool)
    (split κ : ℕ)
    (hsaved : ∀ aux, aux ∈ (draw κ).eval.support → ∀ (Store : Type)
      (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encBool <$> prog (κ, aux)) s =
        (BitString.uniformList (clk κ aux)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              coins (encProd encUnary encBits (κ, aux))) s) :
    ((draw κ).eval.bind fun aux =>
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C))
        (prog (κ, aux)) {}).map Prod.fst) =
      hybridWordGame E C draw clk machine split κ := by
  have h1 : ∀ aux, aux ∈ (draw κ).eval.support →
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C))
        (prog (κ, aux)) {}).map Prod.fst =
      (E.keyGen κ).eval.bind fun keys => (BitString.uniformList (clk κ aux)).bind fun coins =>
        (ProbOracleComp.runWith (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
            coins (encProd encUnary encBits (κ, aux))) {}).map fun p =>
          Decoder.bool.decode p.1 := fun aux haux => by
    rw [eval_runWith_hybridOracle_eq_preKey]
    refine congrArg _ (funext fun keys => ?_)
    have hdec : (ProbOracleComp.runWith (pkeExecWire.encodeOracle
          (coreHybridOracle E split κ C keys)) (prog (κ, aux)) {}).map Prod.fst =
        (ProbOracleComp.runWith (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
          (encBool <$> prog (κ, aux)) {}).map fun p => Decoder.bool.decode p.1 := by
      rw [ProbOracleComp.runWith_map, PMF.map_comp]
      congr 1
    rw [hdec, hsaved aux haux, PMF.map_bind]
  rw [PMF.bind_congr_on_support _ _ _ h1]
  exact PMF.bind_comm _ _ _

private theorem runWith_runCoins_eq_interpret {k : ℕ} {Control Op Store : Type} [DecidableEq Op]
    (machine : Turing.MultiTapePTM k Bool Control Op)
    (oracle : Op × List Bool → StateT Store PMF (List Bool))
    (coins input : List Bool) (s : Store) :
    ProbOracleComp.runWith oracle
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins input) s =
      (OracleComp.interpret oracle
        (machine.runCoins (fun op w =>
          OracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
          coins input)).run s := by
  have hsub : machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins input =
      OracleComp.interpret (fun q => ProbOracleComp.query q)
        (machine.runCoins (fun op w =>
          OracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
          coins input) := by
    rw [Turing.MultiTapePTM.interpret_runCoins]
    simp only [OracleComp.interpret_query]
  rw [hsub, ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  simp only [ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler]

private theorem coreHybridOracle_preserves {E : WordPKEScheme} {C : Finset (Fin 2)} {split κ : ℕ}
    {keys : List Bool × List Bool} {P : CorePKEState → Prop}
    (hparty : ∀ s, P s → ∀ i x, P (corePartyStep (E.validMsg κ) i x s).2)
    (hdel0 : ∀ s, P s → ∀ r0' ki',
      P { s with keyInstalled := ki', pending0 := none, ready0 := r0' })
    (hdel1H : ∀ s, P s → ∀ pk' m c, s.pending1 = some (pk', m) →
      P { s with pending1 := none, ready1 := some (.ciphertext c)
                 table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })
    (hdel1O : ∀ s, P s → ∀ pk' m c, s.pending1 = some (pk', m) →
      P { s with pending1 := none, ready1 := some (.ciphertext c) })
    {q : pkeExecWire.Channel × List Bool} {s s' : CorePKEState} {r : List Bool}
    (hs : P s)
    (hm : (r, s') ∈ (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys) q s).support) :
    P s' := by
  rcases q with ⟨ch, w⟩
  supp_cases hm [WordInterface.encodeOracle_apply] with ⟨⟨_, u⟩, hu, -, rfl⟩
  dsimp only
  rcases pkeChan_eq ch with rfl | rfl
  · change _ ∈ (coreHybridOracle E split κ C keys
      (Sum.inl (pkePartyPort.queryDecoder.decode w)) s).support at hu
    rcases hq : pkePartyPort.queryDecoder.decode w with ⟨i, x⟩
    supp_cases hu [hq, coreHybridOracle, coreProtocolStep, Prod.ext_iff]
    · exact hs
    · exact hparty s hs i x
  · change _ ∈ (coreHybridOracle E split κ C keys
      (Sum.inr (pkeRealNetPort.queryDecoder.decode w)) s).support at hu
    rcases hq : pkeRealNetPort.queryDecoder.decode w with ⟨i, x⟩ | (_ | _) <;> rw [hq] at hu
    · supp_cases hu [coreHybridOracle, coreProtocolStep]
      · exact hparty s hs i x
      · exact hs
    · rcases hp0 : s.pending0 with _ | (_ | _)
      · supp_cases hu [coreHybridOracle, coreProtocolStep, hp0]
        exact hs
      · supp_cases hu [coreHybridOracle, coreProtocolStep, hp0]
        exact hdel0 s hs _ true
      · supp_cases hu [coreHybridOracle, coreProtocolStep, hp0]
        exact hdel0 s hs _ s.keyInstalled
    · rcases hp1 : s.pending1 with _ | ⟨pk', m⟩
      · supp_cases hu [coreHybridOracle, coreProtocolStep, hp1]
        exact hs
      · supp_cases hu [coreHybridOracle, coreProtocolStep, hp1, PMF.map_comp]
        · exact hdel1H s hs pk' m _ hp1
        · exact hdel1O s hs pk' m _ hp1

private theorem coreP1_challenge_valid {E : WordPKEScheme} (C : Finset (Fin 2)) (split κ : ℕ)
    (keys : List Bool × List Bool)
    (t : OracleComp (fun _ : pkeExecWire.Channel × List Bool => List Bool) (List Bool))
    (s : CorePKEState) (rev : List (List Bool)) (ch : Option (List Bool))
    (hinv : ∀ pk' m, s.pending1 = some (pk', m) → E.validMsg κ m = true)
    (hch : ∀ m, ch = some m → E.validMsg κ m = true) {res : List Bool × PKEP1State}
    (hmem : res ∈ ((OracleComp.interpret (splitP1Oracle
      (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
      (coreTrigger keys.1 split)) t).run ⟨ch, rev, s⟩).support) :
    ∀ m, res.2.challenge = some m → E.validMsg κ m = true := by
  induction t using OracleComp.induction generalizing s rev ch with
  | pure _ =>
    supp_cases hmem [OracleComp.interpret_pure, StateT.run_pure]
    exact hch
  | query_bind q cont ih =>
    change res ∈ ((splitP1Oracle _ _ q ⟨ch, rev, s⟩).bind fun p =>
      (OracleComp.interpret (m := StateT PKEP1State PMF) _ (cont p.1)).run p.2).support at hmem
    supp_cases hmem with ⟨⟨r, st'⟩, hst', hcont⟩
    cases ch with
    | some m0 =>
      supp_cases hst' [splitP1Oracle]
      exact ih _ s rev (some m0) hinv hch hcont
    | none => cases htr : coreTrigger keys.1 split q s with
      | some m0 =>
        supp_cases hst' [splitP1Oracle, htr]
        dsimp only [coreTrigger] at htr; split_ifs at htr
        have hm0 := hinv _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1
        exact ih _ s rev (some m0) hinv (fun _ h => Option.some.inj h ▸ hm0) hcont
      | none =>
        supp_cases hst' [splitP1Oracle, htr] with ⟨⟨r0, s'⟩, hs', rfl, rfl⟩
        have hinv' := coreHybridOracle_preserves
          (P := fun u => ∀ pk' m, u.pending1 = some (pk', m) → E.validMsg κ m = true)
          (fun u hu i x pk' m hp => by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
              simp only [corePartyStep, ↓reduceIte, one_ne_zero] at hp
            · split_ifs at hp <;> exact hu pk' m hp
            · exact hu pk' m hp
            · split_ifs at hp <;> exact hu pk' m hp
            · rcases hr : u.ready0 with _ | (_ | _ | _) <;> rw [hr] at hp <;> exact hu pk' m hp
            · exact hu pk' m hp
            · split_ifs at hp with hc
              · cases hp; exact (Bool.and_eq_true_iff.mp hc).2
              · exact hu pk' m hp
            · exact hu pk' m hp
            · exact hu pk' m hp)
          (fun _ hu _ _ => hu) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) hinv hs'
        exact ih r0 s' (r0 :: rev) none hinv' (fun _ h => by cases h) hcont

private noncomputable def phase2StepOracle (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (keys : List Bool × List Bool)
    (ct' : List Bool) (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) :
    PMF (List Bool × CorePKEState) :=
  (ProbOracleComp.runWith (fun q u => ProbComp.eval (Encryption.cca2Phase2Oracle encBits
    E.decrypt κ keys.2 ct' q u)) (coreExecStep E C decBound κ keys.1 false req s) ()).map
    Prod.fst

private theorem eval_cca2GameOn_at_eq_split (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (split κ : ℕ)
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c)
    (bit : Bool) :
    (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
      (pkeCCA2AdversaryAt E C draw clk decBound machine split) bit κ).eval =
      (E.keyGen κ).eval.bind fun keys => (draw κ).eval.bind fun aux =>
        (BitString.uniformList (clk κ aux)).bind fun coins =>
          let t := machine.runCoins (fun op w => OracleComp.query
            (spec := fun _ : pkeExecWire.Channel × List Bool => List Bool) (op, w))
            coins (encProd encUnary encBits (κ, aux))
          let o1 := splitP1Oracle (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
            (coreTrigger keys.1 split)
          ((OracleComp.interpret o1 t).run ⟨none, [], {}⟩).bind fun p =>
            match p.2.challenge with
            | none => PMF.pure false
            | some m => if E.validPair κ keys.1 m (E.dummy κ m) then
                (E.encrypt κ keys.1 (if bit then E.dummy κ m else m)).eval.bind fun ct =>
                  ((OracleComp.interpret (splitP2Oracle (phase2StepOracle E C decBound κ keys)
                    (coreTriggerNoSplit keys.1) coreInject ct) t).run
                      ⟨false, p.2.revLog.reverse, p.2.core⟩).map fun r => Decoder.bool.decode r.1
              else PMF.pure false := by
  have hlift {S : Type} (oExt : Unit × List Bool → StateT Unit PMF (List Bool))
      (h : pkeExecWire.Channel × List Bool → S → FunctionOracleComp Unit (List Bool × S))
      (oSim : pkeExecWire.Channel × List Bool → StateT S PMF (List Bool)) (coins inp : List Bool)
      (s : S) (hEq : ∀ q st, (ProbOracleComp.runWith oExt (h q st) ()).map Prod.fst = oSim q st) :
      ProbOracleComp.runWith oExt ((OracleComp.interpret (OracleComp.sumHandler (fun m =>
        StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h) (machine.runCoins (fun op w =>
          ProbOracleComp.query (op, w)) coins inp)).run s) () = ((OracleComp.interpret oSim
        (machine.runCoins (fun op w => OracleComp.query (op, w)) coins inp)).run s).map (·, ()) :=
    (ProbOracleComp.runWith_run_interpret_map h oExt oSim id (fun _ => ()) (fun q st => by
      rw [← hEq q st, PMF.map_comp]; congr 1) _ s).trans (by
      rw [runWith_runCoins_eq_interpret]; rfl)
  simp only [Encryption.cca2GameOn, pkeCCA2AdversaryAt, p1ChooseSplit, ProbComp.eval_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (funext fun aux => by
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        BitString.eval_sampleList, pmf_norm]
      exact congrArg _ (funext fun coins => by
        rw [hlift _ _ (splitP1Oracle (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
            (coreTrigger keys.1 split)) coins _ _ (fun q ⟨ch, _, core⟩ => by
          dsimp only [p1StepBody, splitP1Oracle]; cases ch <;>
            [cases coreTrigger keys.1 split q core;
             simp only [ProbOracleComp.runWith_pure, PMF.pure_map]]
          · have he := eval_coreExecStep E C decBound κ keys (Encryption.cca2Phase1Oracle encBits
              E.decrypt κ keys.2) (decide (core.encCount < split)) split q core (fun _ _ _ _ _ =>
                rfl) (fun _ _ _ _ => rfl) (hdecSat keys hkeys)
            rw [ProbOracleComp.eval_run_interpret_eq_runWith] at he
            rw [ProbOracleComp.runWith_map, ← he, PMF.map_comp, PMF.map_comp]; rfl
          · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]), PMF.bind_map]
        refine congrArg _ (funext fun ⟨_, st1⟩ => ?_)
        cases hch : st1.challenge <;> simp only [hch, Function.comp_def,
          ProbOracleComp.runWith_pure, PMF.pure_bind]
        · by_cases hv : E.validPair κ keys.1 [] [] = true <;> simp only [hv, Bool.false_eq_true,
            ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            ProbOracleComp.eval_run_interpret_eq_runWith, p2Guess, decPKESavedState.decode_enc,
            ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_const]
        · rename_i m; by_cases hv : E.validPair κ keys.1 m (E.dummy κ m) = true
          · simp only [hv, ↓reduceIte, ProbComp.eval_bind,
              ProbOracleComp.eval_run_interpret_eq_runWith, p2Guess, decPKESavedState.decode_enc]
            refine congrArg _ (funext fun ct => ?_)
            rw [ProbOracleComp.runWith_bind, hlift _ _ (splitP2Oracle (phase2StepOracle E C
                decBound κ keys) (coreTriggerNoSplit keys.1) coreInject ct) coins _ _
              (fun q ⟨inj, rep, core⟩ => by
                dsimp only [p2StepBody, splitP2Oracle, phase2StepOracle]; cases rep <;> [cases inj;
                  simp only [ProbOracleComp.runWith_pure, PMF.pure_map]]
                · cases coreTriggerNoSplit keys.1 q core <;>
                    simp [ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def]
                · simp [ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def]), PMF.bind_map]
            simp only [ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]))

private theorem encodeOracle_coreHybridOracle_eq_splitFull (E : WordPKEScheme) (C : Finset (Fin 2))
    (split κ : ℕ) (keys : List Bool × List Bool) (bit : Bool) :
    pkeExecWire.encodeOracle (coreHybridOracle E (if bit then split + 1 else split) κ C keys) =
      splitFullOracle (fun m => (E.encrypt κ keys.1 (if bit then E.dummy κ m else m)).eval)
        (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
        (coreTrigger keys.1 split) coreInject := by
  funext ⟨ch, w⟩ s
  dsimp only [splitFullOracle, coreTrigger]; rw [coreTriggerNoSplit_eq_of_channel]
  rw [WordInterface.encodeOracle_apply, WordInterface.encodeOracle_apply]
  rcases pkeChan_eq ch with rfl | rfl
  · dsimp only [pkeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net]
    rw [ite_self]; cases bit <;> rfl
  · dsimp only [pkeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net]
    cases hq : pkeRealNetPort.queryDecoder.decode w with
    | inl _ => cases bit <;> simp [coreHybridOracle, coreProtocolStep]
    | inr nq => cases nq with
      | deliver0 => cases bit <;> simp [coreHybridOracle, coreProtocolStep]
      | deliver1 =>
        simp only [coreHybridOracle, coreProtocolStep]
        rcases s.pending1 with _ | ⟨pk', m⟩
        · cases bit <;> simp
        · by_cases hhon : (s.keyInstalled && (keys.1 == pk')) = true
          · obtain ⟨hki, hpk⟩ := Bool.and_eq_true_iff.mp hhon; have heq := eq_of_beq hpk
            by_cases hsp : s.encCount = split
            · cases bit <;>
                (simp only [hki, heq, hsp, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Bool.false_eq_true, Nat.lt_irrefl, Nat.lt_succ_self, PMF.map_comp,
                  Function.comp_def]
                 congr 1; funext x; simp only [coreInject, hki, hsp]; rfl)
            · have hlt : (s.encCount < split + 1) ↔ (s.encCount < split) := by omega
              cases bit <;> simp [hhon, hsp, hlt]
          · cases bit <;> simp [hhon]

private theorem eval_coreHybrid_eq_runSplit (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (split κ : ℕ) (keys : List Bool × List Bool)
    (hdb : ∀ c, (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c)
    (t : OracleComp (fun _ : pkeExecWire.Channel × List Bool => List Bool) (List Bool))
    (bit : Bool) :
    ((OracleComp.interpret (pkeExecWire.encodeOracle
        (coreHybridOracle E (if bit then split + 1 else split) κ C keys)) t).run {}).map
        (fun p => Decoder.bool.decode p.1) =
      (runSplit (fun m => (E.encrypt κ keys.1 (if bit then E.dummy κ m else m)).eval)
        (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
        (phase2StepOracle E C decBound κ keys) (coreTrigger keys.1 split)
        (coreTriggerNoSplit keys.1) coreInject t {}).map Decoder.bool.decode := by
  let Inv : List Bool → CorePKEState → Prop := fun ct s =>
    (s.table.lookup ct).isSome = true ∧ split < s.encCount
  rw [encodeOracle_coreHybridOracle_eq_splitFull]
  have h0 := congrArg (PMF.map Decoder.bool.decode) (map_fst_run_interpret_splitFullOracle
    (fun m => (E.encrypt κ keys.1 (if bit then E.dummy κ m else m)).eval)
    (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
    (phase2StepOracle E C decBound κ keys) (coreTrigger keys.1 split)
    (coreTriggerNoSplit keys.1) coreInject Inv
    (fun q s m h => by dsimp only [coreTrigger] at h; split_ifs at h; exact h)
    (fun q s m ct h => by
      dsimp only [coreTrigger] at h; split_ifs at h with hsp
      exact ⟨isSome_lookup_insertTableIfAbsent_self s.table ct m,
        by have := eq_of_beq hsp; dsimp only [coreInject]; omega⟩)
    (fun _ s hi q => by
      dsimp only [coreTrigger]; rw [beq_false_of_ne (by have := hi.2; omega)]; rfl)
    (fun ct s hi q => by
      have he := eval_coreExecStep E C decBound κ keys
        (Encryption.cca2Phase2Oracle encBits E.decrypt κ keys.2 ct) false split q s
        (fun _ _ _ _ _ => by simp [show ¬(s.encCount < split) by have := hi.2; omega])
        (fun c _ hlu _ => by
          have hne : c ≠ ct := by intro h; rw [h, hi.1] at hlu; cases hlu
          unfold Encryption.cca2Phase2Oracle
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rfl)
        hdb
      rwa [ProbOracleComp.eval_run_interpret_eq_runWith] at he)
    (fun ct s hi q r s' hs' => coreHybridOracle_preserves
      (fun u hu i x => by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
          simp only [corePartyStep, ↓reduceIte, one_ne_zero]
        all_goals try split_ifs
        all_goals rcases u.ready0 with _ | (_ | _ | _) <;> exact hu)
      (fun _ hu _ _ => hu)
      (fun u hu _ m c _ => by
        obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp hu.1
        exact ⟨by simp [lookup_insertTableIfAbsent_of_some hm0], Nat.lt_succ_of_lt hu.2⟩)
      (fun _ hu _ _ _ _ => hu) hi hs') t {})
  rwa [PMF.map_comp] at h0

/-- Adjacent-hop identity at 0-based encryption index `split`: assuming leakage self-consistency
(`hdummyValid`, `hdummyIdem`) and `hdecSat` (encoded decryptions under supported keys fit within
`decBound`) at `κ`, the signed probability gap between `hybridWordGame split κ` and
`hybridWordGame (split + 1) κ` equals the signed 1CCA distinguishing gap of `pkeCCA2AdversaryAt` at
`split`. -/
theorem succProbability_hybridWordGame_sub_eq (E : WordPKEScheme)
    (C : Finset (Fin 2)) (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (split κ : ℕ)
    (hdummyValid : ∀ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    (Game.succProbability (hybridWordGame E C draw clk machine split κ) : ℝ) -
      Game.succProbability (hybridWordGame E C draw clk machine (split + 1) κ) =
    (Game.succProbability (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
      (pkeCCA2AdversaryAt E C draw clk decBound machine split) false κ).eval : ℝ) -
      Game.succProbability (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
        (pkeCCA2AdversaryAt E C draw clk decBound machine split) true κ).eval := by
  have hadd :
      hybridWordGame E C draw clk machine split κ true +
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          (pkeCCA2AdversaryAt E C draw clk decBound machine split) true κ).eval true =
      hybridWordGame E C draw clk machine (split + 1) κ true +
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          (pkeCCA2AdversaryAt E C draw clk decBound machine split) false κ).eval true := by
    rw [eval_cca2GameOn_at_eq_split E C draw clk decBound machine split κ hdecSat false,
        eval_cca2GameOn_at_eq_split E C draw clk decBound machine split κ hdecSat true]
    have hhyb : ∀ sp, hybridWordGame E C draw clk machine sp κ =
        (E.keyGen κ).eval.bind fun keys => (draw κ).eval.bind fun aux =>
          (BitString.uniformList (clk κ aux)).bind fun coins =>
            ((OracleComp.interpret (pkeExecWire.encodeOracle (coreHybridOracle E sp κ C keys))
              (machine.runCoins (fun op w => OracleComp.query
                (spec := fun _ : pkeExecWire.Channel × List Bool => List Bool) (op, w))
                coins (encProd encUnary encBits (κ, aux)))).run {}).map
              fun p => Decoder.bool.decode p.1 := fun sp => by
      unfold hybridWordGame
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => by
        rw [runWith_runCoins_eq_interpret])))
    rw [hhyb split, hhyb (split + 1)]
    refine PMF.bind_apply_add_eq_on_support fun keys hkeys =>
      PMF.bind_apply_add_eq_on_support fun aux _ =>
      PMF.bind_apply_add_eq_on_support fun coins _ => ?_
    set t := machine.runCoins (fun op w => OracleComp.query
      (spec := fun _ : pkeExecWire.Channel × List Bool => List Bool) (op, w))
      coins (encProd encUnary encBits (κ, aux))
    have hrf := eval_coreHybrid_eq_runSplit E C decBound split κ keys (hdecSat keys hkeys) t false
    have hrt := eval_coreHybrid_eq_runSplit E C decBound split κ keys (hdecSat keys hkeys) t true
    simp only [Bool.false_eq_true, ↓reduceIte] at hrf hrt
    rw [hrf, hrt, runSplit, runSplit, PMF.map_bind, PMF.map_bind]
    refine PMF.bind_apply_add_eq_on_support fun ⟨out1, st1⟩ hmem => ?_
    cases hch : st1.challenge with
    | none => rfl
    | some m =>
      have hm := coreP1_challenge_valid C split κ keys t {} [] none
        (fun _ _ h => by cases h) (fun _ h => by cases h) hmem m hch
      have hv : E.validPair κ keys.1 m (E.dummy κ m) = true := by
        simp only [WordPKEScheme.validPair, hm, hdummyValid m hm, hdummyIdem m hm,
          beq_self_eq_true, Bool.and_self]
      simp only [hv, ↓reduceIte, Bool.false_eq_true, PMF.map_bind,
        PMF.map_comp, Function.comp_def, add_comm]
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hreal
  simp only [Game.coe_succProbability]
  linarith

/-- Dyadic-averaging equality relating the uniform-split 1CCA game of `pkeCCA2Adversary` to the
finite average of `pkeCCA2AdversaryAt` over `i : Fin (dyadicSize (hops κ))`. -/
theorem eval_cca2GameOn_pkeCCA2Adversary (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hops : ℕ → ℕ) (bit : Bool) (κ : ℕ) :
    (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
      (pkeCCA2Adversary E C draw clk decBound machine hops) bit κ).eval =
      (PMF.uniformOfFintype (Fin (dyadicSize (hops κ)))).bind fun i =>
        if i.val < hops κ then
          (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
            (pkeCCA2AdversaryAt E C draw clk decBound machine i.val) bit κ).eval
        else PMF.pure false := by
  let test : ℕ → List Bool × List Bool → ProbComp Bool := fun sp keys => do
    let cOut ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase1Oracle encBits E.decrypt κ keys.2))
      (p1ChooseSplit E C draw clk decBound machine κ keys.1 sp)).run ()
    if E.validPair κ keys.1 cOut.1.msg₀ cOut.1.msg₁ then
      let ct ← E.encrypt κ keys.1
        (if bit then cOut.1.msg₁ else cOut.1.msg₀)
      let gOut ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Encryption.cca2Phase2Oracle encBits E.decrypt κ keys.2 ct))
        (p2Guess E C decBound machine κ cOut.1.state ct)).run ()
      return gOut.1
    else return false
  have hL : (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
      (pkeCCA2Adversary E C draw clk decBound machine hops) bit κ).eval =
      ProbComp.eval (do
        let keys ← E.keyGen κ
        let sp ← ProbComp.sampleDyadicIndex (hops κ)
        if sp < hops κ then test sp keys else pure false) := by
    simp only [Encryption.cca2GameOn, pkeCCA2Adversary, pkeCCA2AdversaryAt, ProbComp.eval_bind]
    refine congrArg _ (funext fun keys => ?_)
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
    refine congrArg _ (funext fun sp => ?_)
    simp only [Function.comp_def]; by_cases hsp : sp < hops κ
    · simp only [hsp, ↓reduceIte, test, ProbComp.eval_bind,
        ProbOracleComp.eval_run_interpret_eq_runWith]
    · simp only [hsp, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind]
      split_ifs <;>
        simp only [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith, p2Guess,
          decPKESavedState.decode_enc, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_const]
  rw [hL, ProbComp.eval_bind_sampleDyadicIndex_guard]; rfl

/-- Telescoping identity relating the `0`-to-`hops κ` `hybridWordGame` endpoint advantage to
`dyadicSize (hops κ)` times the single-challenge `cca2GameOn` advantage of `pkeCCA2Adversary`. -/
theorem advantage_hybridWordGame_endpoints_eq_cca2 (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : Computational.Sampler) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hops : ℕ → ℕ) (κ : ℕ)
    (hdummyValid : ∀ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    let adv := pkeCCA2Adversary E C draw clk decBound machine hops
    Game.advantage (hybridWordGame E C draw clk machine 0 κ)
      (hybridWordGame E C draw clk machine (hops κ) κ) =
      dyadicSize (hops κ) * Game.advantage
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          adv true κ).eval := by
  have htel := Game.succProbability_hybrid_reduction
    (fun sp => hybridWordGame E C draw clk machine sp κ)
    (fun sp => (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
      (pkeCCA2AdversaryAt E C draw clk decBound machine sp) false κ).eval)
    (fun sp => (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
      (pkeCCA2AdversaryAt E C draw clk decBound machine sp) true κ).eval)
    (hops κ) (dyadicSize (hops κ)) (lt_dyadicSize (hops κ)).le 1
    (fun sp _ => by
      rw [one_mul]
      exact succProbability_hybridWordGame_sub_eq E C draw clk decBound machine sp κ
        hdummyValid hdummyIdem hdecSat)
  rw [← eval_cca2GameOn_pkeCCA2Adversary E C draw clk decBound machine hops false κ,
    ← eval_cca2GameOn_pkeCCA2Adversary E C draw clk decBound machine hops true κ, mul_one] at htel
  apply NNReal.eq
  rw [NNReal.coe_mul, Game.coe_advantage, Game.coe_advantage, NNReal.coe_natCast, htel,
    abs_mul, Nat.abs_cast]

/-- Original library algebraic identity helper (not a security theorem; #5293, #8377): for
`0 ∉ C` (including `C = {1}` under sealed-coin black-box port corruption), equates the UC
distinguishing advantage of `(A, C, Z, draw)` between `pkeProtocol E` (which also uses a
sealed-key corruption model when `0 ∈ C`) and
`(fpke E.validMsg E.dummy).toProtocol` with simulator `compSim (pkeSim E) A` to
`dyadicSize (hops κ)` times the 1CCA advantage of `pkeCCA2Adversary E C draw clk decBound machine
hops`, given leakage self-consistency (`hdummyValid`, `hdummyIdem`), reply-fitting bounds `hfitR`
and `hfitI` (with respect to `pkeSim E`, `RepliesFitOn`), saved-coin equivalence `hsaved`, query
bound `hqb`, and decryption-length bound `hdecSat` at `κ` on supported auxiliary inputs and keys. -/
theorem advantage_pkeProtocol_eq_cca2 {E : WordPKEScheme}
    (hCorr : E.Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEInput PKEOutput Q R) (L : List Bool → ℕ)
    (draw : ℕ → ProbComp (List Bool)) (clk decBound : ℕ → List Bool → ℕ) (hops : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ)
    (hdummyValid : ∀ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hsaved : ∀ aux, aux ∈ (draw κ).eval.support → ∀ (Store : Type)
      (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> (absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L aux)) s =
        (BitString.uniformList (clk κ aux)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              coins (encProd encUnary encBits (κ, aux))) s)
    (hfitR : ∀ aux, aux ∈ (draw κ).eval.support → ∀ s0,
      s0 ∈ (corruptRouter C (pkeProtocol E κ C)).init.eval.support →
      RepliesFitOn (corruptRouter C (pkeProtocol E κ C)) WordInterface.empty pkeExecWire
        0 (L aux) (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (hfitI : ∀ aux, aux ∈ (draw κ).eval.support → ∀ s0,
      s0 ∈ (execMachine (fpke E.validMsg E.dummy).toProtocol
        (pkeSim E) κ C).init.eval.support →
      RepliesFitOn (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
        WordInterface.empty pkeExecWire 0 (L aux)
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (hqb : ∀ aux, aux ∈ (draw κ).eval.support →
      ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L aux)).IsQueryBounded (hops κ))
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    let adv := pkeCCA2Adversary E C draw clk decBound machine hops
    Game.advantage (Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ) =
      dyadicSize (hops κ) * Game.advantage
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          adv true κ).eval := by
  let Z' := absorbAdversary C A Z
  let prog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool :=
    fun p => (Z' p.1 p.2).lowerWith pkeExecWire (L p.2)
  have hreal : Computational.sampled (exec (pkeProtocol E) A C Z) draw κ =
      hybridWordGame E C draw clk machine 0 κ := by
    rw [Computational.sampled, show (draw κ).eval.bind (fun aux =>
        (exec (pkeProtocol E) A C Z κ aux).eval) =
        (draw κ).eval.bind (fun aux => (ProbOracleComp.runWith (pkeExecWire.encodeOracle
          (hybridOracle E 0 κ C)) (prog (κ, aux)) {}).map Prod.fst) from
      PMF.bind_congr_on_support _ _ _ fun aux haux => by
        rw [exec_eq_exec_dummy (pkeProtocol E) A, exec_dummyAdversary]
        exact eval_run_pkeProtocol_eq_runWith_hybrid_zero hCorr κ C 0 (L aux) (Z' κ aux)
          (hfitR aux haux)]
    exact eval_runWith_hybridOracle_eq_hybridWordGame E C draw clk machine prog 0 κ hsaved
  have hideal : Computational.sampled
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ =
      hybridWordGame E C draw clk machine (hops κ) κ := by
    rw [Computational.sampled, show (draw κ).eval.bind (fun aux =>
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z κ aux).eval) =
        (draw κ).eval.bind (fun aux => (ProbOracleComp.runWith (pkeExecWire.encodeOracle
          (hybridOracle E (hops κ) κ C)) (prog (κ, aux)) {}).map Prod.fst) from
      PMF.bind_congr_on_support _ _ _ fun aux haux => by
        rw [exec_compSim]
        exact eval_run_ideal_eq_runWith_hybrid_of_queryBounded E (hops κ) κ h0 0 (L aux)
          (Z' κ aux) (hfitI aux haux) (hqb aux haux)]
    exact eval_runWith_hybridOracle_eq_hybridWordGame E C draw clk machine prog (hops κ) κ hsaved
  rw [hreal, hideal]
  exact advantage_hybridWordGame_endpoints_eq_cca2 E C draw clk decBound machine hops κ
    hdummyValid hdummyIdem hdecSat

end Cslib.Crypto.Protocols.UC
