/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.BothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.CorruptReceiver
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.CorruptSender

/-!
# Unconditional UC Realization of Fixed-Length String OT from Bit OT

This module assembles the four static-corruption simulation theorems into the unconditional UC
realization of `fotFixedLen len` by `stringOTProtocol len := composeDyn (stringOTHybrid len)
(fot Bool).toProtocol`, together with honest-run completeness (`eval_exec_stringOTHonestEnv`) and
checked boundary witnesses.

## Security guarantees and model scope

* **Exact `0`-error simulation** whenever sender `0` is corrupted or receiver `1` is honest
  (`0 ∈ C ∨ 1 ∉ C`, i.e., `C = ∅`, `C = {0}`, `C = {0, 1}`):
  `eval_exec_stringOT_dummy_eq_of_not_corruptReceiver`.
* **Statistical `2^{-(κ + 1)}` simulation** for an adaptive corrupted receiver (`C = {1}`),
  yielding concrete UC realization `realizesWithin_stringOT` with black-box simulator overhead
  `compSimPoly 8` and error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`, and unconditional asymptotic realization
  `realizes_stringOT` (`Realizes (stringOTProtocol len) (fotFixedLen len)`).
* **Call-bounded statistical UC model:** `RealizesWithin` / `Realizes` quantify over call-bounded
  adversaries and environments (`PolyBounded`) in this library's static-corruption, pull-based UC
  execution model (`Execution.lean`, `DummyAdversary.lean`), with `noncomputable` simulator
  `stringOTSim len` (constant call budget `8`); no PPT ITM claim is made.
* **Inline authenticated `0 → 1` channel:** `stringOTHybrid` models sender `0`'s wire ciphertext
  as an inline authenticated `0 → 1` channel on `StringOTNetQ` with separated `readCipher` (leak)
  and `deliverCipher` (deliver) activations (allowing a rushing adversary to inspect `c` before
  deciding to delay or abort even after all `N` bit-OT sessions have been delivered). Because this
  channel is inlined rather than factored over a `Channel.fauth` hybrid subroutine, `UC.compose`
  with an `fauth` realization does not apply directly.
* **Completeness:** `eval_exec_stringOTHonestEnv` proves that an honest execution delivering all
  `N(κ)` bit-OT sessions, `readCipher`, and `deliverCipher` delivers
  `(fitOTMessages (len κ) msgs).select b` with probability `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTHonestEnv`: honest-execution completeness environment
  delivering all `N(κ)` dynamic bit-OT sessions, `readCipher`, and `deliverCipher` and checking
  receiver output.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_stringOT_dummy_eq_of_not_corruptReceiver`: exact `0`-error
  equality for `0 ∈ C ∨ 1 ∉ C`.
* `Cslib.Crypto.Protocols.UC.advantage_stringOT_dummy_le`: concrete dummy-adversary advantage
  bound `≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)` for every `C`, `Z`, `κ`, `z`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_stringOT`: concrete UC realization within
  `(compSimPoly 8, fun _ _ κ => (2 : ℝ≥0)⁻¹ ^ (κ + 1))`.
* `Cslib.Crypto.Protocols.UC.realizes_stringOT`: unconditional asymptotic UC realization
  `Realizes (stringOTProtocol len) (fotFixedLen len)`.
* `Cslib.Crypto.Protocols.UC.eval_exec_stringOTHonestEnv`: honest-run completeness
  (`= PMF.pure true`).

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC realization and dummy adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.Crypto.Protocols.UC.StringOT
open scoped NNReal ENNReal Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

/-! ### Exact and statistical dummy-adversary bounds and UC realization -/

/-- Exact `0`-error simulation against `dummyAdversary` whenever `C ≠ {1}` (that is, `0 ∈ C` or
`1 ∉ C`, covering `C = ∅`, `C = {0}`, and `C = Finset.univ`). -/
theorem eval_exec_stringOT_dummy_eq_of_not_corruptReceiver (len : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact eval_exec_bothCorrupt len h0 h1 Z κ z
    · exact eval_exec_corruptSender len h0 h1 Z κ z
  · have h1 : (1 : Fin 2) ∉ C := hC.resolve_left h0
    exact eval_exec_bothHonest len h0 h1 Z κ z

/-- Concrete dummy-adversary distinguishing bound `≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static
corruption sets `C : Finset (Fin 2)` and arbitrary environments `Z`. -/
theorem advantage_stringOT_dummy_le (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2 _ _) (stringOTSim len) C Z κ z ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C
  · rw [advantage, eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC Z κ z,
      Game.advantage_self]
    exact zero_le
  · push Not at hC
    have hcoe : (((2 : ℝ≥0)⁻¹ ^ (κ + 1) : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
    exact Game.closeTo_iff_advantage_le.mp (hcoe ▸ closeTo_exec_corruptReceiver len hC.1 hC.2 Z κ z)

/-- Concrete unconditional UC realization of `fotFixedLen len` by `stringOTProtocol len`, with
black-box simulator call overhead `compSimPoly 8` and statistical error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem realizesWithin_stringOT (len : ℕ → ℕ) :
    RealizesWithin (stringOTProtocol len) (fotFixedLen len)
      (compSimPoly 8) (fun _ _ κ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨stringOTSim len, stringOTSim_polyBounded len, fun C Z _ _ κ z =>
      advantage_stringOT_dummy_le len C Z κ z⟩

/-- Unconditional asymptotic UC realization of `fotFixedLen len` by `stringOTProtocol len` in the
dynamic-SID `fot Bool`-hybrid model, for every length schedule `len : ℕ → ℕ`. -/
theorem realizes_stringOT (len : ℕ → ℕ) :
    Realizes (stringOTProtocol len) (fotFixedLen len) := by
  refine EmulatesWithin.emulates (realizesWithin_stringOT len) fun _ _ => ?_
  simpa only [one_div, inv_pow] using Crypto.negligible_inv_two_pow_of_le (fun κ => Nat.le_succ κ)

/-! ### Honest-run completeness witness -/

/-- Deliver dynamic `fot Bool` sessions `0, …, k - 1` through the dummy-adversary network port. -/
@[expose] def stringOTDeliverSubLoop : ℕ →
    ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) Unit
  | 0 => pure ()
  | k + 1 => do
    stringOTDeliverSubLoop k
    let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (.inr (.sub k (.inr .deliver)))
    return ()

/-- Honest-execution completeness environment for `stringOTProtocol len`: sender `0` submits
`msgs`, receiver `1` submits `b`, the adversary delivers all `N(κ)` dynamic bit-OT sessions,
leaks via `readCipher`, delivers via `deliverCipher`, and receiver `1` checks that its output
equals `some (.delivered ((fitOTMessages (len κ) msgs).select b))`. -/
@[expose] def stringOTHonestEnv (len : ℕ → ℕ) (msgs : OTMessages (List Bool)) (b : Bool) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  fun κ _ => do
    let _ ← queryParty (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      0 (.send msgs)
    let _ ← queryParty (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      1 (.choose b)
    stringOTDeliverSubLoop (stringOTCount len κ)
    let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (.inr (.outer .readCipher))
    let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (.inr (.outer .deliverCipher))
    let out ← queryParty (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      1 .query
    return decide (out = some (.delivered ((fitOTMessages (len κ) msgs).select b)))

private theorem idealRun_deliverSubLoop (len : ℕ → ℕ) (κ : ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool) :
    ∀ k ≤ stringOTCount len κ,
      let sF : FixedLenOTState :=
        { msgLen := len κ
          ot := { senderMsgs := some (fitOTMessages (len κ) msgs), receiverChoice := some b } }
      let sS : StringOTSimState (stringOTCount len κ) :=
        { sub := fun sid => if sid < k then { delivered := true } else {} }
      idealRun len κ ∅ (stringOTDeliverSubLoop k) ({}, sF) = PMF.pure ((), (sS, sF))
  | 0, _ => by simp [stringOTDeliverSubLoop]
  | k + 1, hk => by
    dsimp only
    rw [stringOTDeliverSubLoop, idealRun_bind, idealRun_deliverSubLoop len κ msgs b k (by omega),
      PMF.pure_bind, queryAdv, idealRun_query_bind, idealStep_inr]
    simp only [stringOTSim, simDeliverSub, lt_irrefl, ↓reduceIte, Bool.or_self,
      Bool.false_eq_true, show k < stringOTCount len κ by omega, ↓reduceDIte, Finset.notMem_empty,
      stringot_simps, OTState.status, Option.isSome_some, Bool.and_self, Option.isSome_none,
      Bool.and_false, Bool.false_and, idealRun_pure]
    exact congrArg (fun f => PMF.pure ((), ({ sub := f } : StringOTSimState _), _)) <|
      _root_.funext fun sid => by grind [Function.update_self, Function.update_of_ne]

/-- Honest-run completeness: when both parties are honest (`C = ∅`), `stringOTProtocol len`
delivers `(fitOTMessages (len κ) msgs).select b` with probability `1`. -/
theorem eval_exec_stringOTHonestEnv (len : ℕ → ℕ) (msgs : OTMessages (List Bool)) (b : Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) ∅
      (stringOTHonestEnv len msgs b) κ z).eval = PMF.pure true := by
  rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (Or.inr (Finset.notMem_empty 1))]
  dsimp only [exec, stringOTHonestEnv, queryParty, queryAdv]
  rw [eval_run_stringOTIdeal, idealRun_query_bind,
    idealStep_inl_of_notMem len κ (Finset.notMem_empty 0)]
  simp only [fotFixedLenInput, ↓reduceIte, Option.isNone_none, PMF.pure_bind]
  rw [idealRun_query_bind, idealStep_inl_of_notMem len κ (Finset.notMem_empty 1)]
  simp only [fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Option.isNone_none,
    PMF.pure_bind]
  rw [idealRun_bind, idealRun_deliverSubLoop len κ msgs b (stringOTCount len κ) le_rfl,
    PMF.pure_bind, idealRun_query_bind, idealStep_inr]
  have hq (sS' : StringOTSimState (stringOTCount len κ)) :
      PMF.map Prod.fst (idealRun len κ ∅
        ((fun a => decide (a = some (OTOutput.delivered ((fitOTMessages (len κ) msgs).select b))))
          <$> ProbOracleComp.query (spec := StringOTExecSpec) (.inl (1, .query)))
        (sS', { msgLen := len κ
                ot := { senderMsgs := some (fitOTMessages (len κ) msgs)
                        receiverChoice := some b, delivered := true } })) = PMF.pure true := by
    rw [map_eq_pure_bind, idealRun_query_bind,
      idealStep_inl_of_notMem len κ (Finset.notMem_empty 1)]
    simp [fotFixedLenInput, OTState.receiverOutput]
  have hdel (c : StringOTCipher) :
      PMF.map Prod.fst (idealRun len κ ∅
        (ProbOracleComp.query (spec := StringOTExecSpec) (.inr (.inr (.outer .deliverCipher))) >>=
          fun _ =>
            (fun a => decide (a = some (OTOutput.delivered
                ((fitOTMessages (len κ) msgs).select b)))) <$>
              ProbOracleComp.query (spec := StringOTExecSpec) (.inl (1, .query)))
        ({ sub := fun sid => if sid < stringOTCount len κ then { delivered := true } else {}
           sentCipher := some c },
         { msgLen := len κ
           ot := { senderMsgs := some (fitOTMessages (len κ) msgs)
                   receiverChoice := some b } })) = PMF.pure true := by
    rw [idealRun_query_bind, idealStep_inr]
    have hall : ({ sub := fun sid => if sid < stringOTCount len κ then { delivered := true } else {}
                   sentCipher := some c, recvCipher := some c } :
        StringOTSimState (stringOTCount len κ)).allDelivered = true := by
      simp [StringOTSimState.allDelivered]
    simp only [stringOTSim, simDeliverCipher, Finset.notMem_empty, not_false_eq_true,
      decide_true, Bool.not_false, Option.isNone_none, Bool.and_true, ↓reduceIte,
      hall, stringot_simps, fotFixedLenBackdoor, Option.isSome_some]
    exact hq _
  simp [stringOTSim, simReadCipher, Finset.notMem_empty, stringot_simps, OTState.status, hdel]

/-! ### Checked boundary witnesses (rushing abort, outer abort, duplicate submission) -/

/-- Rushing-abort boundary witness: after sender `0` sends, receiver `1` chooses, and all `N`
bit-OT sessions are delivered, `readCipher` leaks `some c` while leaving party `1`'s `.query`
equal to `none`, and a subsequent `.abort` yields `some .aborted` (whereas `deliverCipher` yields
`some (.delivered _)` by `eval_exec_stringOTHonestEnv`). -/
private example (msgs : OTMessages (List Bool)) (b : Bool) :
    let len : ℕ → ℕ := fun _ => 1
    let env : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun κ _ => do
      let _ ← queryParty 0 (.send msgs)
      let _ ← queryParty 1 (.choose b)
      stringOTDeliverSubLoop (stringOTCount len κ)
      let rC ← queryAdv (.inr (.outer .readCipher))
      match rC with
      | .inr (.inl (.cipher (some _))) =>
        let outBefore ← queryParty 1 .query
        let _ ← queryAdv (.inr (.outer .abort))
        let outAfter ← queryParty 1 .query
        return decide (outBefore = none ∧ outAfter = some .aborted)
      | _ => return false
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) ∅ env 0 []).eval = PMF.pure true := by
  intro len env
  rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver _ (Or.inr (Finset.notMem_empty 1))]
  dsimp only [exec, env, queryParty, queryAdv]
  rw [eval_run_stringOTIdeal, idealRun_query_bind,
    idealStep_inl_of_notMem len 0 (Finset.notMem_empty 0)]
  simp only [fotFixedLenInput, ↓reduceIte, Option.isNone_none, PMF.pure_bind]
  rw [idealRun_query_bind, idealStep_inl_of_notMem len 0 (Finset.notMem_empty 1)]
  simp only [fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Option.isNone_none,
    PMF.pure_bind]
  rw [idealRun_bind, idealRun_deliverSubLoop len 0 msgs b (stringOTCount len 0) le_rfl,
    PMF.pure_bind, idealRun_query_bind, idealStep_inr]
  have htail (c : StringOTCipher) :
      PMF.map Prod.fst (idealRun len 0 ∅
        (ProbOracleComp.query (spec := StringOTExecSpec) (.inl (1, .query)) >>= fun outBefore =>
          ProbOracleComp.query (spec := StringOTExecSpec) (.inr (.inr (.outer .abort))) >>=
            fun _ =>
              (fun a => decide (outBefore = none) && decide (a = some .aborted)) <$>
                ProbOracleComp.query (spec := StringOTExecSpec) (.inl (1, .query)))
        ({ sub := fun sid => if sid < stringOTCount len 0 then { delivered := true } else {}
           sentCipher := some c },
         { msgLen := len 0
           ot := { senderMsgs := some (fitOTMessages (len 0) msgs)
                   receiverChoice := some b } })) = PMF.pure true := by
    rw [idealRun_query_bind, idealStep_inl_of_notMem len 0 (Finset.notMem_empty 1)]
    simp only [fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      OTState.receiverOutput, Bool.false_eq_true, PMF.pure_bind]
    rw [idealRun_query_bind, idealStep_inr]
    simp only [stringOTSim, Finset.notMem_empty, decide_false, Option.isSome_none, Bool.or_self,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self, stringot_simps,
      fotFixedLenBackdoor]
    rw [map_eq_pure_bind, idealRun_query_bind,
      idealStep_inl_of_notMem len 0 (Finset.notMem_empty 1)]
    simp [fotFixedLenInput, OTState.receiverOutput]
  simp [stringOTSim, simReadCipher, Finset.notMem_empty, stringot_simps, OTState.status, htail]

/-- Boundary witness: explicit outer abort before delivery yields `some .aborted` on honest poll. -/
private example :
    let env : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun _ _ => do
      let _ ← queryAdv (.inr (.outer .abort))
      let out ← queryParty 1 .query
      return decide (out = some .aborted)
    (exec (stringOTProtocol (fun _ => 2)) (dummyAdversary 2 _ _) ∅ env 0 []).eval =
      PMF.pure true := by
  intro env
  rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver _ (Or.inr (Finset.notMem_empty 1))]
  dsimp only [exec, env, queryAdv, queryParty]
  rw [eval_run_stringOTIdeal, idealRun_query_bind, idealStep_inr]
  simp only [stringOTSim, Finset.notMem_empty, decide_false, Option.isSome_none, Bool.or_self,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self, stringot_simps,
    fotFixedLenBackdoor]
  rw [idealRun_query_bind, idealStep_inl_of_notMem (fun _ => 2) 0 (Finset.notMem_empty 1)]
  simp [fotFixedLenInput, OTState.receiverOutput]

/-- Boundary witness: duplicate `send` and duplicate `choose` are ignored (write-once), and
corrupted-sender (`C = {0}`) and corrupted-receiver (`C = {1}`) bounds are non-vacuous. -/
private example (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
    (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) :
    (exec (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _)
      ({0} : Finset (Fin 2)) Z 0 []).eval =
      (exec (fotFixedLen (fun _ => 1)).toProtocol (stringOTSim (fun _ => 1))
        ({0} : Finset (Fin 2)) Z 0 []).eval ∧
    advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
      (dummyAdversary 2 _ _) (stringOTSim (fun _ => 1)) ({1} : Finset (Fin 2)) Z 0 [] ≤
      (2 : ℝ≥0)⁻¹ ^ 1 ∧
    (fotFixedLenInput 0 (.send ⟨[false], [false]⟩)
      (fotFixedLenInput 0 (.send ⟨[true], [false]⟩) { msgLen := 1 }).2).2.ot.senderMsgs =
      some ⟨[true], [false]⟩ ∧
    (fotFixedLenInput 1 (.choose true)
      (fotFixedLenInput 1 (.choose false) { msgLen := 1 }).2).2.ot.receiverChoice =
      some false :=
  ⟨eval_exec_stringOT_dummy_eq_of_not_corruptReceiver _ (Or.inl (by simp)) Z 0 [],
   advantage_stringOT_dummy_le _ {1} Z 0 [], rfl, rfl⟩

end Cslib.Crypto.Protocols.UC
