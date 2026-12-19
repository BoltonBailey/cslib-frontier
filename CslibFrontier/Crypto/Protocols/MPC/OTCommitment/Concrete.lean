/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Serial.CompleteSender
public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Serial.Receiver
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds and tightness attacks for OT-based commitment

This module lifts the information-theoretic and simulation guarantees of the ideal-OT commitment
modules (`OTCommitment`, `Extraction`, `Equivocation`, `CompleteSender`, `SenderProgram`,
`Program`, and `Serial`) into concrete `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.IndistinguishableWithin` bounds, accompanied by general-`k` tightness attacks:

1. **Malicious-sender double-opening binding (`bindingGame_succWithin`)**: along any round schedule
   `k : ℕ → ℕ`, every sender succeeds with probability at most `(2 : ℝ≥0)⁻¹ ^ k n` for arbitrary
   `{Resource, Within}` adversary classes (one-sided search game; no distinguisher). The
   general-`k` constant-table sender `bindingGuessAdversary` attains exact probability
   `(2 : ℝ≥0)⁻¹ ^ k` (`succProbability_bindingGuessAdversary_eq`).
2. **Malicious-sender extraction simulation (`extraction_indistinguishableWithin`,
   `completeSender_indistinguishableWithin`, `serialSender_indistinguishableWithin`)**: real
   execution (whether stand-alone, `completeSenderReal`, or through `OTCommitment.Serial.world`,
   matching `completeSenderRealGame` pointwise by `serialSenderRealGame_eq_completeSenderRealGame`)
   and ideal simulation are indistinguishable within `(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)` for
   arbitrary distinguishers. Along `k n = 2 * n`, this concrete bound recovers `Negligible`
   distinguishing advantage (`completeSender_two_mul_negligible_of_concrete`).
3. **General-`k` certified `IsOraclePPTOn` extraction-gap tightness (`halfFlipSenderProgram`,
   `advantage_completeSender_halfFlipSenderProgram`)**: submitting `k / 2` parity-`1` tables and
   `k - k / 2` parity-`0` tables forces `extract = false` (exploiting majority tie-breaking at even
   `k`) and achieves exact distinguishing advantage `(2 : ℝ≥0)⁻¹ ^ (k - k / 2)` in `k + 2` external
   queries (`isQueryBounded_halfFlipSenderProgram`) and uniform oracle PPT
   (`halfFlipSenderProgram_isOraclePPT`). Consequently no concrete `IndistinguishableWithin` bound
   below `(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)` holds against query-bounded adversaries
   (`not_completeSender_withinQueries_lt`).
4. **Delayed-opening corrupted-receiver equivocation & serial bridge
   (`equivocation_indistinguishableWithin`, `serialReceiver_indistinguishableWithin`)**: exact
   `0`-error `Game.IndistinguishableWithin` bounds connecting `OTCommitment.equivocation_bind` and
   the explicit-schedule serial bridge `OTCommitment.Serial.receiverAdapter` to
   `receiverClosedProgram` and `receiverReal`. In `serialReceiverRealGame`,
   `Serial.receiverAdapter`'s raw wire-opening component `raw` is projected away because it is
   uniquely determined by the decoded opening passed to `finish`.

No universal PPT-simulator realization over arbitrary `Receiver State` or arbitrary interleavings
of `OTCommitment.Serial.world` is claimed here.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.OTCommitment.BindingAdversary`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.bindingExperiment`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.bindingGuessAdversary`: double-opening binding
  adversary interface and general-`k` tightness attack.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.ExtractionChallenge`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.extractionRealGame`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.extractionIdealGame`: stand-alone extraction games.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.CompleteSenderChallenge`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.completeSenderRealGame`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.completeSenderIdealGame`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.serialSenderRealGame`: complete and serial-world
  malicious-sender games.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.halfFlipSenderProgram`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.halfFlipDistinguisher`: certified oracle-PPT sender
  and distinguisher matching the extraction gap `(2 : ℝ≥0)⁻¹ ^ (k - k / 2)`.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.EquivocationChallenge`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.equivocationRealGame`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.equivocationIdealGame`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.SerialReceiverChallenge`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.serialReceiverRealGame`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.serialReceiverIdealGame`: delayed-opening equivocation
  and serial corrupted-receiver games.

## Main results

* `Cslib.Crypto.Protocols.MPC.OTCommitment.bindingGame_succWithin`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.succProbability_bindingGuessAdversary_eq`: unconditional
  `(2 : ℝ≥0)⁻¹ ^ k n` binding bound and matching general-`k` tightness witness.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.extraction_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.completeSender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.serialSender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.completeSender_two_mul_negligible_of_concrete`: concrete
  `(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)` extraction bounds and `Negligible` recovery at `k n = 2 * n`.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.isQueryBounded_halfFlipSenderProgram`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.halfFlipSenderProgram_isOraclePPT`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.advantage_completeSender_halfFlipSenderProgram`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.not_completeSender_withinQueries_lt`: query-bounded
  extraction tightness refuting tighter `IndistinguishableWithin` bounds.
* `Cslib.Crypto.Protocols.MPC.OTCommitment.equivocation_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.OTCommitment.serialReceiver_indistinguishableWithin`: exact
  `0`-error delayed-opening equivocation and serial receiver simulation bounds.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.OTCommitment

open Cslib Cslib.Crypto Cslib.Probability Crypto.Protocols.Commitment Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem coe_advantage_le_of_coupledWithin {α : Type} {μ ν : PMF α} {m : ℕ}
    (h : PMF.CoupledWithin μ ν ((2 : ℝ≥0∞)⁻¹ ^ m)) (D : α → Game) :
    Game.advantage (μ.bind D) (ν.bind D) ≤ (2 : ℝ≥0)⁻¹ ^ m := by
  have hcoe : ((2 : ℝ≥0∞)⁻¹ ^ m) = (((2 : ℝ≥0)⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  rw [hcoe] at h
  exact Game.advantage_bind_le_of_closeTo h.closeTo D

/-! ### 1. Double-opening binding bound and general-`k` tightness -/

/-- A concrete double-opening binding adversary for `k` OT commitment rounds. -/
structure BindingAdversary (k : ℕ) where
  /-- Private sender state type. -/
  State : Type
  /-- Stateful table-selection strategy. -/
  sender : Sender State
  /-- Initial state distribution. -/
  initial : PMF State
  /-- Post-commit randomized choice of two opposite-bit openings (or `none` to abort). -/
  finish : State → PMF (Option (Opening k × Opening k))

/-- Boolean double-opening experiment packaged as a `Game` for `Game.SuccWithin`. -/
@[expose] noncomputable def bindingExperiment (k : ℕ → ℕ)
    (adv : (n : ℕ) → BindingAdversary (k n)) (n : ℕ) : Game :=
  bindingGame (adv n).sender (k n) (adv n).initial (adv n).finish

/-- **Concrete malicious-sender binding (`Game.SuccWithin`)**: for every round schedule `k` and
arbitrary `{Resource, Within}`, double-opening success is at most `(2 : ℝ≥0)⁻¹ ^ k n`. -/
theorem bindingGame_succWithin {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → ((n : ℕ) → BindingAdversary (k n)) → Prop) :
    Game.SuccWithin (bindingExperiment k) Within (fun n _ => (2 : ℝ≥0)⁻¹ ^ k n) := by
  intro n _ adv _
  ennreal_to_nnreal [Game.succProbability] using
    binding (adv n).sender (k n) (adv n).initial (adv n).finish

/-- Constant all-`false` table sender used for the binding tightness attack. -/
private noncomputable def zeroTableSender : Sender Unit :=
  { choose := fun _ _ => PMF.pure (fun _ => false, ()), receive := fun _ _ => () }

/-- Explicit `k`-round double-opening attack that submits all-`false` tables and outputs the pair
`(opening false 0, opening true 0)`, which simultaneously matches `choices = fun _ => false`. -/
noncomputable def bindingGuessAdversary (k : ℕ) : BindingAdversary k where
  State := Unit
  sender := zeroTableSender
  initial := PMF.pure ()
  finish := fun _ => PMF.pure (some (opening false (fun _ => false), opening true (fun _ => false)))

private theorem doubleOpens_bindingGuess_iff {k : ℕ} (c : Fin k → Bool) :
    doubleOpens c (fun _ => false)
      (some (opening false (fun _ => false), opening true (fun _ => false))) = true ↔
      c = fun _ => false := by
  simp only [doubleOpens, decide_eq_true_eq, Accepts, opening, Bool.false_xor]
  constructor
  · intro h
    funext i
    have hi := (h.2 i).2
    cases hci : c i <;> simp [hci] at hi ⊢
  · rintro rfl
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp

private theorem senderTables_zeroTableSender (k : ℕ) :
    senderTables zeroTableSender k () = PMF.pure (fun _ _ => false, ()) := by
  induction k with
  | zero =>
    simp only [senderTables_zero, Probability.PMF.monad_pure_eq_pure]
    congr 2; funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [senderTables_succ, zeroTableSender, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_bind] at ih ⊢
    rw [ih, PMF.pure_bind]
    congr 2; funext i; cases i using Fin.cases <;> rfl

/-- For every `k : ℕ`, `bindingGuessAdversary k` attains exact success probability `(2 : ℝ≥0)⁻¹ ^ k`
against `bindingGame`. -/
theorem succProbability_bindingGuessAdversary_eq (k : ℕ) :
    Game.succProbability (bindingGame (bindingGuessAdversary k).sender k
      (bindingGuessAdversary k).initial (bindingGuessAdversary k).finish) = (2 : ℝ≥0)⁻¹ ^ k := by
  have hgame : bindingGame (bindingGuessAdversary k).sender k
      (bindingGuessAdversary k).initial (bindingGuessAdversary k).finish =
      (PMF.uniformOfFintype (Fin k → Bool)).map (fun c => decide (c = fun _ => false)) := by
    simp only [bindingGame, bindingGuessAdversary, senderRun_eq, senderTables_zeroTableSender,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      Function.comp_def, PMF.pure_bind, PMF.map]
    congr 2 with c : 1
    exact congrArg PMF.pure (Bool.eq_iff_iff.mpr
      ((doubleOpens_bindingGuess_iff c).trans (iff_of_eq decide_eq_true_eq).symm))
  have huniq : Unique {c : Fin k → Bool // decide (c = fun _ => false) = true} :=
    ⟨⟨⟨fun _ => false, decide_eq_true_eq.mpr rfl⟩⟩, fun a =>
      Subtype.ext ((iff_of_eq decide_eq_true_eq).mp a.property)⟩
  let _ : Unique {c : Fin k → Bool // decide (c = fun _ => false) = true} := huniq
  have hcard : Nat.card {c : Fin k → Bool // decide (c = fun _ => false) = true} = 1 :=
    Nat.card_eq_fintype_card.trans Fintype.card_unique
  ennreal_to_nnreal [Game.succProbability, hgame, Probability.PMF.uniformOfFintype_map_apply,
    hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, one_div, inv_pow]

/-! ### 2. Extraction & complete-sender `Game.IndistinguishableWithin` and asymptotics -/

/-- A stand-alone corrupted-sender instance paired with a Boolean distinguisher on
`(Option Bool × State × Output)`. -/
structure ExtractionChallenge (k : ℕ) where
  /-- Sender commit state type. -/
  State : Type
  /-- Auxiliary adversary output type. -/
  Output : Type
  /-- Corrupted sender strategy. -/
  sender : Sender State
  /-- Initial state distribution. -/
  initial : PMF State
  /-- Post-commit opening strategy. -/
  finish : State → PMF (Option (Bool × Opening k) × Output)
  /-- Distinguisher observing `(receiverResult, finalState, auxOutput)`. -/
  distinguisher : Option Bool × State × Output → Game

/-- Real stand-alone extraction distinguishing game. -/
@[expose] noncomputable def extractionRealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → ExtractionChallenge (k n)) (n : ℕ) : Game :=
  (realOpening (adv n).sender (k n) (adv n).initial (adv n).finish).bind (adv n).distinguisher

/-- Ideal stand-alone extraction distinguishing game with commit-boundary extractor. -/
@[expose] noncomputable def extractionIdealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → ExtractionChallenge (k n)) (n : ℕ) : Game :=
  (simulatedOpening (adv n).sender (k n) (adv n).initial (adv n).finish).bind
    (adv n).distinguisher

/-- **Concrete stand-alone extraction simulation (`Game.IndistinguishableWithin`)**: real and
simulated sender output distributions have advantage at most `(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)` for
arbitrary `{Resource, Within}` and arbitrary unbounded distinguishers. -/
theorem extraction_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → ((n : ℕ) → ExtractionChallenge (k n)) → Prop) :
    Game.IndistinguishableWithin (extractionRealGame k) (extractionIdealGame k) Within
      (fun n _ => (2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)) := by
  intro n _ adv _
  exact coe_advantage_le_of_coupledWithin
    (simulatedOpening_coupled (adv n).sender (k n) (adv n).initial (adv n).finish)
    (adv n).distinguisher

/-- A complete function-oracle sender program paired with a Boolean distinguisher on
`(receipt, terminalObservation, output)`. -/
structure CompleteSenderChallenge where
  /-- Auxiliary adversary output type. -/
  Output : Type
  /-- Complete function-oracle sender program. -/
  program : FunctionOracleComp SenderOperation Output
  /-- Boolean distinguisher on public observations and adversary output. -/
  distinguisher : Phased.Observation × Phased.Observation × Output → Game

/-- Real `completeSenderReal` distinguishing game at round schedule `k`. -/
@[expose] noncomputable def completeSenderRealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → CompleteSenderChallenge) (n : ℕ) : Game :=
  (ProbComp.eval (completeSenderReal (k n) (adv n).program)).bind (adv n).distinguisher

/-- Ideal `completeSenderIdeal` distinguishing game at round schedule `k`. -/
@[expose] noncomputable def completeSenderIdealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → CompleteSenderChallenge) (n : ℕ) : Game :=
  (ProbComp.eval (completeSenderIdeal (k n) (adv n).program)).bind (adv n).distinguisher

/-- Serial role-local distinguishing game running `Serial.senderAdapter` in `Serial.world (k n)`. -/
@[expose] noncomputable def serialSenderRealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → CompleteSenderChallenge) (n : ℕ) : Game :=
  ((Serial.world (k n)).eval (Serial.senderAdapter (k n) (adv n).program)).bind
    (adv n).distinguisher

/-- **Concrete complete-sender simulation (`Game.IndistinguishableWithin`)**: real complete-sender
execution and ideal phased-world simulation are indistinguishable within
`(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)` for arbitrary `{Resource, Within}`. -/
theorem completeSender_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → ((n : ℕ) → CompleteSenderChallenge) → Prop) :
    Game.IndistinguishableWithin (completeSenderRealGame k) (completeSenderIdealGame k) Within
      (fun n _ => (2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)) := by
  intro n _ adv _
  exact coe_advantage_le_of_coupledWithin
    (completeSender_coupled (k n) (adv n).program) (adv n).distinguisher

/-- `OTCommitment.Serial.world` execution via `Serial.senderAdapter` equals `completeSenderRealGame`
pointwise. -/
theorem serialSenderRealGame_eq_completeSenderRealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → CompleteSenderChallenge) (n : ℕ) :
    serialSenderRealGame k adv n = completeSenderRealGame k adv n := by
  simp only [serialSenderRealGame, completeSenderRealGame, Serial.eval_senderAdapter]

/-- **Concrete serial-world sender simulation (`Game.IndistinguishableWithin`)**: executing a
complete sender inside `OTCommitment.Serial.world (k n)` under the honest-receiver scheduler is
indistinguishable from `completeSenderIdeal` within `(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)`. -/
theorem serialSender_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → ((n : ℕ) → CompleteSenderChallenge) → Prop) :
    Game.IndistinguishableWithin (serialSenderRealGame k) (completeSenderIdealGame k) Within
      (fun n _ => (2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)) := by
  intro n r adv hw
  rw [serialSenderRealGame_eq_completeSenderRealGame]
  exact completeSender_indistinguishableWithin k Within n r adv hw

/-- **Asymptotic recovery (`Negligible`) along `k n = 2 * n`**: directly from
`completeSender_indistinguishableWithin`, distinguishing advantage between `completeSenderReal` and
`completeSenderIdeal` is negligible for every environment. -/
theorem completeSender_two_mul_negligible_of_concrete (adv : (n : ℕ) → CompleteSenderChallenge) :
    Negligible (fun n => Game.advantage
      (completeSenderRealGame (fun m => 2 * m) adv n)
      (completeSenderIdealGame (fun m => 2 * m) adv n)) :=
  negligible_of_eventually_le senderClosedProgram_negligible_error
    (Filter.Eventually.of_forall fun n =>
      completeSender_indistinguishableWithin (Resource := Unit) (fun m => 2 * m)
        (fun _ _ _ => True) n () adv trivial)

/-! ### 3. General-`k` certified `IsOraclePPT` extraction-gap tightness (`2⁻¹ ^ ⌈k / 2⌉`) -/

/-- One OT table-submission query step with parity `b` and constant `Unit` result. -/
private def submitTableStep (b : Bool) (_ : Unit) : FunctionOracleComp SenderOperation Unit := do
  let _ ← List.take 0 <$> ProbOracleComp.query (SenderOperation.table (table b false), [])
  return ()

private theorem isQueryBounded_submitTableStep (b : Bool) :
    ProbOracleComp.IsQueryBounded (submitTableStep b ()) 1 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure () 0

/-- General-`k` extraction-boundary sender: submits `k / 2` parity-`true` tables followed by
`k - k / 2` parity-`false` tables, seals, and opens to `true` with constant `(false, true)` pairs.
Because `strictMajority` resolves ties (`k` even) and strict deficits (`k` odd) to `false`, the
extractor fixes `false`, whereas honest OT delivers `true` with exact probability
`(2 : ℝ≥0)⁻¹ ^ (k - k / 2)`. -/
def halfFlipSenderProgram (k : ℕ) : FunctionOracleComp SenderOperation Unit := do
  let _ ← OracleComp.iterate (k / 2) (submitTableStep true) ()
  let _ ← OracleComp.iterate (k - k / 2) (submitTableStep false) ()
  let _ ← List.take 0 <$> ProbOracleComp.query (SenderOperation.seal, [])
  let _ ← List.take 0 <$> ProbOracleComp.query
    (SenderOperation.open true, openingWord (k := k) (opening true (fun _ => false)))
  return ()

/-- `halfFlipSenderProgram k` makes at most `k + 2` external oracle queries for every `k : ℕ`. -/
theorem isQueryBounded_halfFlipSenderProgram (k : ℕ) :
    ProbOracleComp.IsQueryBounded (halfFlipSenderProgram k) (k + 2) := by
  unfold halfFlipSenderProgram
  rw [show k + 2 = k / 2 * 1 + ((k - k / 2) * 1 + 2) by omega]
  refine (OracleComp.IsCostBounded.iterate (fun _ => isQueryBounded_submitTableStep true)
    (k / 2) ()).bind fun _ =>
    (OracleComp.IsCostBounded.iterate (fun _ => isQueryBounded_submitTableStep false)
      (k - k / 2) ()).bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure () 0

private theorem openingWord_true_false (k : ℕ) :
    openingWord (k := k) (opening true (fun _ => false)) =
      List.replicate k false ++ List.replicate k true := by
  simp [openingWord, opening, List.ofFn_const]

/-- `halfFlipSenderProgram` is uniformly strict oracle PPT in the unary round count `k`. -/
theorem halfFlipSenderProgram_isOraclePPT :
    IsOraclePPTOn encUnary (encFinite Unit) halfFlipSenderProgram := by
  have _ : ComputableInPolyTime
      (fun k : ℕ => openingWord (k := k) (opening true (fun _ => false))) encUnary encBits := by
    simp_rw [openingWord_true_false]
    realize_ppt
  have hstep (b : Bool) : IsOraclePPTOn (encFinite Unit) (encFinite Unit) (submitTableStep b) := by
    realize_ppt [submitTableStep]
  have _ := IsOraclePPTOn.iterate_of_bounded_growth (count := fun k => k - k / 2)
    (by realize_ppt) (.const ()) (hstep false) (growth := 0) (fun _ _ _ => le_rfl)
  have _ := IsOraclePPTOn.iterate_of_bounded_growth (count := fun k => k / 2)
    (by realize_ppt) (.const ()) (hstep true) (growth := 0) (fun _ _ _ => le_rfl)
  realize_ppt [halfFlipSenderProgram]

private def halfFlipSession (k : ℕ) : Session :=
  { tables := List.replicate (k / 2) (table true false) ++
      List.replicate (k - k / 2) (table false false)
    sealed := true
    stopped := true
    submission := some (true, openingWord (k := k) (opening true (fun _ => false))) }

private theorem advance_table_lt (k : ℕ) (v : Fin 4 → Bool) (s : Session)
    (hstop : s.stopped = false) (hseal : s.sealed = false) (hlt : s.tables.length < k) :
    s.advance k (SenderOperation.table v, []) =
      { s with tables := s.tables ++ [v] } := by
  simp only [Session.advance, hstop, Bool.false_eq_true, ite_false, hseal, hlt, ite_true]

private theorem runWith_iterate_submitTableStep (k : ℕ) (b : Bool) (m : ℕ) (s : Session)
    (hstop : s.stopped = false) (hseal : s.sealed = false) (hlen : s.tables.length + m ≤ k) :
    ProbOracleComp.runWith (fun request (st : Session) => PMF.pure ([], st.advance k request))
        (OracleComp.iterate m (submitTableStep b) ()) s =
      PMF.pure ((), { s with tables := s.tables ++ List.replicate m (table b false) }) := by
  induction m generalizing s with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, List.replicate_zero,
      List.append_nil]
  | succ m ih =>
    have hlt : s.tables.length + m < k := by omega
    rw [OracleComp.iterate_succ]
    simp only [submitTableStep, map_eq_pure_bind, bind_assoc, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [ih s hstop hseal (by omega), PMF.pure_bind]
    have hlt' :
        ({ s with tables := s.tables ++ List.replicate m (table b false) } :
          Session).tables.length < k := by
      simpa only [List.length_append, List.length_replicate] using hlt
    rw [advance_table_lt k (table b false)
      { s with tables := s.tables ++ List.replicate m (table b false) } hstop hseal hlt']
    simp only [List.append_assoc, List.replicate_succ']

private theorem sessionProgram_halfFlipSenderProgram (k : ℕ) :
    ProbComp.eval (sessionProgram k (halfFlipSenderProgram k)) =
      PMF.pure ((), halfFlipSession k) := by
  have hklen : (List.replicate (k / 2) (table true false) ++
      List.replicate (k - k / 2) (table false false)).length = k := by
    simp only [List.length_append, List.length_replicate]
    omega
  simp only [sessionProgram, halfFlipSenderProgram, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbComp.eval_pure]
  rw [ProbOracleComp.runWith_bind, runWith_iterate_submitTableStep k true (k / 2) Session.initial
    rfl rfl (by simp [Session.initial]; omega), PMF.pure_bind]
  simp only [Session.initial, List.nil_append]
  rw [ProbOracleComp.runWith_bind, runWith_iterate_submitTableStep k false (k - k / 2)
    { tables := List.replicate (k / 2) (table true false) } rfl rfl
    (by simp only [List.length_replicate]; omega), PMF.pure_bind]
  simp only [map_eq_pure_bind, bind_assoc, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_bind, Session.advance,
    Bool.false_eq_true, ite_false, hklen, ite_true, halfFlipSession]

private theorem extracted_halfFlipSession (k : ℕ) :
    (halfFlipSession k).extracted = false := by
  rw [Session.extracted, extractPairs, BitString.listStrictMajority_eq_decide_count]
  simp only [halfFlipSession, List.map_append, List.map_replicate, table,
    fin4ToBoolPair_boolPairToFin4, Bool.false_eq_true, ite_false, ite_true, Bool.false_xor,
    List.length_append, List.length_replicate, List.count_append, List.count_replicate,
    beq_self_eq_true, decide_eq_false_iff_not, not_lt]
  have hbeq : (false == true) = false := rfl
  simp only [hbeq, Bool.false_eq_true, ite_false, add_zero]
  omega

private theorem halfFlipSession_tables_getElem {k : ℕ} (i : Fin k)
    (hlt : i.val < (halfFlipSession k).tables.length) :
    (halfFlipSession k).tables[i.val]'hlt =
      if i.val < k / 2 then table true false else table false false := by
  simp only [halfFlipSession]
  split_ifs with hi
  · rw [List.getElem_append_left (by simpa only [List.length_replicate] using hi),
      List.getElem_replicate]
  · rw [List.getElem_append_right (by simpa only [List.length_replicate] using Nat.le_of_not_lt hi),
      List.getElem_replicate]

private theorem openPairs_halfFlip_iff {k : ℕ} (c : Fin k → Bool) :
    openPairs (List.ofFn c) (selectedBits (halfFlipSession k).tables (List.ofFn c))
        ((halfFlipSession k).opening k) = some true ↔
      ∀ i : Fin k, k / 2 ≤ i.val → c i = false := by
  have hdec : decodeOpening k ((halfFlipSession k).opening k) =
      some (true, opening true (fun _ => false)) :=
    decodeOpening_openingWord true (opening true (fun _ => false))
  have hlen : (halfFlipSession k).tables.length = k := by
    simp only [halfFlipSession, List.length_append, List.length_replicate]
    omega
  have hts : List.ofFn (fun i : Fin k =>
      (halfFlipSession k).tables[i.val]'(by rw [hlen]; exact i.isLt)) =
      (halfFlipSession k).tables :=
    (List.ofFn_congr hlen.symm _).trans List.ofFn_getElem
  have hacc_iff :
      Accepts c
        (fun i => ((halfFlipSession k).tables[i.val]'(by rw [hlen]; exact i.isLt))
          (boolPairToFin4 (false, c i)))
        true (opening true (fun _ => false)) ↔
      ∀ i : Fin k, k / 2 ≤ i.val → c i = false := by
    refine ⟨fun hacc i hi => ?_, fun hc i => ?_⟩
    · have hmatch := (hacc i).2
      dsimp only at hmatch
      rw [halfFlipSession_tables_getElem i] at hmatch
      simp only [not_lt_of_ge hi, ↓reduceIte] at hmatch
      cases hci : c i <;> simp [opening, table, fin4ToBoolPair_boolPairToFin4, hci] at hmatch ⊢
    · refine ⟨by simp [opening], ?_⟩
      dsimp only
      rw [halfFlipSession_tables_getElem i]
      by_cases hi : i.val < k / 2
      · simp only [hi, ↓reduceIte]
        cases hci : c i <;> simp [opening, table, fin4ToBoolPair_boolPairToFin4]
      · simp only [hi, ↓reduceIte, hc i (Nat.le_of_not_lt hi)]
        simp [opening, table, fin4ToBoolPair_boolPairToFin4]
  rw [← hts, selectedBits_ofFn, openPairs_decodeOpening, hdec]
  simp [openResult, hacc_iff]

/-- Deterministic Boolean test checking whether the terminal observation accepted `true`. -/
noncomputable def halfFlipDistinguisher :
    Phased.Observation × Phased.Observation × Unit → Game :=
  fun (_, obs, _) => PMF.pure (obs == Phased.Observation.opened true)

private theorem openPairs_halfFlip_ne_false (k : ℕ) (choices : List Bool) :
    openPairs choices (selectedBits (halfFlipSession k).tables choices)
      ((halfFlipSession k).opening k) ≠ some false := by
  have hsub : (halfFlipSession k).opening k =
      some (true, List.replicate k (false, true)) := by
    simp only [halfFlipSession, Session.opening, openingWord_true_false,
      Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_replicate,
      ← Nat.two_mul, ite_true]
    rw [List.take_left' (by simp), List.drop_left' (by simp), List.zip_replicate, Nat.min_self]
  unfold openPairs
  rw [hsub]
  dsimp only [Option.elim]
  split_ifs <;> simp

private theorem succProbability_ideal_halfFlip (k : ℕ) :
    (ProbComp.eval (completeSenderIdeal k (halfFlipSenderProgram k))).bind
      halfFlipDistinguisher = PMF.pure false := by
  have hext := extracted_halfFlipSession k
  have hobs (c : Fin k → Bool) :
      Phased.observe ((halfFlipSession k).idealStore k (List.ofFn c)
        (selectedBits (halfFlipSession k).tables (List.ofFn c))) ≠
        Phased.Observation.opened true := by
    have hs : (halfFlipSession k).stopped = true := rfl
    have hseal : (halfFlipSession k).sealed = true := rfl
    have hne : openPairs (List.ofFn c)
        (selectedBits (halfFlipSession k).tables (List.ofFn c))
        ((halfFlipSession k).opening k) ≠ some (halfFlipSession k).extracted := by
      rw [hext]
      exact openPairs_halfFlip_ne_false k (List.ofFn c)
    have hbeq : (openPairs (List.ofFn c)
        (selectedBits (halfFlipSession k).tables (List.ofFn c))
        ((halfFlipSession k).opening k) == some (halfFlipSession k).extracted) = false :=
      beq_false_of_ne hne
    simp only [Session.idealStore, hs, hseal, hbeq, Bool.and_false, Bool.false_eq_true,
      ite_false, ite_true, Phased.observe]
    decide
  have hzero : ∀ c : Fin k → Bool,
      (Phased.observe ((halfFlipSession k).idealStore k (List.ofFn c)
        (selectedBits (halfFlipSession k).tables (List.ofFn c))) ==
        Phased.Observation.opened true) = false :=
    fun c => beq_false_of_ne (hobs c)
  simp only [eval_completeSenderIdeal, sessionProgram_halfFlipSenderProgram, PMF.pure_bind,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    halfFlipDistinguisher, PMF.bind_bind, hzero, PMF.bind_const]

private theorem card_halfFlip_good (k : ℕ) :
    Nat.card {c : Fin k → Bool // ∀ i : Fin k, k / 2 ≤ i.val → c i = false} = 2 ^ (k / 2) := by
  rw [← Nat.card_congr (BitString.zeroExtendEquiv (Nat.div_le_self k 2)), Nat.card_eq_fintype_card,
    BitString.card]

private theorem succProbability_real_halfFlip (k : ℕ) :
    Game.succProbability
      ((ProbComp.eval (completeSenderReal k (halfFlipSenderProgram k))).bind
        halfFlipDistinguisher) = (2 : ℝ≥0)⁻¹ ^ (k - k / 2) := by
  have hobs (c : Fin k → Bool) :
      ((halfFlipSession k).observation k (List.ofFn c)
          (selectedBits (halfFlipSession k).tables (List.ofFn c)) ==
        Phased.Observation.opened true) =
        decide (∀ i : Fin k, k / 2 ≤ i.val → c i = false) := by
    have hnone := openPairs_halfFlip_ne_false k (List.ofFn c)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← openPairs_halfFlip_iff]
    simp only [Session.observation, halfFlipSession]
    cases hop : openPairs (List.ofFn c) _ _ with
    | none => simp [Option.elim]
    | some b =>
      cases b
      · exfalso; exact hnone hop
      · simp [Option.elim]
  have hr : (ProbComp.eval (completeSenderReal k (halfFlipSenderProgram k))).bind
      halfFlipDistinguisher = (PMF.uniformOfFintype (Fin k → Bool)).map
        (fun c => decide (∀ i : Fin k, k / 2 ≤ i.val → c i = false)) := by
    simp only [eval_completeSenderReal, sessionProgram_halfFlipSenderProgram, PMF.pure_bind,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      halfFlipDistinguisher, PMF.bind_bind, hobs, PMF.map]
    rfl
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, hr,
    Probability.PMF.uniformOfFintype_map_apply]
  simp only [decide_eq_true_eq]
  rw [card_halfFlip_good k]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hk : k = k / 2 + (k - k / 2) := by omega
  rw [show (2 : ℝ≥0∞) ^ k = (2 : ℝ≥0∞) ^ (k / 2) * (2 : ℝ≥0∞) ^ (k - k / 2) by
    rw [← pow_add, ← hk]]
  rw [div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul,
    ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, ENNReal.inv_pow]

/-- Exact distinguishing advantage of `halfFlipSenderProgram k` with `halfFlipDistinguisher`
between `completeSenderReal` and `completeSenderIdeal`: equals `(2 : ℝ≥0)⁻¹ ^ (k - k / 2)` for
every `k : ℕ`. -/
theorem advantage_completeSender_halfFlipSenderProgram (k : ℕ) :
    Game.advantage
      ((ProbComp.eval (completeSenderReal k (halfFlipSenderProgram k))).bind
        halfFlipDistinguisher)
      ((ProbComp.eval (completeSenderIdeal k (halfFlipSenderProgram k))).bind
        halfFlipDistinguisher) = (2 : ℝ≥0)⁻¹ ^ (k - k / 2) := by
  rw [Game.advantage, succProbability_real_halfFlip, succProbability_ideal_halfFlip]
  simp [Game.succProbability]

private noncomputable def halfFlipChallenge (k : ℕ → ℕ) (n : ℕ) : CompleteSenderChallenge where
  Output := Unit
  program := halfFlipSenderProgram (k n)
  distinguisher := halfFlipDistinguisher

/-- **Query-bounded extraction tightness**: no `Game.IndistinguishableWithin` bound strictly below
`(2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)` holds for `completeSenderReal` vs `completeSenderIdeal`, even when
adversaries are restricted to `q` external oracle queries with `k n + 2 ≤ q` (witnessed by the
uniform `IsOraclePPTOn` program `halfFlipSenderProgram`). -/
theorem not_completeSender_withinQueries_lt (k : ℕ → ℕ) (ε : ℕ → ℕ → ℝ≥0)
    (n q : ℕ) (hq : k n + 2 ≤ q) (hlt : ε n q < (2 : ℝ≥0)⁻¹ ^ (k n - k n / 2)) :
    ¬ Game.IndistinguishableWithin (completeSenderRealGame k) (completeSenderIdealGame k)
      (fun m r adv => (adv m).program.IsQueryBounded r) ε :=
  Game.IndistinguishableWithin.not_of_lt n q (halfFlipChallenge k)
    ((isQueryBounded_halfFlipSenderProgram (k n)).mono hq)
    (by
      simpa only [completeSenderRealGame, completeSenderIdealGame, halfFlipChallenge,
        advantage_completeSender_halfFlipSenderProgram] using hlt)

/-! ### 4. Delayed-opening equivocation and serial corrupted-receiver bridge -/

/-- Corrupted-receiver equivocation experiment comparing real honest-sender commit/open with
bit-independent commit prefix + `equivocate`. -/
structure EquivocationChallenge (k : ℕ) where
  /-- Receiver private commit state type. -/
  State : Type
  /-- Post-opening continuation output type. -/
  Output : Type
  /-- Adaptive corrupted receiver strategy. -/
  receiver : Receiver State
  /-- Committed bit revealed only at opening. -/
  bit : Bool
  /-- Initial receiver state. -/
  initState : State
  /-- Post-opening continuation receiving transcript, private state, and opening pairs. -/
  finish : (Fin k → Fin 4 × Bool) → State → Opening k → PMF Output
  /-- Boolean distinguisher on the continuation output. -/
  distinguisher : Output → Game

/-- Real delayed-opening execution with honest masks sampled during commit. -/
@[expose] noncomputable def equivocationRealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → EquivocationChallenge (k n)) (n : ℕ) : Game :=
  ((receiverCommit (adv n).receiver (adv n).bit (k n) (adv n).initState).bind
    fun (masks, transcript, final) =>
      (adv n).finish transcript final (opening (adv n).bit masks)).bind
    (adv n).distinguisher

/-- Ideal delayed-opening execution running `receiverRun A false` and `equivocate`. -/
@[expose] noncomputable def equivocationIdealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → EquivocationChallenge (k n)) (n : ℕ) : Game :=
  ((receiverRun (adv n).receiver false (k n) (adv n).initState).bind
    fun (transcript, final) =>
      (adv n).finish transcript final (equivocate (adv n).bit transcript)).bind
    (adv n).distinguisher

/-- **Concrete corrupted-receiver equivocation (`Game.IndistinguishableWithin`, `0` error)**:
delayed opening via `equivocate` has exact distinguishing advantage `0` against honest execution. -/
theorem equivocation_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → ((n : ℕ) → EquivocationChallenge (k n)) → Prop) :
    Game.IndistinguishableWithin (equivocationRealGame k) (equivocationIdealGame k) Within
      (fun _ _ => 0) := by
  intro n _ adv _
  have heq :
      ((receiverCommit (adv n).receiver (adv n).bit (k n) (adv n).initState).bind
        fun (masks, transcript, final) =>
          (adv n).finish transcript final (opening (adv n).bit masks)) =
      ((receiverRun (adv n).receiver false (k n) (adv n).initState).bind
        fun (transcript, final) =>
          (adv n).finish transcript final (equivocate (adv n).bit transcript)) := by
    simpa only [Probability.PMF.monad_bind_eq_bind] using
      equivocation_bind (adv n).receiver (adv n).bit (k n) (adv n).initState (adv n).finish
  dsimp only [equivocationRealGame, equivocationIdealGame]
  rw [heq, Game.advantage_self]

/-- Complete serial corrupted-receiver challenge comparing `OTCommitment.Serial.world` execution
(`Serial.receiverAdapter`) against `receiverClosedProgram` (`Program.lean`). -/
structure SerialReceiverChallenge (k : ℕ) where
  /-- Commit-phase receiver state type. -/
  State : Type
  /-- Post-commit release-decision private state type. -/
  Later : Type
  /-- Continuation output type. -/
  Output : Type
  /-- OT slot-selection program. -/
  choose : ℕ → State → ProbComp (Fin 4 × State)
  /-- State-update program on OT answer. -/
  receive : State → Bool → ProbComp State
  /-- Committed bit. -/
  bit : Bool
  /-- Initial receiver state. -/
  initState : State
  /-- Prefix-only release/abort decision. -/
  plan : (Fin k → Fin 4 × Bool) → State → ProbComp (Bool × Later)
  /-- Post-opening continuation. -/
  finish : (Fin k → Fin 4 × Bool) → State → Later → Phased.Observation →
    Option (Opening k) → ProbComp Output
  /-- Distinguisher on `(receipt, observed, listTranscript, commitState, laterState, out)`. -/
  distinguisher : Phased.Observation × Phased.Observation × List (Fin 4 × Bool) ×
    State × Later × Output → Game

/-- Real execution in `OTCommitment.Serial.world (k n)` projected to list transcript format.
`Serial.receiverAdapter`'s raw wire-opening component `raw` (`_`) is projected away because it is
uniquely determined by the decoded opening passed to `finish`. -/
@[expose] noncomputable def serialReceiverRealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → SerialReceiverChallenge (k n)) (n : ℕ) : Game :=
  (((Serial.world (k n)).eval
      (Serial.receiverAdapter (adv n).choose (adv n).receive (adv n).bit (k n)
        (adv n).initState (adv n).plan (adv n).finish)).map
    (fun (received, observed, transcript, final, later, _, out) =>
      (received, observed, List.ofFn transcript, final, later, out))).bind
    (adv n).distinguisher

/-- Ideal closed-program receiver execution via `receiverClosedProgram`. -/
@[expose] noncomputable def serialReceiverIdealGame (k : ℕ → ℕ)
    (adv : (n : ℕ) → SerialReceiverChallenge (k n)) (n : ℕ) : Game :=
  (ProbComp.eval (receiverClosedProgram (adv n).choose (adv n).receive (adv n).bit (k n)
    (adv n).initState
    (fun listTranscript st => (adv n).plan (fun i => listTranscript.getD i.val (0, false)) st)
    (fun listTranscript st later observed pairs =>
      (adv n).finish (fun i => listTranscript.getD i.val (0, false)) st later observed
        (pairs.map fun ps i c =>
          if c then (ps.getD i.val (false, false)).2 else (ps.getD i.val (false, false)).1)))).bind
    (adv n).distinguisher

private theorem eval_receiverClosedProgram_list (k : ℕ) (adv : SerialReceiverChallenge k) :
    ProbComp.eval (receiverClosedProgram adv.choose adv.receive adv.bit k adv.initState
      (fun l st => adv.plan (fun i => l.getD i.val (0, false)) st)
      (fun l st later obs ps =>
        adv.finish (fun i => l.getD i.val (0, false)) st later obs
          (ps.map fun q i c =>
            if c then (q.getD i.val (false, false)).2
            else (q.getD i.val (false, false)).1))) =
    (receiverReal (receiverOfPrograms adv.choose adv.receive) adv.bit k adv.initState
      (fun t st => ProbComp.eval (adv.plan t st))
      (fun t st later obs ps => ProbComp.eval (adv.finish t st later obs ps))).map
        (fun (received, observed, transcript, final, later, out) =>
          (received, observed, List.ofFn transcript, final, later, out)) := by
  have hfn : ∀ t : Fin k → Fin 4 × Bool,
      (fun i : Fin k => (List.ofFn t).getD i.val (0, false)) = t := fun t => by
    funext i; exact List.getD_ofFn t i (0, false)
  have hplan :
      (fun t st => ProbComp.eval (adv.plan (fun i => (List.ofFn t).getD i.val (0, false)) st)) =
      (fun t st => ProbComp.eval (adv.plan t st)) := by
    funext t st; rw [hfn t]
  have hfin :
      (fun t st later obs (pairs : Option (Opening k)) => ProbComp.eval
        (adv.finish (fun i => (List.ofFn t).getD i.val (0, false)) st later obs
          ((pairs.map fun o => List.ofFn fun i => (o i false, o i true)).map fun ps i c =>
            if c then (ps.getD i.val (false, false)).2
            else (ps.getD i.val (false, false)).1))) =
      (fun t st later obs pairs => ProbComp.eval (adv.finish t st later obs pairs)) := by
    funext t st later obs ps
    rw [hfn t]
    cases ps with
    | none => rfl
    | some o =>
      have ho : (fun i c =>
          if c then ((List.ofFn fun j => (o j false, o j true)).getD i.val (false, false)).2
          else ((List.ofFn fun j => (o j false, o j true)).getD i.val (false, false)).1) = o := by
        funext i c
        rw [List.getD_ofFn _ i (false, false)]
        cases c <;> rfl
      simp only [Option.map_some, ho]
  rw [eval_receiverClosedProgram_eq_real, hplan]
  exact congrArg (fun f => PMF.map _ (receiverReal _ _ _ _ _ f)) hfin

/-- **Concrete serial corrupted-receiver equivocation (`Game.IndistinguishableWithin`, `0` error)**:
under `OTCommitment.Serial.world`'s fixed honest-sender schedule, real serial receiver execution
and closed phased-world simulation (`receiverClosedProgram`) have distinguishing advantage `0`
(projecting away `Serial.receiverAdapter`'s raw wire-opening component `raw`). -/
theorem serialReceiver_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → ((n : ℕ) → SerialReceiverChallenge (k n)) → Prop) :
    Game.IndistinguishableWithin (serialReceiverRealGame k) (serialReceiverIdealGame k) Within
      (fun _ _ => 0) := by
  intro n _ adv _
  have hserial :
      ((Serial.world (k n)).eval
        (Serial.receiverAdapter (adv n).choose (adv n).receive (adv n).bit (k n)
          (adv n).initState (adv n).plan (adv n).finish)).map
        (fun (received, observed, transcript, final, later, _, out) =>
          (received, observed, List.ofFn transcript, final, later, out)) =
      (receiverReal (receiverOfPrograms (adv n).choose (adv n).receive) (adv n).bit (k n)
        (adv n).initState (fun t st => ProbComp.eval ((adv n).plan t st))
        (fun t st later obs ps => ProbComp.eval ((adv n).finish t st later obs ps))).map
          (fun (received, observed, transcript, final, later, out) =>
            (received, observed, List.ofFn transcript, final, later, out)) := by
    rw [Serial.eval_receiverAdapter]
    simp only [receiverReal, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
  dsimp only [serialReceiverRealGame, serialReceiverIdealGame]
  rw [hserial, eval_receiverClosedProgram_list (k n) (adv n), Game.advantage_self]

end Cslib.Crypto.Protocols.MPC.OTCommitment
