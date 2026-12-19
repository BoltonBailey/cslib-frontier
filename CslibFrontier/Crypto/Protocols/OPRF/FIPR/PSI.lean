/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.DDHOT
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PRF

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PRHL

/-!
# OPRF-Based Private Set Intersection (FIPR '05)

Formalizes semi-honest two-party Private Set Intersection (PSI) from a batched oblivious
pseudorandom function (OPRF) in the `Cslib.Crypto.Protocols.MPC` framework, instantiated with the
unit-exponent Naor–Reingold OPRF (`CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol`, motivated
by [FreedmanIshaiPinkasReingold2005] and [NaorReingold2004]) and plain-model Naor–Pinkas DDH-OT
([NaorPinkas2001]):

1. **Batched OPRF oracle and sequential realization** (`oprfWorld`, `batchOPRFSpec`,
   `batchOPRFAnswer`, `batchOPRFFunctionality`, `batchOPRFWorld`, `seqBatchOPRF`,
   `seqBatchOPRFSim`): realizes `t`-batched shared-key OPRF from `t` sequential single-query
   `oprfSpec` calls with exact zero-error semi-honest privacy
   (`perfectSemiHonestPrivate_seqBatchOPRF`).
2. **Ideal two-party PSI functionality and OPRF-PSI protocol** (`PSIIn`, `PSIOut`, `psiAnswer`,
   `psiFunctionality`, `oprfPSIProtocolOf`, `oprfPSIProtocol`, `rfPSIProtocol`): sender `0` holds
   `X : Finset α`, receiver `1` holds `y : Fin mY → α`, and the protocol runs one `batchOPRFSpec mY`
   call followed by a single sender-to-receiver message `(X.image (F k), X.card)`.
3. **Correctness and random-function cross-collision bounds** (`oprfPSI_subset_output`,
   `oprfPSI_output_eq_of_no_cross_collision`, `rfPSI_crossCollision_prob_le`,
   `nrUnitPSI_error_prob_le`, `nrUnitPSI_error_prob_family_le`): unconditional zero false negatives,
   exact equality outside cross-collisions, and random-function cross-collision bound
   `≤ (mY * X.card) / q`.
4. **Lazy-sampling receiver simulator and OPRF-hybrid privacy** (`psiReceiverSim`,
   `oprfPSISimOf`, `oprfPSISim`, `rfPSISim`, `oprfPSI_senderView_eq_sim`,
   `rfPSI_receiverView_eq_sim`, `semiHonestAdvantage_rfPSI_le`,
   `semiHonestAdvantage_oprfPSI_ne_receiver_le_crossCollision`,
   `semiHonestAdvantage_oprfPSI_receiver_le`): exact zero-error marginal view privacy for `{0}` and
   random-function `{1}` (duplicate-index lookup via constructive `List.find?`, zero
   `Classical.choose`; `psiReceiverSim` itself is `noncomputable` due to `ProbComp.uniform`),
   random-function full `idealJoint` privacy `≤ (mY * X.card) / q` for all four coalitions, and
   OPRF-hybrid receiver reduction over `oprfPSIReceiverJoint`.
5. **Plain-model DDH-OT composition** (`oprfPSIGroupOTProtocol`, `oprfPSIDDHOTProtocol`,
   `oprfPSIDDHOTProbProtocol`, `semiHonestAdvantage_oprfPSIGroupOT_eq`,
   `semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_crossCollision`,
   `semiHonestAdvantage_oprfPSIDDHOT_receiver_le`,
   `advantage_oprfPSIDDHOTProb_ne_receiver_le_crossCollision`,
   `advantage_oprfPSIDDHOTProb_receiver_le`): concrete fixed-group and `PrimeOrderGroupFamily`
   reduction steps reusing `composeDistinguisher`, `fixedDDHOTRoundEnvProg`, and
   `ddhOTProbRoundEnvProg`.

## Scope and modeling boundaries

* **Semi-honest two-party security.** All protocol statements live in the static semi-honest model
  of `Cslib.Crypto.Protocols.MPC` across all four coalitions `I : Finset (Fin 2)` with unrestricted
  `ProbComp` simulators (no `IsPPTOn` efficiency certificates).
* **Exact-uniform-blinding outer FIPR over fair-coin inner `ddhOTProbProtocol`.** Mirroring
  `CslibFrontier.Crypto.Protocols.OPRF.FIPR.DDHOT`, in `oprfPSIDDHOTProbProtocol` only the inner
  OT subprotocol `F.ddhOTProbProtocol` draws fair-coin bit-string randomness; the outer FIPR OPRF
  still draws exact uniform `(ZMod (F.order d))ˣ` blinding coins and exact uniform `NRUnitKey`
  keys via `ProbComp.uniform`.
* **Concrete reduction steps vs. asymptotic receiver privacy.** All receiver (`I = {1}`) plain-model
  bounds here are concrete per-instance reduction steps over arbitrary unbounded distinguishers
  (reusing the baseline-tracked `composeDistinguisher`, `fixedDDHOTRoundEnvProg`, and
  `ddhOTProbRoundEnvProg` reductions with no `IsPPTOn` certificate; tracked under #5293).
  Unconditional statistical collision bounds and full asymptotic non-receiver plain-model security
  under `F.DDH setup` follow in `CslibFrontier.Crypto.Protocols.OPRF.FIPR.NRUnitCollision`, while
  asymptotic DDH-based OPRF-hybrid receiver privacy for word-level PPT distinguishers is outside
  this module's scope.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfWorld`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFSpec`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFAnswer`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFFunctionality`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFWorld`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqOPRFSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqBatchOPRF`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqBatchOPRFSim`: batched OPRF ideal oracle and its sequential
  realization from single-query `oprfSpec`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.PSIIn`, `Cslib.Crypto.Protocols.OPRF.FIPR.PSIOut`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiAnswer`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiFunctionality`: ideal two-party PSI functionality.
* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSICoins`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSISchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIReceiverOut`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIOutputs`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIReceiverJoint`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIProtocolOf`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.rfPSIProtocol`: OPRF-hybrid and random-function PSI protocols.
* `Cslib.Crypto.Protocols.OPRF.FIPR.HasPSICrossCollision`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiCrossCollisionTest`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrFnIdealGame`: cross-collision predicate and random-function
  function-test game.
* `Cslib.Crypto.Protocols.OPRF.FIPR.psiReceiverSim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSISimOf`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSISim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.rfPSISim`: lazy-sampling receiver and all-coalition simulators.
* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIGroupOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIDDHOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIDDHOTProbProtocol`: `otSpec G`-hybrid and plain-model
  DDH-OT instantiations of FIPR OPRF-PSI.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_seqBatchOPRF`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_seqBatchOPRF`: exact execution law and
  zero-error privacy of sequential batched OPRF.
* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_oprfPSIProtocolOf`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSI_subset_output`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSI_output_eq_of_no_cross_collision`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.rfPSI_crossCollision_prob_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitPSI_error_prob_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitPSI_error_prob_family_le`: execution law, correctness,
  and birthday cross-collision bounds.
* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSI_senderView_eq_sim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.rfPSI_receiverView_eq_sim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_rfPSI_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.realJoint_oprfPSI_receiver_eq`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSI_ne_receiver_le_crossCollision`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSI_ideal_rf_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSI_receiver_le`: OPRF-hybrid privacy.
* `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSIGroupOT_eq`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_crossCollision`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSIDDHOT_receiver_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSIDDHOTProb_ne_receiver_le_crossCollision`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSIDDHOTProb_receiver_le`: group-OT and
  plain-model DDH-OT PSI bounds.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
* [M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*][NaorPinkas2001], SODA 2001,
  SIAM, 2001, pp. 448–457.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability
open scoped ENNReal NNReal

private theorem advantage_map_le_of_eq_of_not_bad {α β : Type} (p : PMF α) (f g : α → β)
    (bad : α → Bool) (D : β → ProbComp Bool) (h : ∀ a, bad a = false → f a = g a) :
    Game.advantage ((p.map f).bind fun r => ProbComp.eval (D r))
        ((p.map g).bind fun r => ProbComp.eval (D r)) ≤
      Game.succProbability (p.bind fun a => PMF.pure (bad a)) := by
  rw [PMF.bind_map, PMF.bind_map]
  rhl_prob_le
  refine Game.PRHL.approx_mono (Game.PRHL.approxCoupled_bind_up_to_bad (fun a => bad a = true)
    (Game.PRHL.rhl_rnd_eq p) fun a _ heq hnb => ?_) ?_
  · rw [← heq, Function.comp_apply, Function.comp_apply, h a (Bool.eq_false_iff.mpr hnb)]
    rhl_step
  · rw [Game.coe_succProbability_ennreal, ← PMF.bind_pure_decide_apply_true]
    simp

/-! ### Batched OPRF oracle and sequential realization -/

/-- Ideal memoryless oracle world of `oprfSpec K X Y` realizing `F`. -/
@[expose] def oprfWorld {K X Y : Type} (F : K → X → Y) : MultiOracleWorld (oprfSpec K X Y) :=
  fun _ => oprfFunctionality F

/-- Two-party ideal oracle specification for `t`-batched shared-key OPRF evaluation. -/
@[expose, reducible] def batchOPRFSpec (t : ℕ) (K X Y : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases K (fun _ => Fin t → X)
  Answer _ := Fin.cases Unit (fun _ => Fin t → Y)

/-- Deterministic outputs of the ideal `t`-batched shared-key OPRF functionality. -/
@[expose] def batchOPRFAnswer {t : ℕ} {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (batchOPRFSpec t K X Y).Query () i) :
    (i : Fin 2) → (batchOPRFSpec t K X Y).Answer () i :=
  Fin.cases (motive := fun i => (batchOPRFSpec t K X Y).Answer () i) () (fun _ j => F (x 0) (x 1 j))

/-- Ideal two-party functionality for `t`-batched shared-key OPRF evaluation. -/
@[expose] def batchOPRFFunctionality {t : ℕ} {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((batchOPRFSpec t K X Y).Query ()) ((batchOPRFSpec t K X Y).Answer ()) :=
  Functionality.ofDeterministic (batchOPRFAnswer (t := t) F)

/-- Ideal memoryless oracle world of `batchOPRFSpec t K X Y` realizing `F`. -/
@[expose] def batchOPRFWorld {t : ℕ} {K X Y : Type} (F : K → X → Y) :
    MultiOracleWorld (batchOPRFSpec t K X Y) :=
  fun _ => batchOPRFFunctionality F

/-- Schedule of `t` sequential single-query OPRF oracle calls between party `0` and party `1`. -/
abbrev seqOPRFSchedule (t : ℕ) (K X Y : Type) : Schedule 2 (oprfSpec K X Y) :=
  List.replicate t (.oracle () (Function.Embedding.refl (Fin 2)))

private theorem oracleRounds_seqOPRFSchedule (t : ℕ) (K X Y : Type) :
    (seqOPRFSchedule t K X Y).oracleRounds = t := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [seqOPRFSchedule, List.replicate_succ, Schedule.oracleRounds] using ih

/-- `t` sequential single-query OPRF steps driven by `query` and finalized by `output`. -/
private def seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type} : (t : ℕ) → {State : Fin 2 → Type} →
    (Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s) →
    ((s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s) →
    Steps State Out (seqOPRFSchedule t K X Y)
  | 0, _, _, output => .done fun s st => output s st Fin.elim0
  | t + 1, _, query, output =>
    Steps.oracle (spec := oprfSpec K X Y) (op := ()) (parties := Function.Embedding.refl (Fin 2))
      (fun s st => query 0 s st)
      (seqOPRFSteps t (fun j s st => query j.succ s st.1)
        fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))

/-- Received transcript of party `i` along `seqOPRFSchedule t K X Y`. -/
@[expose] def seqOPRFReceived {K X Y : Type} : (t : ℕ) → (i : Fin 2) →
    (Fin t → (oprfSpec K X Y).Answer () i) → (seqOPRFSchedule t K X Y).Received i
  | 0, _, _ => ()
  | t + 1, i, ans =>
    (fun s hs => (show s = i from hs) ▸ ans 0, seqOPRFReceived t i fun j => ans j.succ)

private theorem evalWith_seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type} (F : K → X → Y)
    (t : ℕ) {State : Fin 2 → Type}
    (query : Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s)
    (output : (s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s)
    (st : (i : Fin 2) → State i) :
    (seqOPRFSteps t query output).evalWith (oprfWorld F) st =
      PMF.pure fun i => seqOPRFReceived t i fun j =>
        oprfAnswer F (fun s => query j s (st s)) i := by
  induction t generalizing State with
  | zero => rfl
  | succ t ih =>
    rw [seqOPRFSteps, Steps.evalWith_oracle]
    simp only [oprfWorld, oprfFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
      PMF.pure_bind, ih, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i => Prod.ext (funext fun s => funext fun hs => ?_) rfl)
    subst hs
    rfl

private theorem outputAt_seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type}
    (t : ℕ) {State : Fin 2 → Type}
    (query : Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s)
    (output : (s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s)
    (i : Fin 2) (st : State i) (ans : Fin t → (oprfSpec K X Y).Answer () i) :
    (seqOPRFSteps t query output).outputAt i st (seqOPRFReceived t i ans) = output i st ans := by
  induction t generalizing State with
  | zero => exact congrArg (output i st) (funext fun j => j.elim0)
  | succ t ih =>
    rw [seqOPRFSteps, seqOPRFReceived, Steps.outputAt, ih]
    exact congrArg (output i st) (Fin.cons_self_tail ans)

private def oprfVecAnswerOfRounds {t : ℕ} {K X Y : Type} (s : Fin 2) :
    (Fin t → (oprfSpec K X Y).Answer () s) → (batchOPRFSpec t K X Y).Answer () s :=
  Fin.cases (motive := fun s => (Fin t → (oprfSpec K X Y).Answer () s) →
      (batchOPRFSpec t K X Y).Answer () s) (fun _ => ()) (fun _ ans => ans) s

/-- Unpack per-round `oprfSpec` answers from a `t`-vector OPRF output. -/
@[expose] def oprfVecRoundAnswers {t : ℕ} {K X Y : Type} (s : Fin 2) :
    (batchOPRFSpec t K X Y).Answer () s → Fin t → (oprfSpec K X Y).Answer () s :=
  Fin.cases (motive := fun s => (batchOPRFSpec t K X Y).Answer () s →
      Fin t → (oprfSpec K X Y).Answer () s) (fun _ _ => ()) (fun _ y => y) s

/-- Realize `t`-batched shared-key OPRF by `t` sequential calls to `oprfSpec K X Y`. -/
def seqBatchOPRF (t : ℕ) (K X Y : Type) :
    Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule t K X Y) ((batchOPRFSpec t K X Y).Query ())
      (fun _ => Unit) ((batchOPRFSpec t K X Y).Answer ()) where
  sampleCoins _ := pure ()
  steps := seqOPRFSteps t (fun j s => Fin.cases (motive := fun s =>
      (batchOPRFSpec t K X Y).Query () s × Unit → (oprfSpec K X Y).Query () s)
      (fun st => st.1) (fun _ st => st.1 j) s) (fun s _ ans => oprfVecAnswerOfRounds s ans)

/-- Exact all-coalition simulator for `seqBatchOPRF`. -/
def seqBatchOPRFSim (t : ℕ) (K X Y : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqOPRFSchedule t K X Y) ((batchOPRFSpec t K X Y).Query ())
      (fun _ => Unit) ((batchOPRFSpec t K X Y).Answer ()) I :=
  fun x y => pure fun i => ⟨x i, (), seqOPRFReceived t i.val (oprfVecRoundAnswers i.val (y i))⟩

/-- Exact execution law of `seqBatchOPRF t K X Y` in `oprfWorld F`. -/
theorem evalWith_seqBatchOPRF (t : ℕ) {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (batchOPRFSpec t K X Y).Query () i) :
    (seqBatchOPRF t K X Y).evalWith (oprfWorld F) x =
      PMF.pure (fun i => ⟨x i, (), seqOPRFReceived t i
        (oprfVecRoundAnswers i (batchOPRFAnswer (t := t) F x i))⟩,
        batchOPRFAnswer (t := t) F x) := by
  have hq : ∀ i, (fun j => oprfAnswer F (fun s =>
      Fin.cases (motive := fun s => (batchOPRFSpec t K X Y).Query () s × Unit →
        (oprfSpec K X Y).Query () s) (fun st => st.1) (fun _ st => st.1 j) s (x s, ())) i) =
      oprfVecRoundAnswers i (batchOPRFAnswer (t := t) F x i) := fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      fin_cases i
      rfl
  rw [Protocol.evalWith_eq, seqBatchOPRF, ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [evalWith_seqOPRFSteps, PMF.pure_map, hq]
  exact congrArg PMF.pure (Prod.ext rfl (funext fun i =>
    (outputAt_seqOPRFSteps t _ _ i _ _).trans (by induction i using Fin.cases <;> rfl)))

/-- Exact zero-error semi-honest privacy of `seqBatchOPRF` in `oprfWorld F` across all coalitions.
-/
theorem perfectSemiHonestPrivate_seqBatchOPRF (t : ℕ) {K X Y : Type} (F : K → X → Y) :
    PerfectSemiHonestPrivate (seqBatchOPRF t K X Y) (oprfWorld F)
      (batchOPRFFunctionality (t := t) F) (seqBatchOPRFSim t K X Y) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_seqBatchOPRF]
  simp only [batchOPRFFunctionality, Functionality.ofDeterministic, seqBatchOPRFSim,
    PMF.pure_map, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-! ### Ideal two-party PSI functionality -/

/-- Two-party PSI inputs: sender (`0`) holds `X : Finset α`, receiver (`1`) holds `Fin mY → α`. -/
@[expose, reducible] def PSIIn (α : Type) (mY : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => Finset α
  | ⟨1, _⟩ => Fin mY → α

/-- Two-party PSI outputs: sender (`0`) gets `()`, receiver (`1`) gets `(X ∩ Y, X.card)`. -/
@[expose, reducible] def PSIOut (α : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Finset α × ℕ

/-- Deterministic outputs of the ideal two-party PSI functionality. -/
@[expose] def psiAnswer {α : Type} [DecidableEq α] {mY : ℕ}
    (x : (i : Fin 2) → PSIIn α mY i) : (i : Fin 2) → PSIOut α i
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => (x 0 ∩ Finset.univ.image (x 1), (x 0).card)

/-- Ideal two-party Private Set Intersection functionality realizing `psiAnswer`. -/
@[expose] def psiFunctionality {α : Type} [DecidableEq α] {mY : ℕ} :
    Functionality 2 (PSIIn α mY) (PSIOut α) :=
  Functionality.ofDeterministic psiAnswer

/-! ### OPRF-PSI protocol in the batched-OPRF hybrid model -/

/-- Coins of OPRF-PSI: sender (`0`) samples `k : K`, receiver (`1`) is deterministic. -/
@[expose, reducible] def oprfPSICoins (K : Type) : Fin 2 → Type
  | ⟨0, _⟩ => K
  | ⟨1, _⟩ => Unit

/-- Pack a sender key `k : K` into a 2-party coin tuple `(i : Fin 2) → oprfPSICoins K i`. -/
@[expose] def oprfPSICoinsOf {K : Type} (k : K) : (i : Fin 2) → oprfPSICoins K i
  | ⟨0, _⟩ => k
  | ⟨1, _⟩ => ()

/-- Schedule of OPRF-PSI: one `mY`-batched OPRF oracle call plus one `(Finset G × ℕ)` message. -/
abbrev oprfPSISchedule (mY : ℕ) (K X G : Type) : Schedule 2 (batchOPRFSpec mY K X G) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 0 1 (Finset G × ℕ)]

private theorem allReflOracleRounds_oprfPSISchedule (mY : ℕ) (K X G : Type) :
    AllReflOracleRounds (oprfPSISchedule mY K X G) := by
  intro r hr _ _ heq _
  rcases List.mem_cons.mp hr with rfl | hr'
  · cases heq
    rfl
  · rcases List.mem_cons.mp hr' with rfl | hr''
    · cases heq
    · cases hr''

/-- Receiver's local output from OPRF evaluations `evals` and sender message `(T, mX)`. -/
@[expose] def oprfPSIReceiverOut {X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (y : Fin mY → X) (evals : Fin mY → G) (msg : Finset G × ℕ) : Finset X × ℕ :=
  ((Finset.univ.filter fun j : Fin mY => evals j ∈ msg.1).image y, msg.2)

/-- Full 2-party output tuple of OPRF-PSI when the OPRF evaluates as `f : X → G`. -/
@[expose] def oprfPSIOutputs {X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (f : X → G) (x : (i : Fin 2) → PSIIn X mY i) : (i : Fin 2) → PSIOut X i
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => oprfPSIReceiverOut (x 1) (fun j => f (x 1 j)) ((x 0).image f, (x 0).card)

/-- Received transcript of party `i` along `oprfPSISchedule mY K X G`. -/
@[expose] def oprfPSIReceived {mY : ℕ} {K X G : Type} (evals : Fin mY → G) (msg : Finset G × ℕ)
    (i : Fin 2) : (oprfPSISchedule mY K X G).Received i :=
  (Round.deliverOracle (spec := batchOPRFSpec mY K X G) (op := ()) (Function.Embedding.refl _)
      (Fin.cases (motive := (batchOPRFSpec mY K X G).Answer ()) () (fun _ => evals)) i,
    (Round.deliverMessage (spec := batchOPRFSpec mY K X G) (sender := 0) (receiver := 1) msg i, ()))

/-- Receiver coalition view-and-output pair of OPRF-PSI induced by an OPRF function `f : X → G`. -/
@[expose] def oprfPSIReceiverJoint {K X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (f : X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) i) ×
      ((i : Fin 2) → PSIOut X i) :=
  (singletonView ⟨x 1, (),
      oprfPSIReceived (K := K) (fun j => f (x 1 j)) ((x 0).image f, (x 0).card) 1⟩,
    oprfPSIOutputs f x)

private theorem oprfPSIReceived_zero_eq {mY : ℕ} {K X G : Type}
    (evals₁ evals₂ : Fin mY → G) (msg₁ msg₂ : Finset G × ℕ) :
    oprfPSIReceived (K := K) (X := X) evals₁ msg₁ 0 =
      oprfPSIReceived (K := K) (X := X) evals₂ msg₂ 0 :=
  Prod.ext (Round.received_oracle_ext fun s hs => by fin_cases s <;> first | rfl | simp at hs)
    (Prod.ext (Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _) rfl)

/-- Generic OPRF-PSI protocol in `batchOPRFSpec mY K X G` for `sampleKey` and `F : K → X → G`. -/
def oprfPSIProtocolOf {K X G : Type} [DecidableEq X] [DecidableEq G]
    (mY : ℕ) (sampleKey : ProbComp K) (F : K → X → G) :
    Protocol 2 (batchOPRFSpec mY K X G) (oprfPSISchedule mY K X G)
      (PSIIn X mY) (oprfPSICoins K) (PSIOut X) where
  sampleCoins := fun i => match i with
    | ⟨0, _⟩ => sampleKey
    | ⟨1, _⟩ => pure ()
  steps :=
    Steps.oracle (spec := batchOPRFSpec mY K X G) (op := ())
      (parties := Function.Embedding.refl (Fin 2))
      (fun s => match s with
        | ⟨0, _⟩ => fun st => st.2
        | ⟨1, _⟩ => fun st => st.1)
      (Steps.message (sender := (0 : Fin 2)) (receiver := (1 : Fin 2)) (Msg := Finset G × ℕ)
        (fun ⟨⟨x0, k⟩, _⟩ => (x0.image (F k), x0.card))
        (Steps.done fun i => match i with
          | ⟨0, _⟩ => fun _ => ()
          | ⟨1, _⟩ => fun ⟨⟨⟨y, _⟩, evals⟩, msg⟩ =>
              oprfPSIReceiverOut y (evals 1 rfl) (msg rfl)))

/-- Exact execution law of `oprfPSIProtocolOf` in `batchOPRFWorld F`. -/
theorem evalWith_oprfPSIProtocolOf {K X G : Type} [DecidableEq X] [DecidableEq G]
    (mY : ℕ) (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    (oprfPSIProtocolOf mY sampleKey F).evalWith (batchOPRFWorld F) x =
      (ProbComp.eval sampleKey).map fun k =>
        (fun i => ⟨x i, oprfPSICoinsOf k i,
            oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card) i⟩,
          oprfPSIOutputs (F k) x) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (oprfPSIProtocolOf mY sampleKey F).sampleCoins) =
      (ProbComp.eval sampleKey).map oprfPSICoinsOf := by
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, PMF.map]
    refine congrArg (ProbComp.eval sampleKey).bind (funext fun k => ?_)
    have h1 : (oprfPSIProtocolOf mY sampleKey F).sampleCoins (Fin.succ 0) = pure () := rfl
    simp only [h1, ProbComp.eval_pure, PMF.pure_bind, Function.comp_def]
    exact congrArg PMF.pure (funext fun i => by fin_cases i <;> rfl)
  rw [hpi, PMF.bind_map, PMF.map]
  congr 1
  funext k
  have hsteps : (oprfPSIProtocolOf mY sampleKey F).steps.evalWith (batchOPRFWorld F)
        (fun i => (x i, oprfPSICoinsOf k i)) =
      PMF.pure (oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card)) := by
    dsimp only [oprfPSIProtocolOf]
    rw [Steps.evalWith_oracle]
    simp only [batchOPRFWorld, batchOPRFFunctionality, Functionality.ofDeterministic,
      ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i =>
      Prod.ext (Round.received_oracle_ext fun s _ => by fin_cases s <;> rfl) rfl)
  dsimp only [Function.comp_def]
  rw [hsteps, PMF.pure_map]
  exact congrArg PMF.pure (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))

/-- OPRF-PSI protocol instantiated with the unit-exponent Naor–Reingold PRF `nrUnitEval g`. -/
noncomputable def oprfPSIProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L mY : ℕ) [NeZero q] [Module (ZMod q) G] :=
  oprfPSIProtocolOf mY (ProbComp.uniform (NRUnitKey q L)) (nrUnitEval g)

/-- Random-function (RF) ideal-OPRF version of OPRF-PSI with uniform `R : BitString L → ZMod q`. -/
noncomputable def rfPSIProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L mY : ℕ) [NeZero q] [Module (ZMod q) G] :=
  oprfPSIProtocolOf mY (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g)

/-! ### Exact correctness and birthday cross-collision bounds -/

/-- Cross-collision event: some `y j ∉ Xset` collides under `f` with some `x ∈ Xset`. -/
@[expose] def HasPSICrossCollision {X G : Type} {mY : ℕ}
    (f : X → G) (Xset : Finset X) (y : Fin mY → X) : Prop :=
  ∃ j : Fin mY, y j ∉ Xset ∧ ∃ x ∈ Xset, f (y j) = f x

/-- Decidability of `HasPSICrossCollision`. -/
instance instDecidableHasPSICrossCollision {X G : Type} [DecidableEq X] [DecidableEq G]
    {mY : ℕ} (f : X → G) (Xset : Finset X) (y : Fin mY → X) :
    Decidable (HasPSICrossCollision f Xset y) :=
  inferInstanceAs (Decidable (∃ j : Fin mY, y j ∉ Xset ∧ ∃ x ∈ Xset, f (y j) = f x))

/-- Randomized-test wrapper returning `decide (HasPSICrossCollision f Xset y)` as a `PMF Bool`. -/
@[expose] noncomputable def psiCrossCollisionTest {X G : Type} [DecidableEq X] [DecidableEq G]
    {mY : ℕ} (Xset : Finset X) (y : Fin mY → X) (f : X → G) : PMF Bool :=
  PMF.pure (decide (HasPSICrossCollision f Xset y))

/-- Unconditional zero false negatives: `Xset ∩ Finset.univ.image y` is always a subset of the
OPRF-PSI receiver's computed set. -/
theorem oprfPSI_subset_output {X G : Type} [DecidableEq X] [DecidableEq G] {mY : ℕ}
    (f : X → G) (Xset : Finset X) (y : Fin mY → X) :
    Xset ∩ Finset.univ.image y ⊆
      (oprfPSIReceiverOut y (fun j => f (y j)) (Xset.image f, Xset.card)).1 := by
  intro a ha
  rcases Finset.mem_inter.mp ha with ⟨haX, haY⟩
  rcases Finset.mem_image.mp haY with ⟨j, _, rfl⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, Finset.mem_image_of_mem f haX⟩, rfl⟩

/-- Exact correctness outside cross-collisions: if `¬ HasPSICrossCollision f Xset y`, then the
receiver's computed output equals `(Xset ∩ Finset.univ.image y, Xset.card)` identically. -/
theorem oprfPSI_output_eq_of_no_cross_collision {X G : Type} [DecidableEq X] [DecidableEq G]
    {mY : ℕ} (f : X → G) (Xset : Finset X) (y : Fin mY → X)
    (hnc : ¬ HasPSICrossCollision f Xset y) :
    oprfPSIReceiverOut y (fun j => f (y j)) (Xset.image f, Xset.card) =
      (Xset ∩ Finset.univ.image y, Xset.card) := by
  refine Prod.ext (Finset.Subset.antisymm ?_ (oprfPSI_subset_output f Xset y)) rfl
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨_, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨x, hxX, hfx⟩
  refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩
  by_contra hnot
  exact hnc ⟨j, hnot, x, hxX, hfx.symm⟩

/-- Full 2-party output equality outside cross-collisions. -/
theorem oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision {X G : Type} [DecidableEq X]
    [DecidableEq G] {mY : ℕ} (f : X → G) (x : (i : Fin 2) → PSIIn X mY i)
    (hnc : ¬ HasPSICrossCollision f (x 0) (x 1)) : oprfPSIOutputs f x = psiAnswer x := by
  funext i
  fin_cases i
  · rfl
  · exact oprfPSI_output_eq_of_no_cross_collision f (x 0) (x 1) hnc

/-- Random-function birthday cross-collision bound: under a uniform random function
`R : X → ZMod q` composed with an injective scalar map `c ↦ c • g`, the cross-collision
probability is at most `(mY * Xset.card) / q`. -/
theorem rfPSI_crossCollision_prob_le {X G : Type} [Fintype X] [DecidableEq X] [DecidableEq G]
    {q mY : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G] {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (Xset : Finset X) (y : Fin mY → X) :
    Game.succProbability ((PMF.uniformOfFintype (X → ZMod q)).bind fun R =>
        psiCrossCollisionTest Xset y (fun a => R a • g)) ≤
      ((mY * Xset.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_div hq0, div_eq_mul_inv,
    ENNReal.coe_natCast, ENNReal.coe_natCast]
  change ((PMF.uniformOfFintype (X → ZMod q)).map fun R =>
      decide (HasPSICrossCollision (fun a => R a • g) Xset y)) true ≤ _
  refine (PMF.map_true_le_sum (PMF.uniformOfFintype (X → ZMod q))
      ((Finset.univ : Finset (Fin mY)) ×ˢ Xset)
      (F := fun p R => decide (y p.1 ∉ Xset ∧ R (y p.1) = R p.2)) fun R _ hcc => ?_).trans ?_
  · rcases of_decide_eq_true hcc with ⟨j, hj, x, hx, heq⟩
    exact ⟨(j, x), Finset.mem_product.mpr ⟨Finset.mem_univ j, hx⟩, decide_eq_true ⟨hj, hinj heq⟩⟩
  · refine (Finset.sum_le_sum (g := fun _ => (q : ℝ≥0∞)⁻¹) fun p hp => ?_).trans_eq ?_
    · by_cases hj : y p.1 ∉ Xset
      · have hne : y p.1 ≠ p.2 := fun h => hj (h ▸ (Finset.mem_product.mp hp).2)
        simpa only [hj, not_false_eq_true, true_and, ZMod.card, PMF.map, Function.comp_def] using
          (PMF.eval_uniformOfFintype_pi_eq_pair (α := ZMod q) hne).le
      · simp [hj, PMF.map_apply]
    · simp [Finset.card_product]

/-- Receiver output error probability of `oprfPSIProtocol` is bounded unconditionally by the
`NRUnitKey` cross-collision probability. -/
theorem nrUnitPSI_error_prob_le_crossCollision {G : Type} [AddCommGroup G] [DecidableEq G]
    {q L mY : ℕ} [NeZero q] [Module (ZMod q) G] (g : G)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol g q L mY).evalWith
          (batchOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.succProbability ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k)) := by
  refine Game.succProbability_mono ?_
  unfold oprfPSIProtocol
  rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp]
  exact PMF.map_true_mono _ fun k _ hk => by
    have hne : oprfPSIOutputs (nrUnitEval g k) x 1 ≠ psiAnswer x 1 := of_decide_eq_true hk
    exact decide_eq_true <| by
      by_contra hnc
      exact hne (congrFun (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x hnc) 1)

/-- OPRF-PSI correctness error bound under `NRUnitKey`: receiver output error probability is at
most the `NRUnitKey`-vs-RF advantage on `psiCrossCollisionTest` plus `(mY * (x 0).card) / q`. -/
theorem nrUnitPSI_error_prob_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {q L mY : ℕ} [NeZero q] [Module (ZMod q) G] {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol g q L mY).evalWith
          (batchOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
          psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k))
        ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          psiCrossCollisionTest (x 0) (x 1) (fun a => R a • g)) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  refine (nrUnitPSI_error_prob_le_crossCollision g x).trans ?_
  have htri := Game.succProbability_le_add_of_advantage_le (le_refl (Game.advantage
    ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
      psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k))
    ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
      psiCrossCollisionTest (x 0) (x 1) (fun a => R a • g))))
  rw [add_comm] at htri
  exact htri.trans (add_le_add le_rfl (rfPSI_crossCollision_prob_le hinj (x 0) (x 1)))

/-- Random-function function-test game over `F.Carrier d` for an arbitrary randomized test `test`.
-/
@[expose] noncomputable def nrFnIdealGame (F : PrimeOrderGroupFamily) (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (BitString L → ZMod (F.order d))).bind fun R =>
    test (fun a => R a • F.generator d)

/-- `PrimeOrderGroupFamily` specialization of `nrUnitPSI_error_prob_le`. -/
theorem nrUnitPSI_error_prob_family_le (F : PrimeOrderGroupFamily) (d : F.Desc) (L mY : ℕ)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol (F.generator d) (F.order d) L mY).evalWith
          (batchOPRFWorld (nrUnitEval (F.generator d))) x).map fun r =>
          decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.advantage (nrUnitFnRealGame F d L (psiCrossCollisionTest (x 0) (x 1)))
        (nrFnIdealGame F d L (psiCrossCollisionTest (x 0) (x 1))) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  exact nrUnitPSI_error_prob_le (smul_left_injective (ZMod (F.order d)) (F.generator_ne_zero d)) x

/-! ### Lazy-sampling receiver simulator and OPRF-hybrid privacy -/

private def psiFirstIdx {α : Type} [DecidableEq α] {mY : ℕ} (y : Fin mY → α) (a : α) :
    Option (Fin mY) :=
  (List.finRange mY).find? fun j => decide (y j = a)

private def psiCanonIdx {α : Type} [DecidableEq α] {mY : ℕ} (y : Fin mY → α) (j : Fin mY) :
    Fin mY :=
  (psiFirstIdx y (y j)).getD j

private def psiReceiverTag {α G : Type} [DecidableEq α] [Zero G] {mY : ℕ}
    (y : Fin mY → α) (evals : Fin mY → G) (z : α) : G :=
  match psiFirstIdx y z with
  | some j => evals j
  | none => 0

private theorem psiFirstIdx_isSome_of_mem_image {α : Type} [DecidableEq α] {mY : ℕ}
    (y : Fin mY → α) {a : α} (ha : a ∈ Finset.univ.image y) : (psiFirstIdx y a).isSome := by
  rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have h := (List.find?_eq_none.mp hnone) j (List.mem_finRange j)
  simp at h

private theorem apply_of_psiFirstIdx_eq_some {α : Type} [DecidableEq α] {mY : ℕ}
    (y : Fin mY → α) {a : α} {j : Fin mY} (h : psiFirstIdx y a = some j) : y j = a :=
  of_decide_eq_true (List.find?_some (p := fun k : Fin mY => decide (y k = a)) h)

private theorem psiReceiverTag_of_fun {α G : Type} [DecidableEq α] [Zero G] {mY : ℕ}
    (y : Fin mY → α) (f : α → G) {z : α} (hz : z ∈ Finset.univ.image y) :
    psiReceiverTag y (fun j => f (y j)) z = f z := by
  have hsome := psiFirstIdx_isSome_of_mem_image y hz
  unfold psiReceiverTag
  cases h : psiFirstIdx y z with
  | none => simp [h] at hsome
  | some j => simp [apply_of_psiFirstIdx_eq_some y h]

section HybridPrivacy

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- Lazy-sampling receiver simulator for OPRF-PSI: uses constructive `List.find?` lookup
(`psiFirstIdx`/`psiCanonIdx`/`psiReceiverTag`, zero `Classical.choose`) to reuse the first query
index for duplicate receiver items, and draws `mY` plus `out.2 - out.1.card` uniform scalars via
`ProbComp.uniform` (hence `noncomputable`). -/
noncomputable def psiReceiverSim {X : Type} [DecidableEq X] (mY : ℕ) (K : Type)
    (y : Fin mY → X) (out : Finset X × ℕ) :
    ProbComp (PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) := do
  let v ← ProbComp.uniform (Fin mY → ZMod q)
  let u ← ProbComp.uniform (Fin (out.2 - out.1.card) → ZMod q)
  let evals : Fin mY → G := fun j => v (psiCanonIdx y j) • g
  let T : Finset G :=
    out.1.image (psiReceiverTag y evals) ∪ Finset.univ.image (fun i => u i • g)
  return ⟨y, (), oprfPSIReceived evals (T, out.2) 1⟩

/-- All-coalition simulator for `oprfPSIProtocolOf` covering `∅`, `{0}`, `{1}`, and `Finset.univ`.
-/
noncomputable def oprfPSISimOf {K X : Type} [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) (I : Finset (Fin 2)) :
    CoalitionSimulator (oprfPSISchedule mY K X G) (PSIIn X mY) (oprfPSICoins K) (PSIOut X) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => do
      let v ← psiReceiverSim g q mY K (xI ⟨1, by simp⟩) (yI ⟨1, by simp⟩)
      return singletonView v
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => do
      let k ← sampleKey
      return singletonView ⟨xI ⟨0, by simp⟩, k, oprfPSIReceived (fun _ => 0) (∅, 0) 0⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => do
      let k ← sampleKey
      let Xset := xI ⟨0, Finset.mem_univ _⟩
      let y := xI ⟨1, Finset.mem_univ _⟩
      return fun i => ⟨xI i, oprfPSICoinsOf k i.val,
        oprfPSIReceived (fun j => F k (y j)) (Xset.image (F k), Xset.card) i.val⟩
  else
    (show I = ∅ by revert I h1 h0 hu; decide) ▸ fun _ _ => pure fun i => nomatch i.property

/-- All-coalition simulator for `oprfPSIProtocol g q L mY`. -/
noncomputable def oprfPSISim (L mY : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G)
      (PSIIn (BitString L) mY) (oprfPSICoins (NRUnitKey q L)) (PSIOut (BitString L)) I :=
  oprfPSISimOf g q mY (ProbComp.uniform (NRUnitKey q L)) (nrUnitEval g) I

/-- All-coalition simulator for `rfPSIProtocol g q L mY`. -/
noncomputable def rfPSISim (L mY : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (oprfPSISchedule mY (BitString L → ZMod q) (BitString L) G)
      (PSIIn (BitString L) mY) (oprfPSICoins (BitString L → ZMod q)) (PSIOut (BitString L)) I :=
  oprfPSISimOf g q mY (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g) I

/-- Exact zero-error marginal sender view privacy for any `oprfPSIProtocolOf`. -/
theorem oprfPSI_senderView_eq_sim {K X : Type} [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    ((oprfPSIProtocolOf mY sampleKey F).evalWith (batchOPRFWorld F) x).map
        (fun r => ({0} : Finset (Fin 2)).restrict r.1) =
      ProbComp.eval (oprfPSISimOf g q mY sampleKey F {0}
        (({0} : Finset (Fin 2)).restrict x) (({0} : Finset (Fin 2)).restrict (psiAnswer x))) := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [evalWith_oprfPSIProtocolOf, PMF.map_comp]
  simp only [oprfPSISimOf, h01, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map]
  congr 1
  funext k
  dsimp only [Function.comp_def]
  rw [restrict_singleton]
  exact congrArg PMF.pure (congrArg singletonView
    (PartyView.ext rfl rfl (oprfPSIReceived_zero_eq _ _ _ _)))

private def psiImageEmb {α : Type} [DecidableEq α] {mY : ℕ} (y : Fin mY → α) :
    (Finset.univ.image y) ↪ Fin mY :=
  ⟨fun a => (psiFirstIdx y a.val).get (psiFirstIdx_isSome_of_mem_image y a.property),
    fun a b hab => Subtype.ext <| by
      have ha := apply_of_psiFirstIdx_eq_some y
        (Option.some_get (psiFirstIdx_isSome_of_mem_image y a.property)).symm
      have hb := apply_of_psiFirstIdx_eq_some y
        (Option.some_get (psiFirstIdx_isSome_of_mem_image y b.property)).symm
      exact ha.symm.trans ((congrArg y hab).trans hb)⟩

private lemma psiCanonIdx_eq_psiImageEmb {α : Type} [DecidableEq α] {mY : ℕ}
    (y : Fin mY → α) (j : Fin mY) :
    psiCanonIdx y j = psiImageEmb y ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩ := by
  have hsome := psiFirstIdx_isSome_of_mem_image y (Finset.mem_image_of_mem y (Finset.mem_univ j))
  dsimp only [psiCanonIdx, psiImageEmb, Function.Embedding.coeFn_mk]
  cases h : psiFirstIdx y (y j) with
  | none => simp [h] at hsome
  | some j₀ => exact Option.some.inj ((Option.some_get hsome).trans h).symm

private def psiDomainSplitEmb {α : Type} [DecidableEq α] (Xset Y : Finset α) :
    Y ⊕ (Xset \ Y : Finset α) ↪ α :=
  ⟨Sum.elim Subtype.val Subtype.val, fun p₁ p₂ h => by
    rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (h ▸ a₁.property) (Finset.mem_sdiff.mp b₂.property).2
    · exact absurd (h.symm ▸ a₂.property) (Finset.mem_sdiff.mp b₁.property).2
    · exact congrArg Sum.inr (Subtype.ext h)⟩

/-- Exact zero-error RF-world marginal receiver view privacy: under a uniform random function
`R : X → ZMod q`, the receiver's view in OPRF-PSI has the exact same `PMF` as `psiReceiverSim`. -/
theorem rfPSI_receiverView_eq_sim {X : Type} [Fintype X] [DecidableEq X] (mY : ℕ) (K : Type)
    (x : (i : Fin 2) → PSIIn X mY i) :
    (PMF.uniformOfFintype (X → ZMod q)).map (fun R =>
        (⟨x 1, (), oprfPSIReceived (K := K) (fun j => R (x 1 j) • g)
          ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1)) =
      ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1)) := by
  let Xset := x 0
  let y := x 1
  let Y := Finset.univ.image y
  let Z := Xset ∩ Y
  let D := Xset \ Y
  have hcardD : Fintype.card D = Xset.card - Z.card :=
    (Fintype.card_coe D).trans (Nat.eq_sub_of_add_eq (Finset.card_sdiff_add_card_inter Xset Y))
  let eD : Fin (Xset.card - Z.card) ≃ D := (Fintype.equivFinOfCardEq hcardD).symm
  let build (rY : Y → ZMod q) (rD : D → ZMod q) :
      PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1 :=
    let evals : Fin mY → G := fun j => rY ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩ • g
    ⟨y, (), oprfPSIReceived evals
      (Z.image (psiReceiverTag y evals) ∪ Finset.univ.image (fun b : D => rD b • g), Xset.card) 1⟩
  have hLHS : (PMF.uniformOfFintype (X → ZMod q)).map (fun R =>
        (⟨y, (), oprfPSIReceived (K := K) (fun j => R (y j) • g)
          (Xset.image (fun a => R a • g), Xset.card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1)) =
      (PMF.uniformOfFintype (Y → ZMod q)).bind fun rY =>
        (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build rY rD := by
    rw [show (fun R : X → ZMod q => (⟨y, (), oprfPSIReceived (K := K) (fun j => R (y j) • g)
          (Xset.image (fun a => R a • g), Xset.card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1)) =
        (fun f : Y ⊕ D → ZMod q => build (fun a => f (.inl a)) (fun b => f (.inr b))) ∘
          (fun R s => R (psiDomainSplitEmb Xset Y s)) from funext fun R => PartyView.ext rfl rfl
      (congrArg (fun T => oprfPSIReceived _ (T, Xset.card) 1) <| by
        conv_lhs => rw [(Finset.sdiff_union_inter Xset Y).symm.trans (Finset.union_comm _ _)]
        rw [Finset.image_union]
        refine congrArg₂ (· ∪ ·) (Finset.image_congr fun z hz =>
            (psiReceiverTag_of_fun y (fun a => R a • g) (Finset.mem_inter.mp hz).2).symm) ?_
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩)]
    rw [← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding (psiDomainSplitEmb Xset Y),
      PMF.map, ← PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.sumArrowEquivProdArrow Y D (ZMod q)).symm]
    rfl
  refine hLHS.trans (Eq.symm ?_)
  change ProbComp.eval (psiReceiverSim g q mY K y (Z, Xset.card)) = _
  simp only [psiReceiverSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have hsim (v : Fin mY → ZMod q) (u : Fin (Xset.card - Z.card) → ZMod q) :
      (⟨y, (), oprfPSIReceived (K := K) (fun j => v (psiCanonIdx y j) • g)
        (Z.image (psiReceiverTag y fun j => v (psiCanonIdx y j) • g) ∪
          Finset.univ.image (fun i => u i • g), Xset.card) 1⟩ :
        PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) =
      build (fun a => v (psiImageEmb y a)) (fun b => u (eD.symm b)) := by
    simp only [build, psiCanonIdx_eq_psiImageEmb]
    refine PartyView.ext rfl rfl (congrArg (fun s => oprfPSIReceived _ (_ ∪ s, Xset.card) 1) ?_)
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨eD i, by simpa using hi⟩, fun ⟨b, hb⟩ => ⟨eD.symm b, hb⟩⟩
  have hu_eq (rY : Y → ZMod q) :
      ((PMF.uniformOfFintype (Fin (Xset.card - Z.card) → ZMod q)).bind fun u =>
          PMF.pure (build rY (fun b => u (eD.symm b)))) =
        (PMF.uniformOfFintype (D → ZMod q)).map (build rY) := by
    rw [← PMF.uniformOfFintype_pi_map_comp_embedding eD.symm.toEmbedding, PMF.map_comp, PMF.map]
    rfl
  simp_rw [hsim, hu_eq]
  rw [← PMF.uniformOfFintype_pi_map_comp_embedding (psiImageEmb y), PMF.bind_map]
  rfl

private theorem idealJoint_oprfPSISimOf_ne_receiver {K X : Type} [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (i : Fin 2) → PSIIn X mY i) :
    ProbComp.eval (idealJoint psiFunctionality I (oprfPSISimOf g q mY sampleKey F I) x) =
      (ProbComp.eval sampleKey).map fun k =>
        (I.restrict fun i => ⟨x i, oprfPSICoinsOf k i,
          oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card) i⟩,
         psiAnswer x) := by
  rw [eval_idealJoint]
  simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind]
  by_cases h0 : I = {0}
  · subst h0
    simp only [oprfPSISimOf, h1, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    congr 1
    funext k
    refine congrArg PMF.pure (Prod.ext ?_ rfl)
    rw [restrict_singleton]
    exact congrArg singletonView (PartyView.ext rfl rfl (oprfPSIReceived_zero_eq _ _ _ _).symm)
  · by_cases hu : I = Finset.univ
    · subst hu
      simp only [oprfPSISimOf, h1, h0, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rfl
    · have hemp : I = ∅ := by revert I h1 h0 hu; decide
      subst hemp
      simp only [oprfPSISimOf, h1, h0, hu, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map]
      symm
      rw [PMF.map]
      refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval sampleKey) _)
      congr 1
      funext k
      exact congrArg PMF.pure (Prod.ext (funext fun i => nomatch i.property) rfl)

private theorem idealJoint_oprfPSISimOf_receiver {K X : Type} [Fintype X] [DecidableEq X] (mY : ℕ)
    (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i) :
    ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISimOf g q mY sampleKey F {1}) x) =
      (PMF.uniformOfFintype (X → ZMod q)).map fun R =>
        (singletonView (⟨x 1, (), oprfPSIReceived (K := K) (fun j => R (x 1 j) • g)
          ((x 0).image (fun a => R a • g), (x 0).card) 1⟩ :
          PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1),
         psiAnswer x) := by
  rw [eval_idealJoint]
  simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind,
    oprfPSISimOf, ↓reduceDIte, ProbComp.eval_bind]
  have h1 : (({1} : Finset (Fin 2)).restrict x ⟨1, by simp⟩) = x 1 := rfl
  have h2 : (({1} : Finset (Fin 2)).restrict (psiAnswer x) ⟨1, by simp⟩) = psiAnswer x 1 := rfl
  have hbind : (ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1))).bind
        (fun a => PMF.pure (singletonView a)) =
      (ProbComp.eval (psiReceiverSim g q mY K (x 1) (psiAnswer x 1))).map singletonView := rfl
  rw [h1, h2, hbind, ← rfPSI_receiverView_eq_sim g q mY K x, PMF.map_comp, PMF.map_comp]
  rfl

private theorem advantage_oprfPSIProtocolOf_ne_receiver_le {K X : Type} [DecidableEq X]
    (mY : ℕ) (sampleKey : ProbComp K) (F : K → X → G) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (i : Fin 2) → PSIIn X mY i)
    (D : ((i : I) → PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) i) ×
      ((i : Fin 2) → PSIOut X i) → ProbComp Bool) :
    semiHonestAdvantage (oprfPSIProtocolOf mY sampleKey F) (batchOPRFWorld F) psiFunctionality I
        (oprfPSISimOf g q mY sampleKey F I) x D ≤
      Game.succProbability ((ProbComp.eval sampleKey).bind fun k =>
        psiCrossCollisionTest (x 0) (x 1) (F k)) := by
  have hreal : (oprfPSIProtocolOf mY sampleKey F).realJoint (batchOPRFWorld F) I x =
      (ProbComp.eval sampleKey).map fun k =>
        (I.restrict fun i => ⟨x i, oprfPSICoinsOf k i,
          oprfPSIReceived (fun j => F k (x 1 j)) ((x 0).image (F k), (x 0).card) i⟩,
         oprfPSIOutputs (F k) x) := by
    unfold Protocol.realJoint
    rw [evalWith_oprfPSIProtocolOf, PMF.map_comp]
    rfl
  unfold semiHonestAdvantage
  rw [ProbComp.eval_bind, idealJoint_oprfPSISimOf_ne_receiver g q mY sampleKey F h1 x, hreal]
  exact advantage_map_le_of_eq_of_not_bad (ProbComp.eval sampleKey) _ _
    (fun k => decide (HasPSICrossCollision (F k) (x 0) (x 1))) D
    (fun k hk => Prod.ext rfl
      (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x (by simpa using hk)).symm)

private theorem advantage_oprfPSISimOf_receiver_rf_le {K X : Type} [Fintype X] [DecidableEq X]
    (mY : ℕ) (hinj : Function.Injective fun c : ZMod q => c • g)
    (sampleKey : ProbComp K) (F : K → X → G) (x : (i : Fin 2) → PSIIn X mY i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) i) ×
      ((i : Fin 2) → PSIOut X i) → ProbComp Bool) :
    Game.advantage
      ((ProbComp.eval (idealJoint psiFunctionality {1}
        (oprfPSISimOf g q mY sampleKey F {1}) x)).bind fun r => ProbComp.eval (D r))
      ((PMF.uniformOfFintype (X → ZMod q)).bind fun R =>
        ProbComp.eval (D (oprfPSIReceiverJoint (K := K) (fun a => R a • g) x))) ≤
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  let Rlaw := PMF.uniformOfFintype (X → ZMod q)
  have hrf : (Rlaw.bind fun R =>
        ProbComp.eval (D (oprfPSIReceiverJoint (K := K) (fun a => R a • g) x))) =
      (Rlaw.map fun R => oprfPSIReceiverJoint (K := K) (fun a => R a • g) x).bind
        fun r => ProbComp.eval (D r) := by
    rw [PMF.bind_map]
    rfl
  rw [idealJoint_oprfPSISimOf_receiver g q mY sampleKey F x, hrf]
  refine le_trans ?_ (rfPSI_crossCollision_prob_le hinj (x 0) (x 1))
  exact advantage_map_le_of_eq_of_not_bad Rlaw _ _
    (fun R => decide (HasPSICrossCollision (fun a => R a • g) (x 0) (x 1))) D
    (fun R hR => Prod.ext rfl
      (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x (by simpa using hR)).symm)

/-- RF-world full `idealJoint` semi-honest privacy across all four coalitions: advantage is at most
`(mY * (x 0).card) / q` for every `I : Finset (Fin 2)`. -/
theorem semiHonestAdvantage_rfPSI_le {L mY : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (rfPSIProtocol g q L mY) (batchOPRFWorld (fun R a => R a • g))
        psiFunctionality I (rfPSISim g q L mY I) x D ≤
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  intro D
  by_cases h1 : I = {1}
  · subst h1
    have hreal : ((rfPSIProtocol g q L mY).realJoint (batchOPRFWorld (fun R a => R a • g)) {1}
        x).bind (fun r => ProbComp.eval (D r)) =
        (PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          ProbComp.eval
            (D (oprfPSIReceiverJoint (K := BitString L → ZMod q) (fun a => R a • g) x)) := by
      unfold Protocol.realJoint rfPSIProtocol
      rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map]
      congr 1
      funext R
      simp only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton, oprfPSIReceiverJoint]
    unfold semiHonestAdvantage
    rw [ProbComp.eval_bind, hreal]
    exact advantage_oprfPSISimOf_receiver_rf_le g q mY hinj
      (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g) x D
  · exact (advantage_oprfPSIProtocolOf_ne_receiver_le g q mY
      (ProbComp.uniform (BitString L → ZMod q)) (fun R a => R a • g) h1 x D).trans (by
      rw [ProbComp.eval_uniform]
      exact rfPSI_crossCollision_prob_le hinj (x 0) (x 1))

/-- Exact distributional law of the real corrupted-receiver joint view of `oprfPSIProtocol`. -/
theorem realJoint_oprfPSI_receiver_eq {L mY : ℕ} (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    (oprfPSIProtocol g q L mY).realJoint (batchOPRFWorld (nrUnitEval g)) {1} x =
      (PMF.uniformOfFintype (NRUnitKey q L)).map fun k =>
        oprfPSIReceiverJoint (K := NRUnitKey q L) (nrUnitEval g k) x := by
  unfold Protocol.realJoint oprfPSIProtocol
  rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp]
  congr 1
  funext k
  simp only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton, oprfPSIReceiverJoint]

/-- OPRF-hybrid semi-honest privacy of `oprfPSIProtocol` for every non-receiver coalition
`I ≠ {1}`: bounded unconditionally by the `NRUnitKey` cross-collision probability. -/
theorem semiHonestAdvantage_oprfPSI_ne_receiver_le_crossCollision {L mY : ℕ}
    {I : Finset (Fin 2)} (h1 : I ≠ {1}) (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x D ≤
      Game.succProbability ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k)) := by
  intro D
  unfold oprfPSIProtocol oprfPSISim
  simpa only [ProbComp.eval_uniform] using
    advantage_oprfPSIProtocolOf_ne_receiver_le g q mY (ProbComp.uniform (NRUnitKey q L))
      (nrUnitEval g) h1 x D

/-- The ideal corrupted-receiver joint distribution of `oprfPSIProtocol` with `oprfPSISim` is
within `mY * (x 0).card / q` of the random-function receiver joint distribution. -/
theorem advantage_oprfPSI_ideal_rf_le {L mY : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (PSIIn (BitString L) mY) (oprfPSICoins (NRUnitKey q L))
          (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G) i) ×
      ((i : Fin 2) → PSIOut (BitString L) i) → ProbComp Bool) :
    Game.advantage
      ((ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISim g q L mY {1}) x)).bind
        fun r => ProbComp.eval (D r))
      ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
        ProbComp.eval (D (oprfPSIReceiverJoint (K := NRUnitKey q L) (fun a => R a • g) x))) ≤
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  unfold oprfPSISim
  exact advantage_oprfPSISimOf_receiver_rf_le g q mY hinj
    (ProbComp.uniform (NRUnitKey q L)) (nrUnitEval g) x D

/-- OPRF-hybrid semi-honest receiver (`I = {1}`) privacy of `oprfPSIProtocol`: bounded by the
`NRUnitKey`-vs-RF advantage of `D` evaluated on `oprfPSIReceiverJoint`, plus
`(mY * (x 0).card) / q`. -/
theorem semiHonestAdvantage_oprfPSI_receiver_le {L mY : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (PSIIn (BitString L) mY) (oprfPSICoins (NRUnitKey q L))
          (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G) i) ×
      ((i : Fin 2) → PSIOut (BitString L) i) → ProbComp Bool) :
    semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality {1} (oprfPSISim g q L mY {1}) x D ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
          ProbComp.eval (D (oprfPSIReceiverJoint (K := NRUnitKey q L) (nrUnitEval g k) x)))
        ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
          ProbComp.eval (D (oprfPSIReceiverJoint (K := NRUnitKey q L) (fun a => R a • g) x))) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  let gRF : Game := (PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R =>
    ProbComp.eval (D (oprfPSIReceiverJoint (K := NRUnitKey q L) (fun a => R a • g) x))
  have hmid : Game.advantage
      ((ProbComp.eval (idealJoint psiFunctionality {1} (oprfPSISim g q L mY {1}) x)).bind
        fun r => ProbComp.eval (D r)) gRF ≤ ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) :=
    advantage_oprfPSI_ideal_rf_le g q hinj x D
  unfold semiHonestAdvantage
  rw [ProbComp.eval_bind, realJoint_oprfPSI_receiver_eq, PMF.bind_map, add_comm]
  dsimp only [Function.comp_def]
  game_trans gRF using [hmid, (Game.advantage_comm _ _).le]

end HybridPrivacy

/-! ### Sequential OPRF, group-OT, and plain-model DDH-OT PSI -/

section ComposedPSI

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B mY : ℕ)
  [NeZero q] [Module (ZMod q) G]

/-- `oprfSpec`-hybrid OPRF-PSI protocol composing `oprfPSIProtocol` with `seqBatchOPRF mY`. -/
noncomputable def oprfPSISeqOPRFProtocol :=
  (oprfPSIProtocol g q L mY).compose (fun _ => seqBatchOPRF mY (NRUnitKey q L) (BitString L) G)

/-- Composed all-coalition simulator for `oprfPSISeqOPRFProtocol`. -/
noncomputable def oprfPSISeqOPRFSim (I : Finset (Fin 2)) :=
  composeSim (oprfPSIProtocol g q L mY) (oprfPSISim g q L mY I)
    (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G)

/-- Schedule of `oprfPSIGroupOTProtocol`: `mY * (L * B)` calls to `otSpec G` plus messages. -/
abbrev oprfPSIGroupOTSchedule (G : Type) (q L B mY : ℕ) : Schedule 2 (otSpec G) :=
  Schedule.compose (fun _ => fiprOPRFGroupOTSchedule G q L B)
    (Schedule.compose (fun _ => seqOPRFSchedule mY (NRUnitKey q L) (BitString L) G)
      (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G))

/-- Static oracle-round count of `oprfPSIGroupOTSchedule G q L B mY` is `mY * (L * B)`. -/
theorem oracleRounds_oprfPSIGroupOTSchedule (G : Type) (q L B mY : ℕ) :
    (oprfPSIGroupOTSchedule G q L B mY).oracleRounds = mY * (L * B) := by
  unfold oprfPSIGroupOTSchedule
  rw [Schedule.oracleRounds_compose_const _ _ (L * B)
        (fun _ => oracleRounds_fiprOPRFGroupOTSchedule G q L B),
      Schedule.oracleRounds_compose_const _ _ mY (fun _ => oracleRounds_seqOPRFSchedule ..)]
  simp only [Schedule.oracleRounds, mul_one, zero_add]
  exact mul_comm (L * B) mY

/-- `AllReflOracleRounds` holds for `oprfPSIGroupOTSchedule G q L B mY`. -/
theorem allReflOracleRounds_oprfPSIGroupOTSchedule (G : Type) (q L B mY : ℕ) :
    AllReflOracleRounds (oprfPSIGroupOTSchedule G q L B mY) :=
  allReflOracleRounds_compose
    (allReflOracleRounds_compose (allReflOracleRounds_oprfPSISchedule mY _ _ _)
      fun _ => allReflOracleRounds_replicate_refl
        (spec := oprfSpec (NRUnitKey q L) (BitString L) G) mY () (Function.Embedding.refl (Fin 2))
        fun _ => rfl)
    fun _ => allReflOracleRounds_fiprOPRFGroupOTSchedule G q L B

/-- `otSpec G`-hybrid OPRF-PSI protocol composing `oprfPSISeqOPRFProtocol` with FIPR OPRF. -/
noncomputable def oprfPSIGroupOTProtocol :=
  (oprfPSISeqOPRFProtocol g q L mY).compose (fun _ => fiprOPRFGroupOTProtocol g q L B)

/-- Composed all-coalition simulator for `oprfPSIGroupOTProtocol`. -/
noncomputable def oprfPSIGroupOTSim (I : Finset (Fin 2)) :=
  composeSim (oprfPSISeqOPRFProtocol g q L mY) (oprfPSISeqOPRFSim g q L mY I)
    (fun _ => fiprOPRFGroupOTSim g q L B)

private theorem semiHonestAdvantage_oprfPSIGroupOT_eq_of_perfect
    (hpriv : PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol g q L B) (otWorld G)
      (oprfFunctionality (nrUnitEval g)) (fiprOPRFGroupOTSim g q L B))
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (oprfPSIGroupOTProtocol g q L B mY) (otWorld G) psiFunctionality I
        (oprfPSIGroupOTSim g q L B mY I) x D =
      semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x
        (composeDistinguisher (oprfPSIProtocol g q L mY)
          (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G) I x
          (composeDistinguisher (oprfPSISeqOPRFProtocol g q L mY)
            (fun _ => fiprOPRFGroupOTSim g q L B) I x D)) := fun D =>
  (semiHonestAdvantage_compose (W₁ := oprfWorld (nrUnitEval g))
    (fun _ => hpriv) psiFunctionality I _ x D).trans
    (semiHonestAdvantage_compose (W₁ := batchOPRFWorld (nrUnitEval g))
      (fun _ => perfectSemiHonestPrivate_seqBatchOPRF mY (nrUnitEval g)) psiFunctionality I _ x _)

/-- Exact preservation of semi-honest advantage from `oprfPSIGroupOTProtocol` to `oprfPSIProtocol`.
-/
theorem semiHonestAdvantage_oprfPSIGroupOT_eq (hg : g ≠ 0) (hq : q ≤ 2 ^ B)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (oprfPSIGroupOTProtocol g q L B mY) (otWorld G) psiFunctionality I
        (oprfPSIGroupOTSim g q L B mY I) x D =
      semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x
        (composeDistinguisher (oprfPSIProtocol g q L mY)
          (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G) I x
          (composeDistinguisher (oprfPSISeqOPRFProtocol g q L mY)
            (fun _ => fiprOPRFGroupOTSim g q L B) I x D)) :=
  semiHonestAdvantage_oprfPSIGroupOT_eq_of_perfect g q L B mY
    (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq) I x

/-- Plain-model fixed-group OPRF-PSI protocol over Naor–Pinkas `ddhOTProtocol g q`. -/
noncomputable def oprfPSIDDHOTProtocol :=
  (oprfPSIGroupOTProtocol g q L B mY).compose (fun _ => ddhOTProtocol g q)

/-- Composed all-coalition simulator for `oprfPSIDDHOTProtocol`. -/
noncomputable def oprfPSIDDHOTSim (I : Finset (Fin 2)) :=
  composeSim (oprfPSIGroupOTProtocol g q L B mY) (oprfPSIGroupOTSim g q L B mY I)
    (fun _ => ddhOTSimAll g q)

/-- Plain-model fixed-group non-receiver (`I ≠ {1}`) semi-honest privacy of `oprfPSIDDHOTProtocol`
(no generator-surjectivity assumption), bounded by the `NRUnitKey` cross-collision probability. -/
theorem semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_crossCollision
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) {I : Finset (Fin 2)} (hI : I ≠ {1})
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (oprfPSIDDHOTProtocol g q L B mY) noOracleWorld psiFunctionality I
        (oprfPSIDDHOTSim g q L B mY I) x D ≤
      Game.succProbability ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest (x 0) (x 1) (nrUnitEval g k)) := by
  intro D
  have hno : receiverOracleRounds I (oprfPSIGroupOTSchedule G q L B mY) = ∅ := by
    rw [receiverOracleRounds_of_allReflOracleRounds
      (allReflOracleRounds_oprfPSIGroupOTSchedule G q L B mY) I, ite_eq_right hI]
  refine (semiHonestAdvantage_compose_ddhOT_le_of_receiverRounds_empty g q
    (oprfPSIGroupOTProtocol g q L B mY) psiFunctionality (oprfPSIGroupOTSim g q L B mY)
    I x hno D).trans ?_
  rw [semiHonestAdvantage_oprfPSIGroupOT_eq g q L B mY hg hq I x _]
  exact semiHonestAdvantage_oprfPSI_ne_receiver_le_crossCollision g q hI x _

/-- Plain-model fixed-group corrupted-receiver (`I = {1}`) concrete reduction step for
`oprfPSIDDHOTProtocol` (unrestricted `ProbComp` simulator, no efficiency certificate; tracked
under #5293). -/
theorem semiHonestAdvantage_oprfPSIDDHOT_receiver_le
    (hq : q ≤ 2 ^ B) (hinj : Function.Injective fun c : ZMod q => c • g)
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : _ → ProbComp Bool) :
    semiHonestAdvantage (oprfPSIDDHOTProtocol g q L B mY) noOracleWorld psiFunctionality {1}
        (oprfPSIDDHOTSim g q L B mY {1}) x D ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k => ProbComp.eval
          (composeDistinguisher (oprfPSIProtocol g q L mY)
            (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G) {1} x
            (composeDistinguisher (oprfPSISeqOPRFProtocol g q L mY)
              (fun _ => fiprOPRFGroupOTSim g q L B) {1} x
              (composeDistinguisher (oprfPSIGroupOTProtocol g q L B mY)
                (fun _ => ddhOTSimAll g q) {1} x D))
            (oprfPSIReceiverJoint (K := NRUnitKey q L) (nrUnitEval g k) x)))
        ((PMF.uniformOfFintype (BitString L → ZMod q)).bind fun R => ProbComp.eval
          (composeDistinguisher (oprfPSIProtocol g q L mY)
            (fun _ => seqBatchOPRFSim mY (NRUnitKey q L) (BitString L) G) {1} x
            (composeDistinguisher (oprfPSISeqOPRFProtocol g q L mY)
              (fun _ => fiprOPRFGroupOTSim g q L B) {1} x
              (composeDistinguisher (oprfPSIGroupOTProtocol g q L B mY)
                (fun _ => ddhOTSimAll g q) {1} x D))
            (oprfPSIReceiverJoint (K := NRUnitKey q L) (fun a => R a • g) x))) +
      ((mY * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) +
      ∑ j ∈ Finset.range (mY * (L * B)), ddhAdvantage q g
        (roundEnvToFixedDDHDistinguisher g q
          (fixedDDHOTRoundEnvProg g q (oprfPSIGroupOTProtocol g q L B mY) {1} x D j)) := by
  have h1 := semiHonestAdvantage_compose_ddhOT_le_add_sum g q hgen
    (oprfPSIGroupOTProtocol g q L B mY) psiFunctionality (oprfPSIGroupOTSim g q L B mY) {1} x D
  rw [receiverOracleRounds_of_allReflOracleRounds
    (allReflOracleRounds_oprfPSIGroupOTSchedule G q L B mY), ite_eq_left rfl,
    oracleRounds_oprfPSIGroupOTSchedule] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [semiHonestAdvantage_oprfPSIGroupOT_eq_of_perfect g q L B mY
    (perfectSemiHonestPrivate_fiprOPRFGroupOT_of_injective hinj hq) {1} x _]
  exact semiHonestAdvantage_oprfPSI_receiver_le g q hinj x _

end ComposedPSI

/-! ### Exact-uniform-blinding FIPR OPRF-PSI over fair-coin `F.ddhOTProbProtocol` -/

section ProbDDHPSI

variable (F : PrimeOrderGroupFamily)

/-- Plain-model composition of exact-uniform-blinding `oprfPSIGroupOTProtocol` with fair-coin
`PrimeOrderGroupFamily.ddhOTProbProtocol`. -/
noncomputable def oprfPSIDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (L B mY : ℕ) :=
  (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed all-coalition simulator for `oprfPSIDDHOTProbProtocol`. -/
noncomputable def oprfPSIDDHOTProbSim (nSec : ℕ) (d : F.Desc) (L B mY : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
    (oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY I) (fun _ => F.ddhOTProbSimAll nSec d)

private theorem setupSemiHonestAdvantage_oprfPSIGroupOT_eq (setup : PMF F.Desc) (L B mY : ℕ)
    (hB : ∀ d ∈ setup.support, F.order d ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : (d : F.Desc) → _ → ProbComp Bool) :
    setupSemiHonestAdvantage setup
        (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
        (fun d => otWorld (F.Carrier d)) (fun _ => psiFunctionality) I
        (fun d => oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY I) x D =
      setupSemiHonestAdvantage setup
        (fun d => oprfPSIProtocol (F.generator d) (F.order d) L mY)
        (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) I
        (fun d => oprfPSISim (F.generator d) (F.order d) L mY I) x
        (fun d => composeDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY)
          (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d))
          I (x d) (composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
            (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) I (x d) (D d))) := by
  unfold setupSemiHonestAdvantage
  congr 1
  · refine PMF.bind_congr_on_support setup _ _ fun d _ => ?_
    let Dseq := composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
      (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) I (x d) (D d)
    have h1 := eval_idealJoint_composeSim_bind
      (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY) psiFunctionality I
      (oprfPSISeqOPRFSim (F.generator d) (F.order d) L mY I)
      (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) (x d) (D d)
    have h2 := eval_idealJoint_composeSim_bind
      (oprfPSIProtocol (F.generator d) (F.order d) L mY) psiFunctionality I
      (oprfPSISim (F.generator d) (F.order d) L mY I)
      (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)) (x d) Dseq
    simpa only [oprfPSIGroupOTSim, Dseq, ProbComp.eval_bind] using h1.trans h2
  · refine PMF.bind_congr_on_support setup _ _ fun d hd => ?_
    exact (Protocol.bind_realJoint_compose
      (P := oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
      (W₁ := oprfWorld (nrUnitEval (F.generator d))) (W₂ := otWorld (F.Carrier d))
      (fun _ => perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd))
      I (x d) (D d)).trans (Protocol.bind_realJoint_compose
        (P := oprfPSIProtocol (F.generator d) (F.order d) L mY)
        (W₁ := batchOPRFWorld (nrUnitEval (F.generator d)))
        (W₂ := oprfWorld (nrUnitEval (F.generator d)))
        (fun _ => perfectSemiHonestPrivate_seqBatchOPRF mY (nrUnitEval (F.generator d)))
        I (x d) _)

/-- Concrete setup-averaged non-receiver (`I ≠ {1}`) bound for `oprfPSIDDHOTProbProtocol`:
bounded by the setup-averaged `NRUnitKey` cross-collision probability plus the fair-coin OT
sender error (`0` for `I ∈ {∅, Finset.univ}`, `(mY * (L * B)) * (2 / 2 ^ nSec)` for `I = {0}`). -/
theorem advantage_oprfPSIDDHOTProb_ne_receiver_le_crossCollision (setup : PMF F.Desc)
    (nSec L B mY : ℕ) (hB : ∀ d ∈ setup.support, F.order d ≤ 2 ^ B)
    {I : Finset (Fin 2)} (hI : I ≠ {1})
    (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, setupSemiHonestAdvantage setup (fun d => oprfPSIDDHOTProbProtocol F nSec d L B mY)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => oprfPSIDDHOTProbSim F nSec d L B mY I) x D ≤
      Game.succProbability (setup.bind fun d =>
        (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind fun k =>
          psiCrossCollisionTest (x d 0) (x d 1) (nrUnitEval (F.generator d) k)) +
      if I = {0} then ((mY * (L * B) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  intro D
  have hcomp := advantage_bind_compose_ddhOTProb_refl_le_add F (fun _ => setup) nSec
    (mY * (L * B)) (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
    (fun _ => psiFunctionality) I
    (fun d => oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY I) (fun _ => x)
    (fun d => le_of_eq (oracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY))
    (fun d => allReflOracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY)
    (fun _ => D)
  rw [ite_eq_right hI] at hcomp
  refine hcomp.trans (add_le_add ?_ le_rfl)
  rw [setupSemiHonestAdvantage_oprfPSIGroupOT_eq F setup L B mY hB I x _]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, PMF.bind_apply]
  refine (Game.coe_advantage_bind_le_tsum setup _ _).trans (tsum_le_tsum fun d => ?_)
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simpa only [semiHonestAdvantage, ProbComp.eval_bind, Game.coe_succProbability_ennreal] using
    ENNReal.coe_le_coe.mpr
      (semiHonestAdvantage_oprfPSI_ne_receiver_le_crossCollision (F.generator d) (F.order d) hI
        (x d) _)

/-- Concrete setup-averaged corrupted-receiver (`I = {1}`) reduction step for
`oprfPSIDDHOTProbProtocol` (unrestricted `ProbComp` simulator, no `IsPPTOn` certificate; tracked
under #5293): separates the `NRUnitKey`-vs-RF advantage of the composed distinguisher on
`oprfPSIReceiverJoint`, the statistical RF cross-collision term `(mY * maxX) * E[1 / q]`, and the
`mY * (L * B)` fair-coin DDH-OT round advantages via `ddhOTProbRoundEnvProg`. -/
theorem advantage_oprfPSIDDHOTProb_receiver_le (setup : ℕ → PMF F.Desc) (nSec L B mY maxX : ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (hX : ∀ d ∈ (setup nSec).support, (x nSec d 0).card ≤ maxX)
    (D : (n : ℕ) → (d : F.Desc) → _ → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec) (fun d => oprfPSIDDHOTProbProtocol F nSec d L B mY)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) {1}
        (fun d => oprfPSIDDHOTProbSim F nSec d L B mY {1}) (x nSec) (D nSec) ≤
      Game.advantage
        ((setup nSec).bind fun d => nrUnitFnRealGame F d L fun f => ProbComp.eval
          (composeDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY)
            (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d))
            {1} (x nSec d)
            (composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
              (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) {1} (x nSec d)
              (composeDistinguisher (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
                (fun _ => F.ddhOTProbSimAll nSec d) {1} (x nSec d) (D nSec d)))
            (oprfPSIReceiverJoint (K := NRUnitKey (F.order d) L) f (x nSec d))))
        ((setup nSec).bind fun d => nrFnIdealGame F d L fun f => ProbComp.eval
          (composeDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY)
            (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d))
            {1} (x nSec d)
            (composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
              (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) {1} (x nSec d)
              (composeDistinguisher (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
                (fun _ => F.ddhOTProbSimAll nSec d) {1} (x nSec d) (D nSec d)))
            (oprfPSIReceiverJoint (K := NRUnitKey (F.order d) L) f (x nSec d)))) +
      ((mY * maxX : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      ((∑ j ∈ Finset.range (mY * (L * B)),
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY) {1} x D j))
            nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY) {1} x D j))
            nSec)) +
        ((mY * (L * B) : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)) := by
  have hcomp := advantage_bind_compose_ddhOTProb_refl_le_add F setup nSec (mY * (L * B))
    (fun d => oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
    (fun _ => psiFunctionality) {1}
    (fun d => oprfPSIGroupOTSim (F.generator d) (F.order d) L B mY {1}) x
    (fun d => le_of_eq (oracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY))
    (fun d => allReflOracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY) D
  rw [ite_eq_left rfl] at hcomp
  refine hcomp.trans (add_le_add ?_ le_rfl)
  rw [setupSemiHonestAdvantage_oprfPSIGroupOT_eq F (setup nSec) L B mY hB {1} (x nSec) _]
  unfold setupSemiHonestAdvantage
  let Dbatch (d : F.Desc) :=
    composeDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY)
      (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d))
      {1} (x nSec d)
      (composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
        (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) {1} (x nSec d)
        (composeDistinguisher (oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY)
          (fun _ => F.ddhOTProbSimAll nSec d) {1} (x nSec d) (D nSec d)))
  let mid : Game := (setup nSec).bind fun d => nrFnIdealGame F d L fun f =>
    ProbComp.eval (Dbatch d (oprfPSIReceiverJoint (K := NRUnitKey (F.order d) L) f (x nSec d)))
  have hreal : ((setup nSec).bind fun d =>
        ((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
          (batchOPRFWorld (nrUnitEval (F.generator d))) {1} (x nSec d)).bind
          fun r => ProbComp.eval (Dbatch d r)) =
      (setup nSec).bind fun d => nrUnitFnRealGame F d L fun f =>
        ProbComp.eval
          (Dbatch d (oprfPSIReceiverJoint (K := NRUnitKey (F.order d) L) f (x nSec d))) :=
    PMF.bind_congr_on_support (setup nSec) _ _ fun d _ => by
      rw [realJoint_oprfPSI_receiver_eq, PMF.bind_map]
      rfl
  have hmid : Game.advantage ((setup nSec).bind fun d => (ProbComp.eval (idealJoint psiFunctionality
        {1} (oprfPSISim (F.generator d) (F.order d) L mY {1}) (x nSec d))).bind
        fun r => ProbComp.eval (Dbatch d r)) mid ≤
      ((mY * maxX : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    F.advantage_bind_le_mul_expected_inv_order (setup nSec) ((mY * maxX : ℕ) : ℝ≥0) _ _
      fun d hd => by
        have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
        have hrf := advantage_oprfPSISimOf_receiver_rf_le (F.generator d) (F.order d) mY
          (smul_left_injective (ZMod (F.order d)) (F.generator_ne_zero d))
          (ProbComp.uniform (NRUnitKey (F.order d) L)) (nrUnitEval (F.generator d))
          (x nSec d) (Dbatch d)
        have hmul : ((mY * (x nSec d 0).card : ℕ) : ℝ≥0) ≤ ((mY * maxX : ℕ) : ℝ≥0) := by
          exact_mod_cast Nat.mul_le_mul_left mY (hX d hd)
        unfold oprfPSISim
        exact hrf.trans (div_le_div_of_nonneg_right hmul zero_le)
  change Game.advantage _ ((setup nSec).bind fun d =>
      ((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
        (batchOPRFWorld (nrUnitEval (F.generator d))) {1} (x nSec d)).bind
        fun r => ProbComp.eval (Dbatch d r)) ≤ _
  rw [hreal, add_comm]
  game_trans mid using [hmid, le_rfl]

end ProbDDHPSI

end Cslib.Crypto.Protocols.OPRF.FIPR
