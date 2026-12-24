/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Malicious Real/Ideal Multi-Party Computation Taxonomy

This module formalizes the real/ideal simulation paradigm for multi-party computation (MPC) against
static coalitions of up to `k` malicious parties ([DodisRabin2007], Section 8.1.1, Definition 8.1,
pp. 183–185; cf. [Goldreich2004]):

* **Functionalities with refusal inputs (`⊥`):** `OptFunctionality` models probabilistic
  multi-output functionalities on `∀ i, Option (In i)`, where `none` represents refusal to supply
  an input (`⊥`, [DodisRabin2007], p. 184), with `patchOptInput` replacing a coalition `C`'s inputs
  while keeping honest parties' true inputs `some (t i)`.
* **Real execution (`RealModel`):** on inputs `t : ∀ i, In i` under a malicious adversary `A`
  controlling coalition `C`, the real execution produces a joint distribution over
  `ExecutionOutcome` recording each honest party `i ∉ C`'s output (`Option (Out i)`, where `none`
  marks abort / no output) and the adversary's output `advOut`.
* **Three ideal-model output-delivery guarantees** ([DodisRabin2007], pp. 183–184):
  1. **Guaranteed output delivery (`OutputGuarantee.delivery`, `DeliverySimulator`,
     `idealDelivery`):** the ideal adversary chooses effective coalition inputs `t'_C`, the trusted
     party evaluates `f` and delivers `some (y i)` to every honest party `i ∉ C`, and the simulator
     produces `advOut` from `y_C`.
  2. **Fairness (`OutputGuarantee.fair`, `FairSimulator`, `idealFair`):** when the corrupted
     coalition `C` is nonempty (`C.Nonempty`), the ideal adversary may instruct the trusted party
     to abort *before* `f` is evaluated (so no party learns its output), or proceed to full
     delivery to all parties. Fairness against the adversary (preventing a corrupted coalition from
     learning its output while honest parties abort) is captured by `idealFair` itself rather than
     by a single-outcome predicate; `ExecutionOutcome.IsUnanimous` captures only the weaker
     single-outcome honest-party unanimity property (no selective abort among honest parties),
     which already holds under ideal unanimous abort (`idealUnanimousAbort`). When `C = ∅` (all
     parties honest), early abort is prohibited (`FairSimulator.abort_nonempty`) and all honest
     parties receive `f`'s outputs.
  3. **Correctness and privacy without fairness (`OutputGuarantee.withAbort`, `AbortSimulator`,
     `idealWithAbort`):** the ideal adversary learns `y_C` first and, when `C.Nonempty`, may then
     choose which honest parties receive `some (y i)` vs `none`, still preserving honest output
     correctness and privacy. When `C = ∅`, all honest parties always receive `some (y i)`.
* **Detectable-abort fair MPC** ([DodisRabin2007], Section 8.4.2, p. 194): `DetectableOutcome` and
  `DetectableFairModel` augment fair abort with a blamed cheater `blame : Option ι` that always
  identifies a member of the deviating coalition `C` upon abort (`none` upon delivery).
* **Three indistinguishability regimes** ([DodisRabin2007], pp. 184–185):
  `PerfectMaliciousSecure` (exact `PMF` equality), `StatisticallyMaliciousSecure` (`CloseTo` with
  error `ε : ℝ≥0∞`), and `ComputationallyMaliciousSecure` (negligible `Game.advantage` against an
  admitted class of distinguishers over a security-parameterized family).
* **Bridge to semi-honest `Protocol`:** `Protocol.toPassiveRealModel` embeds any protocol of
  `CslibFrontier.Crypto.Protocols.MPC.Basic` into `RealModel` for passive coalitions, and
  `PerfectSemiHonestPrivateLe.toPerfectMaliciousSecure` lifts `k`-threshold perfect semi-honest
  privacy to perfect delivery security against passive coalitions.

Note on [DodisRabin2007], Theorem 8.2 (pp. 185–186): Theorem 8.2 is an unproved survey of six
landmark malicious general-circuit MPC constructions from external literature (GMW87, LMPS04,
BGW88/CCD88, RB89/Beaver91, ILM05); this module formalizes Definition 8.1 and its model-level
invariants, hierarchy, and passive bridge without claiming those external protocol constructions.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Malicious.OptFunctionality`,
  `Cslib.Crypto.Protocols.MPC.Malicious.OptAgreesOnSome`,
  `Cslib.Crypto.Protocols.MPC.Malicious.optAgreesOnSome_ofTotalFunctionality`,
  `Cslib.Crypto.Protocols.MPC.Malicious.patchInput`,
  `Cslib.Crypto.Protocols.MPC.Malicious.restrict_patchInput`,
  `Cslib.Crypto.Protocols.MPC.Malicious.patchOptInput`: functionalities with refusal inputs `none`,
  agreement on total inputs, and coalition input-patching lemmas.
* `Cslib.Crypto.Protocols.MPC.Malicious.ExecutionOutcome`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ExecutionOutcome.Delivered`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ExecutionOutcome.Aborted`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ExecutionOutcome.IsUnanimous`: joint real/ideal
  transcripts and honest delivery/unanimity predicates.
* `Cslib.Crypto.Protocols.MPC.Malicious.RealModel`: universe-polymorphic (`RealModel.{u, v}`)
  real-world malicious execution models.
* `Cslib.Crypto.Protocols.MPC.Malicious.OutputGuarantee`,
  `Cslib.Crypto.Protocols.MPC.Malicious.DeliverySimulator`,
  `Cslib.Crypto.Protocols.MPC.Malicious.FairSimulator`,
  `Cslib.Crypto.Protocols.MPC.Malicious.AbortSimulator`,
  `Cslib.Crypto.Protocols.MPC.Malicious.idealDelivery`,
  `Cslib.Crypto.Protocols.MPC.Malicious.idealFair`,
  `Cslib.Crypto.Protocols.MPC.Malicious.idealWithAbort`,
  `Cslib.Crypto.Protocols.MPC.Malicious.idealExec`: ideal simulators and executions for guaranteed
  output delivery, fair abort, and unfair abort.
* `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ComputationallyMaliciousSecure`: Definition 8.1 in the
  perfect, statistical, and computational regimes.
* `Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome`,
  `Cslib.Crypto.Protocols.MPC.Malicious.DetectableFairSimulator`,
  `Cslib.Crypto.Protocols.MPC.Malicious.idealFairDetectable`,
  `Cslib.Crypto.Protocols.MPC.Malicious.DetectableFairModel`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectDetectableFairSecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyDetectableFairSecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ComputationallyDetectableFairSecure`: detectable-abort fair
  MPC.
* `Cslib.Crypto.Protocols.MPC.Malicious.Protocol.toPassiveRealModel`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallySemiHonestPrivateLe`: passive embedding of
  `MPC.Protocol` and threshold `t`-private statistical semi-honest privacy.

## Main results

* `Cslib.Crypto.Protocols.MPC.Malicious.idealFair_toFairSimulator`,
  `Cslib.Crypto.Protocols.MPC.Malicious.idealWithAbort_toAbortSimulator`: exact distributional
  embeddings `delivery → fair → withAbort`.
* `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.fair_of_delivery`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.withAbort_of_fair`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.fair_of_delivery`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.withAbort_of_fair`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ComputationallyMaliciousSecure.fair_of_delivery`,
  `Cslib.Crypto.Protocols.MPC.Malicious.ComputationallyMaliciousSecure.withAbort_of_fair`:
  strict output-guarantee hierarchy across all three security regimes.
* `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.statisticallySecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.computationallySecure`:
  indistinguishability-regime hierarchy (`perfect → statistical → computational`).
* `Cslib.Crypto.Protocols.MPC.Malicious.delivered_of_mem_support_idealExec_empty`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.prob_not_delivered_le`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.delivered_of_mem_support`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.prob_not_delivered_empty_le`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.delivered_of_mem_support_empty`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.prob_not_unanimous_le`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.isUnanimous_of_mem_support`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectMaliciousSecure.honestOut_eq_of_deterministic`:
  honest-party delivery (including mandatory delivery on all-honest `C = ∅` executions),
  honest-party unanimity (absence of selective abort), and deterministic output-correctness
  invariants.
* `Cslib.Crypto.Protocols.MPC.Malicious.PerfectDetectableFairSecure.blame_mem_of_aborted`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectDetectableFairSecure.statisticallySecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectDetectableFairSecure.toFairSecure`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyDetectableFairSecure.toFairSecure`: cheater
  identifiability, statistical bridge, and forgetting-blame projections for detectable-abort fair
  MPC.
* `Cslib.Crypto.Protocols.MPC.Malicious.PerfectSemiHonestPrivateLe.toPerfectMaliciousSecure`:
  passive-coalition bridge from `MPC.Basic.PerfectSemiHonestPrivateLe`.

## References

* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.1.1
  (Definition 8.1, pp. 183–185) and Section 8.4.2 (detectable abort, p. 194).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Chapter 7.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Malicious

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

universe u v

/-! ### Functionalities with refusal inputs (`⊥`) and real/ideal execution outcomes -/

/-- A probabilistic multi-output functionality whose input domain includes `none` (`⊥`), modeling
faulty parties that refuse to submit an input ([DodisRabin2007], Section 8.1.1, p. 184). -/
abbrev OptFunctionality (ι : Type u) (In Out : ι → Type u) :=
  (∀ i, Option (In i)) → PMF (∀ i, Out i)

/-- Lift a deterministic `Option`-input function to an `OptFunctionality`. -/
@[expose] noncomputable def OptFunctionality.ofDeterministic {ι : Type u} {In Out : ι → Type u}
    (f : (∀ i, Option (In i)) → ∀ i, Out i) : OptFunctionality ι In Out :=
  fun x => PMF.pure (f x)

/-- Lift an `MPC.Functionality` on `Option`-inputs to an `OptFunctionality` via `ProbComp.eval`. -/
@[expose] noncomputable def OptFunctionality.ofFunctionality {m : ℕ} {In Out : Fin m → Type}
    (f : MPC.Functionality m (fun i => Option (In i)) Out) : OptFunctionality (Fin m) In Out :=
  fun x => ProbComp.eval (f x)

/-- Lift a total `MPC.Functionality` to an `OptFunctionality` using a per-party default input
whenever a party supplies `none` (`⊥`). -/
@[expose] noncomputable def OptFunctionality.ofTotalFunctionality {m : ℕ} {In Out : Fin m → Type}
    (defaultIn : ∀ i, In i) (f : MPC.Functionality m In Out) : OptFunctionality (Fin m) In Out :=
  fun x => ProbComp.eval (f fun i => (x i).getD (defaultIn i))

/-- Agreement of an `OptFunctionality` with a total `MPC.Functionality` whenever every party
supplies a non-`⊥` input `some (x i)`. -/
@[expose] def OptAgreesOnSome {m : ℕ} {In Out : Fin m → Type}
    (fOpt : OptFunctionality (Fin m) In Out) (f : MPC.Functionality m In Out) : Prop :=
  ∀ x : ∀ i, In i, fOpt (fun i => some (x i)) = ProbComp.eval (f x)

/-- `OptFunctionality.ofTotalFunctionality defaultIn f` agrees with `f` on all-`some` input
profiles. -/
theorem optAgreesOnSome_ofTotalFunctionality {m : ℕ} {In Out : Fin m → Type}
    (defaultIn : ∀ i, In i) (f : MPC.Functionality m In Out) :
    OptAgreesOnSome (OptFunctionality.ofTotalFunctionality defaultIn f) f :=
  fun _ => rfl

/-- Replace the inputs of coalition `C` with the adversary's effective inputs `t'C` (possibly
`none` = `⊥`), while keeping every honest party `i ∉ C`'s true input `some (t i)`. -/
@[expose] def patchOptInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → Option (In i.val)) :
    ∀ i, Option (In i) :=
  fun i => if h : i ∈ C then t'C ⟨i, h⟩ else some (t i)

@[simp]
theorem patchOptInput_mem {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → Option (In i.val)) {i : ι} (hi : i ∈ C) :
    patchOptInput C t t'C i = t'C ⟨i, hi⟩ := by
  simp [patchOptInput, hi]

@[simp]
theorem patchOptInput_notMem {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → Option (In i.val)) {i : ι} (hi : i ∉ C) :
    patchOptInput C t t'C i = some (t i) := by
  simp [patchOptInput, hi]

@[simp]
theorem patchOptInput_some_self {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) :
    patchOptInput C t (fun i : C => some (t i.val)) = fun i => some (t i) :=
  funext fun i => by by_cases hi : i ∈ C <;> simp [patchOptInput, hi]

/-- Replace the total inputs of coalition `C` with effective inputs `t'C`, keeping every honest
party `i ∉ C`'s true input `t i`. -/
@[expose] def patchInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) : ∀ i, In i :=
  fun i => if h : i ∈ C then t'C ⟨i, h⟩ else t i

@[simp]
theorem patchInput_mem {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) {i : ι} (hi : i ∈ C) :
    patchInput C t t'C i = t'C ⟨i, hi⟩ := by
  simp [patchInput, hi]

@[simp]
theorem patchInput_notMem {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) {i : ι} (hi : i ∉ C) :
    patchInput C t t'C i = t i := by
  simp [patchInput, hi]

@[simp]
theorem restrict_patchInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) :
    C.restrict (patchInput C t t'C) = t'C :=
  funext fun i => patchInput_mem C t t'C i.property

@[simp]
theorem patchInput_restrict {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) :
    patchInput C t (C.restrict t) = t :=
  funext fun i => by by_cases hi : i ∈ C <;> simp [patchInput, hi]

@[simp]
theorem patchOptInput_some_patchInput {ι : Type u} {In : ι → Type u} [DecidableEq ι]
    (C : Finset ι) (t : ∀ i, In i) (t'C : (i : C) → In i.val) :
    patchOptInput C t (fun i => some (t'C i)) = fun i => some (patchInput C t t'C i) :=
  funext fun i => by by_cases hi : i ∈ C <;> simp [patchOptInput, patchInput, hi]

/-- Joint transcript outcome of a real or ideal MPC execution with corrupted coalition `C`
([DodisRabin2007], Definition 8.1, pp. 183–184): each honest party `i ∉ C` receives either a value
`some y` or `none` (abort / no output), paired with the adversary's arbitrary output `advOut`. -/
@[ext] structure ExecutionOutcome (ι : Type u) (Out : ι → Type u) (C : Finset ι)
    (AdvOut : Type u) where
  /-- Outputs received by the honest parties `i ∉ C` (`none` denotes abort / no output). -/
  honestOut : ∀ i : ι, i ∉ C → Option (Out i)
  /-- Arbitrary output emitted by the adversary (or ideal simulator) controlling `C`. -/
  advOut : AdvOut

namespace ExecutionOutcome

variable {ι : Type u} {Out : ι → Type u} {C : Finset ι} {AdvOut : Type u}

/-- Every honest party `i ∉ C` received an output (`some _`). -/
@[expose] def Delivered (o : ExecutionOutcome ι Out C AdvOut) : Prop :=
  ∀ (i : ι) (hi : i ∉ C), (o.honestOut i hi).isSome

/-- No honest party `i ∉ C` received an output (`none` everywhere). -/
@[expose] def Aborted (o : ExecutionOutcome ι Out C AdvOut) : Prop :=
  ∀ (i : ι) (hi : i ∉ C), o.honestOut i hi = none

/-- Honest-party unanimity (absence of selective abort): either every honest party receives an
output or none does. Because this single-outcome predicate inspects only `o.honestOut` and ignores
`o.advOut`, it does not capture MPC fairness against a corrupted coalition (which is captured by
`idealFair`, requiring any abort decision before `f` is evaluated; cf. [DodisRabin2007],
Section 8.1.1, p. 184); unanimity already holds under ideal unanimous abort
(`idealUnanimousAbort`). -/
@[expose] def IsUnanimous (o : ExecutionOutcome ι Out C AdvOut) : Prop :=
  o.Delivered ∨ o.Aborted

/-- Every fully delivered outcome is unanimous across honest parties. -/
theorem Delivered.isUnanimous {o : ExecutionOutcome ι Out C AdvOut} (h : o.Delivered) :
    o.IsUnanimous :=
  Or.inl h

/-- Every fully aborted outcome is unanimous across honest parties. -/
theorem Aborted.isUnanimous {o : ExecutionOutcome ι Out C AdvOut} (h : o.Aborted) :
    o.IsUnanimous :=
  Or.inr h

end ExecutionOutcome

/-- An abstract real-world execution model `REAL_{A, π}(t)` for an MPC protocol `π` against static
coalitions `C` ([DodisRabin2007], Definition 8.1, p. 183). -/
structure RealModel (ι : Type u) (In Out : ι → Type u) where
  /-- Admitted real-world adversaries controlling coalition `C`. -/
  Adv : Finset ι → Type v
  /-- A baseline execution for every coalition, including the all-honest case. -/
  baseline : ∀ C, Adv C
  /-- Output type of adversary `A` controlling coalition `C`. -/
  AdvOut : {C : Finset ι} → Adv C → Type u
  /-- Real joint execution distribution `REAL_{A, π}(t)`. -/
  exec : {C : Finset ι} → (A : Adv C) → (∀ i, In i) →
    PMF (ExecutionOutcome ι Out C (AdvOut A))

/-! ### Ideal-model output-delivery guarantees and simulators -/

/-- The three output-delivery guarantees of [DodisRabin2007], Section 8.1.1, pp. 183–184:
* `delivery`: guaranteed output delivery (all honest parties always receive `f`'s outputs);
* `fair`: fairness (when `C.Nonempty`, the ideal adversary may abort only *before* learning `f`'s
  outputs; when `C = ∅`, all honest parties receive `f`'s outputs);
* `withAbort`: correctness and privacy without fairness (the ideal adversary learns `C`'s outputs
  first and, when `C.Nonempty`, may then withhold outputs from honest parties; when `C = ∅`, all
  honest parties receive `f`'s outputs). -/
inductive OutputGuarantee where
  | delivery
  | fair
  | withAbort
  deriving DecidableEq

/-- Ideal-world adversary (simulator) for **guaranteed output delivery** ([DodisRabin2007],
Definition 8.1, pp. 183–184): given `C`'s true inputs, chooses effective inputs `t'C` (possibly
`none` = `⊥`) and local state, receives `C`'s outputs from `f`, and emits `AdvOut`. -/
structure DeliverySimulator (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) where
  /-- Simulator internal state passed between input choice and output simulation. -/
  State : Type u
  /-- Choose effective inputs for `C` and internal state given `C`'s true inputs. -/
  chooseInput : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State)
  /-- Produce the simulated adversary output given state and `C`'s ideal outputs. -/
  finish : State → ((i : C) → Out i.val) → PMF AdvOut

/-- Ideal-world adversary (simulator) for **fair abort** ([DodisRabin2007], Section 8.1.1, p. 184):
chooses whether to abort *before* `f` is evaluated (`Sum.inl sa`, permitted only when `C.Nonempty`)
or supply effective inputs `Sum.inr (t'C, sd)` for full delivery to all parties. Separating
`AbortState` and `DeliverState` avoids requiring any dummy witness when an ideal adversary never
aborts. -/
structure FairSimulator (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) where
  /-- Simulator internal state carried into the early-abort branch. -/
  AbortState : Type u
  /-- Simulator internal state carried into the delivery branch. -/
  DeliverState : Type u
  /-- Either abort before evaluation (`Sum.inl sa`) or submit effective coalition inputs
  (`Sum.inr (t'C, sd)`). -/
  chooseAction : ((i : C) → In i.val) →
    PMF (Sum AbortState (((i : C) → Option (In i.val)) × DeliverState))
  /-- Early abort is permitted only when the corrupted coalition `C` is nonempty; when `C = ∅`
  (all parties honest), no party can cause the trusted party to abort. -/
  abort_nonempty : ∀ tC sa, Sum.inl sa ∈ (chooseAction tC).support → C.Nonempty
  /-- Produce simulated adversary output on early abort (without seeing any functionality
  output). -/
  finishAbort : AbortState → PMF AdvOut
  /-- Produce simulated adversary output on delivery (seeing `C`'s ideal outputs). -/
  finishDeliver : DeliverState → ((i : C) → Out i.val) → PMF AdvOut

/-- Ideal-world adversary (simulator) for **correctness and privacy without fairness**
([DodisRabin2007], Section 8.1.1, p. 184): chooses effective inputs `t'C`, receives `C`'s outputs
from `f`, and then decides which honest parties receive `some (y i)` vs `none` alongside `AdvOut`.
In `idealWithAbort`, output withholding is honored only when `C.Nonempty`; when `C = ∅`, every
honest party always receives `some (y i)`. -/
structure AbortSimulator (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) where
  /-- Simulator internal state. -/
  State : Type u
  /-- Choose effective coalition inputs and internal state. -/
  chooseInput : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State)
  /-- After seeing `C`'s ideal outputs, choose per-honest-party delivery flags and `AdvOut`. -/
  decideDelivery : State → ((i : C) → Out i.val) →
    PMF ((∀ i : ι, i ∉ C → Bool) × AdvOut)

/-- Ideal execution `IDEAL_{S, f}(t)` with **guaranteed output delivery**. -/
@[expose] noncomputable def idealDelivery {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (ExecutionOutcome ι Out C AdvOut) :=
  (S.chooseInput (fun i => t i.val)).bind fun ⟨t'C, st⟩ =>
    (f (patchOptInput C t t'C)).bind fun y =>
      (S.finish st (fun i => y i.val)).map fun a =>
        ⟨fun i _ => some (y i), a⟩

/-- Ideal execution `IDEAL_{S, f}(t)` with **fair abort**. Because `S.abort_nonempty` forbids the
early-abort branch when `C = ∅`, all-honest executions always evaluate `f` and deliver outputs to
every party. -/
@[expose] noncomputable def idealFair {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : FairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (ExecutionOutcome ι Out C AdvOut) :=
  (S.chooseAction (fun i => t i.val)).bind fun act =>
    match act with
    | .inl sa => (S.finishAbort sa).map fun a => ⟨fun _ _ => none, a⟩
    | .inr ⟨t'C, sd⟩ =>
      (f (patchOptInput C t t'C)).bind fun y =>
        (S.finishDeliver sd (fun i => y i.val)).map fun a =>
          ⟨fun i _ => some (y i), a⟩

/-- Ideal execution `IDEAL_{S, f}(t)` with **unfair abort (correctness and privacy only)**.
Selective output withholding (`deliv i hi = false`) is honored only when the corrupted coalition
`C` is nonempty; when `C = ∅` (all parties honest), every party receives `some (y i)`. -/
@[expose] noncomputable def idealWithAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : AbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (ExecutionOutcome ι Out C AdvOut) :=
  (S.chooseInput (fun i => t i.val)).bind fun ⟨t'C, st⟩ =>
    (f (patchOptInput C t t'C)).bind fun y =>
      (S.decideDelivery st (fun i => y i.val)).map fun ⟨deliv, a⟩ =>
        ⟨fun i hi =>
          if C.Nonempty then (if deliv i hi then some (y i) else none) else some (y i), a⟩

/-- Simulator type indexed by `OutputGuarantee`. -/
abbrev IdealSimulator (g : OutputGuarantee) (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) : Type (u + 1) :=
  match g with
  | .delivery => DeliverySimulator ι In Out C AdvOut
  | .fair => FairSimulator ι In Out C AdvOut
  | .withAbort => AbortSimulator ι In Out C AdvOut

/-- Ideal execution `IDEAL_{S, f}(t)` indexed by `OutputGuarantee`. -/
@[expose] noncomputable def idealExec {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (g : OutputGuarantee) (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u} :
    IdealSimulator g ι In Out C AdvOut → (∀ i, In i) → PMF (ExecutionOutcome ι Out C AdvOut) :=
  match g with
  | .delivery => idealDelivery f C
  | .fair => idealFair f C
  | .withAbort => idealWithAbort f C

/-! ### Exact distributional embeddings between output-delivery guarantees -/

/-- Embed a `DeliverySimulator` into `FairSimulator` by never choosing the abort branch. -/
noncomputable def DeliverySimulator.toFairSimulator {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : DeliverySimulator ι In Out C AdvOut) :
    FairSimulator ι In Out C AdvOut where
  AbortState := PEmpty
  DeliverState := S.State
  chooseAction tC := (S.chooseInput tC).map Sum.inr
  abort_nonempty _ sa _ := PEmpty.elim sa
  finishAbort := PEmpty.elim
  finishDeliver := S.finish

/-- Embedding a `DeliverySimulator` into `FairSimulator` preserves the exact ideal distribution. -/
theorem idealFair_toFairSimulator {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealFair f C S.toFairSimulator t = idealDelivery f C S t := by
  simp [idealFair, idealDelivery, DeliverySimulator.toFairSimulator, pmf_norm]

/-- Embed a `FairSimulator` into `AbortSimulator`: on early abort (`Sum.inl sa`), submit `⊥`
(`none`) for all coalition members, discard `f`'s outputs, and withhold delivery from all honest
parties; on delivery (`Sum.inr (t'C, sd)`), deliver to all honest parties. -/
noncomputable def FairSimulator.toAbortSimulator {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : FairSimulator ι In Out C AdvOut) :
    AbortSimulator ι In Out C AdvOut where
  State := Sum S.AbortState S.DeliverState
  chooseInput tC := (S.chooseAction tC).map fun act =>
    match act with
    | .inl sa => (fun _ => none, .inl sa)
    | .inr ⟨t'C, sd⟩ => (t'C, .inr sd)
  decideDelivery st yC :=
    match st with
    | .inl sa => (S.finishAbort sa).map fun a => (fun _ _ => false, a)
    | .inr sd => (S.finishDeliver sd yC).map fun a => (fun _ _ => true, a)

/-- Embedding a `FairSimulator` into `AbortSimulator` preserves the exact ideal distribution. -/
theorem idealWithAbort_toAbortSimulator {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : FairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealWithAbort f C S.toAbortSimulator t = idealFair f C S t := by
  simp only [idealWithAbort, idealFair, FairSimulator.toAbortSimulator, pmf_norm]
  peel_binds act
  cases act with
  | inl sa => simp [S.abort_nonempty _ sa act_mem, pmf_norm, PMF.bind_const]
  | inr _ => simp [pmf_norm]

/-- Embed a `DeliverySimulator` directly into `AbortSimulator`. -/
noncomputable def DeliverySimulator.toAbortSimulator {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : DeliverySimulator ι In Out C AdvOut) :
    AbortSimulator ι In Out C AdvOut :=
  S.toFairSimulator.toAbortSimulator

theorem idealWithAbort_delivery_toAbortSimulator {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealWithAbort f C S.toAbortSimulator t = idealDelivery f C S t :=
  (idealWithAbort_toAbortSimulator f C S.toFairSimulator t).trans
    (idealFair_toFairSimulator f C S t)

/-! ### Support invariants of the ideal executions -/

/-- Every outcome in the support of `idealDelivery` delivers outputs to all honest parties. -/
theorem delivered_of_mem_support_idealDelivery {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : DeliverySimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : ExecutionOutcome ι Out C AdvOut} (ho : o ∈ (idealDelivery f C S t).support) :
    o.Delivered := by
  supp_cases ho [idealDelivery]
  exact fun _ _ => rfl

/-- Every outcome in the support of `idealFair` satisfies honest-party unanimity (`o.IsUnanimous`):
either every honest party receives an output or none does. Fairness against the adversary is
enforced by `idealFair` requiring abort before `f` is evaluated, while unanimity already holds
under `idealUnanimousAbort`. -/
theorem isUnanimous_of_mem_support_idealFair {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : FairSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : ExecutionOutcome ι Out C AdvOut} (ho : o ∈ (idealFair f C S t).support) :
    o.IsUnanimous := by
  supp_cases ho [idealFair] with ⟨act, -, ho⟩
  cases act <;> supp_cases ho
  · exact Or.inr fun _ _ => rfl
  · exact Or.inl fun _ _ => rfl

/-- Deterministic correctness of `idealWithAbort`: in any supported outcome of `idealWithAbort`
for a deterministic functionality `f`, there is a single effective coalition input `t'C` such that
every honest party `i ∉ C` that receives an output `some y_i` receives the exact value
`f (patchOptInput C t t'C) i`. -/
theorem exists_effectiveInput_of_mem_support_idealWithAbort_deterministic
    {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {f : (∀ i, Option (In i)) → ∀ i, Out i} {C : Finset ι} {AdvOut : Type u}
    {S : AbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : ExecutionOutcome ι Out C AdvOut}
    (ho : o ∈ (idealWithAbort (OptFunctionality.ofDeterministic f) C S t).support) :
    ∃ t'C : (i : C) → Option (In i.val),
      ∀ (i : ι) (hi : i ∉ C) (y : Out i),
        o.honestOut i hi = some y → y = f (patchOptInput C t t'C) i := by
  supp_cases ho [idealWithAbort, OptFunctionality.ofDeterministic] with ⟨⟨t'C, _⟩, -, _, -, rfl⟩
  exact ⟨t'C, fun _ _ _ hy => by grind⟩

/-- Every outcome in the support of `idealExec` against the empty corrupted coalition (`C = ∅`,
all parties honest) delivers outputs to all parties, regardless of the output guarantee `g`
([DodisRabin2007], Section 8.1.1, Definition 8.1). -/
theorem delivered_of_mem_support_idealExec_empty {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {g : OutputGuarantee} {f : OptFunctionality ι In Out} {AdvOut : Type u}
    {S : IdealSimulator g ι In Out ∅ AdvOut} {t : ∀ i, In i}
    {o : ExecutionOutcome ι Out ∅ AdvOut} (ho : o ∈ (idealExec g f ∅ S t).support) :
    o.Delivered := by
  have ho' : o ∈ (idealWithAbort f ∅ (match g, S with
      | .delivery, S => S.toAbortSimulator
      | .fair, S => S.toAbortSimulator
      | .withAbort, S => S) t).support := by
    cases g <;> simpa [idealExec, idealWithAbort_delivery_toAbortSimulator,
      idealWithAbort_toAbortSimulator] using ho
  supp_cases ho' [idealWithAbort]
  exact fun _ _ => by simp

/-! ### Definition 8.1: Perfect, statistical, and computational malicious MPC security -/

/-- **Perfect malicious MPC security** ([DodisRabin2007], Section 8.1.1, Definition 8.1,
pp. 183–184): for every static coalition `C` of size at most `k` and every admitted real adversary
`A`, there exists an ideal simulator `S` (matching output guarantee `g`) whose ideal execution
distribution equals `real.exec A t` on every input profile `t`. -/
@[expose] def PerfectMaliciousSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (g : OutputGuarantee) (k : ℕ) (real : RealModel ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : IdealSimulator g ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, real.exec A t = idealExec g f C S t

/-- **Statistical malicious MPC security** ([DodisRabin2007], Section 8.1.1, Definition 8.1,
pp. 183–184): for every coalition `C` of size at most `k` and every real adversary `A`, there
exists an ideal simulator `S` such that `real.exec A t` and `idealExec g f C S t` are within
statistical distance `ε` (`CloseTo`) on every input profile `t`. -/
@[expose] def StatisticallyMaliciousSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (g : OutputGuarantee) (k : ℕ) (ε : ℝ≥0∞) (real : RealModel ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : IdealSimulator g ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, CloseTo (real.exec A t) (idealExec g f C S t) ε

/-- **Computational malicious MPC security** ([DodisRabin2007], Section 8.1.1, Definition 8.1,
pp. 184–185): vocabulary predicate for a security-parameterized protocol family
`real : ℕ → RealModel ι In Out` against an admitted adversary-family class `AdvAdm`,
simulator-family class `SimAdm`, and distinguisher-family class `DistAdm`. For every coalition `C`
with `C.card ≤ k` and every admitted adversary family `A`, there exists an admitted simulator
family `S` such that for every sequence of input profiles `t` (without a length bound in this
abstract model), the real and ideal transcript ensembles are
`Game.Indistinguishable` against `DistAdm`. -/
@[expose] def ComputationallyMaliciousSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (g : OutputGuarantee) (k : ℕ) (real : ℕ → RealModel ι In Out)
    (f : OptFunctionality ι In Out)
    (AdvAdm : (C : Finset ι) → ((lam : ℕ) → (real lam).Adv C) → Prop)
    (SimAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → IdealSimulator g ι In Out C ((real lam).AdvOut (A lam))) → Prop)
    (DistAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop) :
    Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : (lam : ℕ) → (real lam).Adv C), AdvAdm C A →
    ∃ S : (lam : ℕ) → IdealSimulator g ι In Out C ((real lam).AdvOut (A lam)),
      SimAdm C A S ∧
      ∀ t : ℕ → ∀ i, In i,
        Game.Indistinguishable
          (fun D lam => ((real lam).exec (A lam) (t lam)).bind (D lam))
          (fun D lam => (idealExec g f C (S lam) (t lam)).bind (D lam))
          (DistAdm C A)

/-! ### Hierarchy and invariant theorems -/

section Hierarchy

variable {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]

/-- Perfect security is antitone in the corruption threshold `k`. -/
theorem PerfectMaliciousSecure.mono_threshold {g : OutputGuarantee} {k₁ k₂ : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure g k₂ real f) (hle : k₁ ≤ k₂) :
    PerfectMaliciousSecure g k₁ real f :=
  fun C hC A => h C (hC.trans hle) A

/-- Statistical security is antitone in the corruption threshold `k`. -/
theorem StatisticallyMaliciousSecure.mono_threshold {g : OutputGuarantee} {k₁ k₂ : ℕ} {ε : ℝ≥0∞}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure g k₂ ε real f) (hle : k₁ ≤ k₂) :
    StatisticallyMaliciousSecure g k₁ ε real f :=
  fun C hC A => h C (hC.trans hle) A

/-- Statistical security is monotone in the error bound `ε`. -/
theorem StatisticallyMaliciousSecure.mono_error {g : OutputGuarantee} {k : ℕ} {ε₁ ε₂ : ℝ≥0∞}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure g k ε₁ real f) (hle : ε₁ ≤ ε₂) :
    StatisticallyMaliciousSecure g k ε₂ real f :=
  fun C hC A => (h C hC A).imp fun _ hS t => (hS t).mono hle

/-- Computational security is antitone in the corruption threshold `k`. -/
theorem ComputationallyMaliciousSecure.mono_threshold {g : OutputGuarantee} {k₁ k₂ : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    {AdvAdm SimAdm DistAdm}
    (h : ComputationallyMaliciousSecure g k₂ real f AdvAdm SimAdm DistAdm) (hle : k₁ ≤ k₂) :
    ComputationallyMaliciousSecure g k₁ real f AdvAdm SimAdm DistAdm :=
  fun C hC A hA => h C (hC.trans hle) A hA

/-- Guaranteed output delivery implies fairness (perfect regime). -/
theorem PerfectMaliciousSecure.fair_of_delivery {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure .delivery k real f) :
    PerfectMaliciousSecure .fair k real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S.toFairSimulator, fun t => (hS t).trans (idealFair_toFairSimulator f C S t).symm⟩

/-- Fairness implies correctness and privacy without fairness (perfect regime). -/
theorem PerfectMaliciousSecure.withAbort_of_fair {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure .fair k real f) :
    PerfectMaliciousSecure .withAbort k real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S.toAbortSimulator, fun t => (hS t).trans (idealWithAbort_toAbortSimulator f C S t).symm⟩

/-- Guaranteed output delivery implies fairness (statistical regime). -/
theorem StatisticallyMaliciousSecure.fair_of_delivery {k : ℕ} {ε : ℝ≥0∞}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure .delivery k ε real f) :
    StatisticallyMaliciousSecure .fair k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S.toFairSimulator, fun t => by simpa only [idealExec, idealFair_toFairSimulator] using hS t⟩

/-- Fairness implies correctness and privacy without fairness (statistical regime). -/
theorem StatisticallyMaliciousSecure.withAbort_of_fair {k : ℕ} {ε : ℝ≥0∞}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure .fair k ε real f) :
    StatisticallyMaliciousSecure .withAbort k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S.toAbortSimulator, fun t => by
    simpa only [idealExec, idealWithAbort_toAbortSimulator] using hS t⟩

/-- Guaranteed output delivery implies fairness (computational regime), whenever simulator
admissibility is preserved by `DeliverySimulator.toFairSimulator`. -/
theorem ComputationallyMaliciousSecure.fair_of_delivery {k : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    {AdvAdm SimAdmDeliv SimAdmFair DistAdm}
    (hSim : ∀ C A S, SimAdmDeliv C A S →
      SimAdmFair C A fun lam => (S lam).toFairSimulator)
    (h : ComputationallyMaliciousSecure .delivery k real f AdvAdm SimAdmDeliv DistAdm) :
    ComputationallyMaliciousSecure .fair k real f AdvAdm SimAdmFair DistAdm := fun C hC A hA =>
  let ⟨S, hSadm, hSind⟩ := h C hC A hA
  ⟨fun lam => (S lam).toFairSimulator, hSim C A S hSadm, fun t => by
    simpa only [idealExec, idealFair_toFairSimulator] using hSind t⟩

/-- Fairness implies correctness and privacy without fairness (computational regime), whenever
simulator admissibility is preserved by `FairSimulator.toAbortSimulator`. -/
theorem ComputationallyMaliciousSecure.withAbort_of_fair {k : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    {AdvAdm SimAdmFair SimAdmAbort DistAdm}
    (hSim : ∀ C A S, SimAdmFair C A S →
      SimAdmAbort C A fun lam => (S lam).toAbortSimulator)
    (h : ComputationallyMaliciousSecure .fair k real f AdvAdm SimAdmFair DistAdm) :
    ComputationallyMaliciousSecure .withAbort k real f AdvAdm SimAdmAbort DistAdm :=
  fun C hC A hA =>
  let ⟨S, hSadm, hSind⟩ := h C hC A hA
  ⟨fun lam => (S lam).toAbortSimulator, hSim C A S hSadm, fun t => by
    simpa only [idealExec, idealWithAbort_toAbortSimulator] using hSind t⟩

/-- Perfect security implies `0`-statistical security. -/
theorem PerfectMaliciousSecure.statisticallySecure {g : OutputGuarantee} {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure g k real f) :
    StatisticallyMaliciousSecure g k 0 real f :=
  fun C hC A => match h C hC A with | ⟨S, hS⟩ => ⟨S, fun t => hS t ▸ CloseTo.refl _⟩

/-- `0`-statistical security coincides with perfect security. -/
theorem statisticallyMaliciousSecure_zero_iff {g : OutputGuarantee} {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out} :
    StatisticallyMaliciousSecure g k 0 real f ↔ PerfectMaliciousSecure g k real f := by
  refine ⟨fun h C hC A => (h C hC A).imp fun _ hS t => ?_,
    PerfectMaliciousSecure.statisticallySecure⟩
  ext o
  exact le_antisymm
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using hS t {o})
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using (hS t).symm {o})

/-- **Statistical security with negligible error implies computational security** (against
unrestricted simulator and distinguisher admissibility classes). -/
theorem StatisticallyMaliciousSecure.computationallySecure {g : OutputGuarantee} {k : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out} {ε : ℕ → ℝ≥0}
    {AdvAdm DistAdm}
    (hstat : ∀ lam, StatisticallyMaliciousSecure g k (ε lam) (real lam) f)
    (hneg : Negligible ε) :
    ComputationallyMaliciousSecure g k real f AdvAdm (fun _ _ _ => True) DistAdm :=
  fun C hC A _ =>
    ⟨fun lam => (hstat lam C hC (A lam)).choose, trivial,
      fun t D _ => negligible_of_le hneg fun lam =>
      Game.closeTo_iff_advantage_le.mp
        (((hstat lam C hC (A lam)).choose_spec (t lam)).bind_left (D lam))⟩

/-- Under statistical output-delivery security with error `ε`, the real execution fails to deliver
all honest outputs with probability at most `ε`. -/
theorem StatisticallyMaliciousSecure.prob_not_delivered_le {k : ℕ} {ε : ℝ≥0∞}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure .delivery k ε real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i) :
    (real.exec A t).toOuterMeasure {o | ¬ o.Delivered} ≤ ε :=
  let ⟨_, hS⟩ := h C hC A
  (hS t).toOuterMeasure_not_le_of_support fun _ => delivered_of_mem_support_idealDelivery

/-- Under perfect output-delivery security, every outcome in the support of the real execution
delivers outputs to all honest parties. -/
theorem PerfectMaliciousSecure.delivered_of_mem_support {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure .delivery k real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i)
    {o : ExecutionOutcome ι Out C (real.AdvOut A)} (ho : o ∈ (real.exec A t).support) :
    o.Delivered :=
  let ⟨_, hS⟩ := h C hC A
  delivered_of_mem_support_idealDelivery (hS t ▸ ho)

/-- Under statistical malicious security with error `ε` (for any output guarantee `g` and
threshold `k`), an all-honest execution (`C = ∅`) fails to deliver all outputs with probability
at most `ε`. -/
theorem StatisticallyMaliciousSecure.prob_not_delivered_empty_le {g : OutputGuarantee} {k : ℕ}
    {ε : ℝ≥0∞} {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure g k ε real f) (A : real.Adv ∅) (t : ∀ i, In i) :
    (real.exec A t).toOuterMeasure {o | ¬ o.Delivered} ≤ ε :=
  let ⟨_, hS⟩ := h ∅ (Nat.zero_le k) A
  (hS t).toOuterMeasure_not_le_of_support fun _ => delivered_of_mem_support_idealExec_empty

/-- Under perfect malicious security (for any output guarantee `g` and threshold `k`), every
outcome in the support of an all-honest execution (`C = ∅`) delivers outputs to all parties. -/
theorem PerfectMaliciousSecure.delivered_of_mem_support_empty {g : OutputGuarantee} {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure g k real f) (A : real.Adv ∅) (t : ∀ i, In i)
    {o : ExecutionOutcome ι Out ∅ (real.AdvOut A)} (ho : o ∈ (real.exec A t).support) :
    o.Delivered :=
  let ⟨_, hS⟩ := h ∅ (Nat.zero_le k) A
  delivered_of_mem_support_idealExec_empty (hS t ▸ ho)

/-- Under statistical `.fair` security with error `ε`, the real execution produces a non-unanimous
(selective-abort) honest outcome with probability at most `ε`. -/
theorem StatisticallyMaliciousSecure.prob_not_unanimous_le {k : ℕ} {ε : ℝ≥0}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure .fair k ε real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i) :
    (real.exec A t).toOuterMeasure {o | ¬ o.IsUnanimous} ≤ ε :=
  let ⟨_, hS⟩ := h C hC A
  (hS t).toOuterMeasure_not_le_of_support fun _ => isUnanimous_of_mem_support_idealFair

/-- Under perfect `.fair` security, every outcome in the support of the real execution satisfies
honest-party unanimity (`o.IsUnanimous`). -/
theorem PerfectMaliciousSecure.isUnanimous_of_mem_support {k : ℕ}
    {real : RealModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectMaliciousSecure .fair k real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i)
    {o : ExecutionOutcome ι Out C (real.AdvOut A)} (ho : o ∈ (real.exec A t).support) :
    o.IsUnanimous :=
  let ⟨_, hS⟩ := h C hC A
  isUnanimous_of_mem_support_idealFair (hS t ▸ ho)

/-- Under perfect `withAbort` security for a deterministic functionality `f`, whenever any honest
parties receive outputs in a supported real execution, all delivered honest outputs agree with `f`
evaluated on honest inputs patched by a single effective coalition input `t'C`. -/
theorem PerfectMaliciousSecure.honestOut_eq_of_deterministic {k : ℕ}
    {real : RealModel ι In Out} {f : (∀ i, Option (In i)) → ∀ i, Out i}
    (h : PerfectMaliciousSecure .withAbort k real (OptFunctionality.ofDeterministic f))
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i)
    {o : ExecutionOutcome ι Out C (real.AdvOut A)} (ho : o ∈ (real.exec A t).support) :
    ∃ t'C : (i : C) → Option (In i.val),
      ∀ (i : ι) (hi : i ∉ C) (y : Out i),
        o.honestOut i hi = some y → y = f (patchOptInput C t t'C) i :=
  let ⟨_, hS⟩ := h C hC A
  exists_effectiveInput_of_mem_support_idealWithAbort_deterministic (hS t ▸ ho)

end Hierarchy

/-! ### Detectable-abort fair MPC ([DodisRabin2007], Section 8.4.2, p. 194) -/

section DetectableAbort

/-- Joint execution outcome for **detectable-abort fair MPC** ([DodisRabin2007], Section 8.4.2,
p. 194): augments `ExecutionOutcome` with `blame : Option ι`, identifying a deviating party when
the protocol aborts without output (`none` on delivery). -/
@[ext] structure DetectableOutcome (ι : Type u) (Out : ι → Type u) (C : Finset ι)
    (AdvOut : Type u) where
  /-- Underlying honest outputs and adversary output. -/
  outcome : ExecutionOutcome ι Out C AdvOut
  /-- Detected deviating party on abort (`some p`), or `none` on delivery. -/
  blame : Option ι

/-- Real-world execution model for a fair MPC protocol with **detectable abort**. -/
structure DetectableFairModel (ι : Type u) (In Out : ι → Type u) where
  /-- Admitted real-world adversaries controlling coalition `C`. -/
  Adv : Finset ι → Type v
  /-- A baseline execution for every coalition, including the all-honest case. -/
  baseline : ∀ C, Adv C
  /-- Output type of adversary `A`. -/
  AdvOut : {C : Finset ι} → Adv C → Type u
  /-- Real joint execution distribution including the detected cheater `blame`. -/
  exec : {C : Finset ι} → (A : Adv C) → (∀ i, In i) →
    PMF (DetectableOutcome ι Out C (AdvOut A))

/-- Forget the `blame` field to view a `DetectableFairModel` as an ordinary `RealModel`. -/
@[expose] noncomputable def DetectableFairModel.toRealModel {ι : Type u} {In Out : ι → Type u}
    (real : DetectableFairModel.{u, v} ι In Out) : RealModel.{u, v} ι In Out where
  Adv := real.Adv
  baseline := real.baseline
  AdvOut := real.AdvOut
  exec A t := (real.exec A t).map DetectableOutcome.outcome

/-- Projection lemma for `DetectableFairModel.toRealModel.exec`. -/
@[simp, scoped grind =]
theorem DetectableFairModel.toRealModel_exec {ι : Type u} {In Out : ι → Type u}
    (real : DetectableFairModel.{u, v} ι In Out) {C : Finset ι} (A : real.Adv C) (t : ∀ i, In i) :
    real.toRealModel.exec A t = (real.exec A t).map DetectableOutcome.outcome := rfl

/-- Ideal-world simulator for **detectable-abort fair MPC**: on early abort, the simulator must
designate a blamed cheater `p : C` (necessarily inside the corrupted coalition `C`, so no honest
party is ever blamed); on delivery, `blame = none`. -/
structure DetectableFairSimulator (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) where
  /-- Simulator internal state carried into the early-abort branch. -/
  AbortState : Type u
  /-- Simulator internal state carried into the delivery branch. -/
  DeliverState : Type u
  /-- Either abort before evaluation and blame a member `p : C` (`Sum.inl (p, sa)`), or submit
  effective coalition inputs (`Sum.inr (t'C, sd)`). -/
  chooseAction : ((i : C) → In i.val) →
    PMF (Sum (C × AbortState) (((i : C) → Option (In i.val)) × DeliverState))
  /-- Produce simulated adversary output on early abort. -/
  finishAbort : AbortState → PMF AdvOut
  /-- Produce simulated adversary output on delivery. -/
  finishDeliver : DeliverState → ((i : C) → Out i.val) → PMF AdvOut

/-- Ideal execution for detectable-abort fair MPC. -/
@[expose] noncomputable def idealFairDetectable {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DetectableFairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (DetectableOutcome ι Out C AdvOut) :=
  (S.chooseAction (fun i => t i.val)).bind fun act =>
    match act with
    | .inl ⟨p, sa⟩ => (S.finishAbort sa).map fun a => ⟨⟨fun _ _ => none, a⟩, some p.val⟩
    | .inr ⟨t'C, sd⟩ =>
      (f (patchOptInput C t t'C)).bind fun y =>
        (S.finishDeliver sd (fun i => y i.val)).map fun a =>
          ⟨⟨fun i _ => some (y i), a⟩, none⟩

/-- Forget `blame` to obtain an ordinary `FairSimulator` from a `DetectableFairSimulator`. -/
noncomputable def DetectableFairSimulator.toFairSimulator {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : DetectableFairSimulator ι In Out C AdvOut) :
    FairSimulator ι In Out C AdvOut where
  AbortState := S.AbortState
  DeliverState := S.DeliverState
  chooseAction tC := (S.chooseAction tC).map fun act =>
    match act with
    | .inl ⟨_, sa⟩ => .inl sa
    | .inr p => .inr p
  abort_nonempty tC sa h := by
    supp_cases h with ⟨act, -, hact⟩
    cases act with
    | inl p =>
      rcases p with ⟨q, _⟩
      exact ⟨q.val, q.property⟩
    | inr _ => cases hact
  finishAbort := S.finishAbort
  finishDeliver := S.finishDeliver

theorem map_outcome_idealFairDetectable {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DetectableFairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    (idealFairDetectable f C S t).map DetectableOutcome.outcome =
      idealFair f C S.toFairSimulator t := by
  simp only [idealFairDetectable, idealFair, DetectableFairSimulator.toFairSimulator, pmf_norm]
  peel_binds act
  cases act <;> simp only [pmf_norm]

/-- Perfect security for **detectable-abort fair MPC**. -/
@[expose] def PerfectDetectableFairSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (k : ℕ) (real : DetectableFairModel ι In Out) (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : DetectableFairSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, real.exec A t = idealFairDetectable f C S t

/-- Statistical security for **detectable-abort fair MPC**. -/
@[expose] def StatisticallyDetectableFairSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0∞) (real : DetectableFairModel ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : DetectableFairSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, CloseTo (real.exec A t) (idealFairDetectable f C S t) ε

/-- Computational security for **detectable-abort fair MPC** (vocabulary predicate). -/
@[expose] def ComputationallyDetectableFairSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (k : ℕ) (real : ℕ → DetectableFairModel ι In Out) (f : OptFunctionality ι In Out)
    (AdvAdm : (C : Finset ι) → ((lam : ℕ) → (real lam).Adv C) → Prop)
    (SimAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → DetectableFairSimulator ι In Out C ((real lam).AdvOut (A lam))) → Prop)
    (DistAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → DetectableOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop) :
    Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : (lam : ℕ) → (real lam).Adv C), AdvAdm C A →
    ∃ S : (lam : ℕ) → DetectableFairSimulator ι In Out C ((real lam).AdvOut (A lam)),
      SimAdm C A S ∧
      ∀ t : ℕ → ∀ i, In i,
        Game.Indistinguishable
          (fun D lam => ((real lam).exec (A lam) (t lam)).bind (D lam))
          (fun D lam => (idealFairDetectable f C (S lam) (t lam)).bind (D lam))
          (DistAdm C A)

/-- Every supported outcome of `idealFairDetectable` either delivers all honest outputs with
`blame = none`, or aborts all honest outputs while blaming a member `p ∈ C`. -/
theorem delivered_or_blame_mem_of_mem_support_idealFairDetectable
    {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : DetectableFairSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {d : DetectableOutcome ι Out C AdvOut} (hd : d ∈ (idealFairDetectable f C S t).support) :
    (d.outcome.Delivered ∧ d.blame = none) ∨
      (d.outcome.Aborted ∧ ∃ p ∈ C, d.blame = some p) := by
  supp_cases hd [idealFairDetectable] with ⟨⟨⟨p, hp⟩, _⟩ | _, -, hd⟩ <;> supp_cases hd
  · exact Or.inr ⟨fun _ _ => rfl, p, hp, rfl⟩
  · exact Or.inl ⟨fun _ _ => rfl, rfl⟩

/-- Under perfect detectable-abort fair security, whenever an execution aborts (and at least one
honest party exists, or simply whenever `d.blame` is set), a member `p ∈ C` is blamed; no honest
party is ever falsely accused. -/
theorem PerfectDetectableFairSecure.blame_mem_of_some {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {real : DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectDetectableFairSecure k real f) {C : Finset ι} (hC : C.card ≤ k)
    (A : real.Adv C) (t : ∀ i, In i) {d : DetectableOutcome ι Out C (real.AdvOut A)}
    (hd : d ∈ (real.exec A t).support) {p : ι} (hp : d.blame = some p) : p ∈ C := by
  obtain ⟨_, hS⟩ := h C hC A
  have := delivered_or_blame_mem_of_mem_support_idealFairDetectable (hS t ▸ hd)
  grind

/-- Under perfect detectable-abort fair security, if `i ∉ C` receives `none`, then some member
`p ∈ C` is blamed (`d.blame = some p`). -/
theorem PerfectDetectableFairSecure.blame_mem_of_aborted {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {real : DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectDetectableFairSecure k real f) {C : Finset ι} (hC : C.card ≤ k)
    (A : real.Adv C) (t : ∀ i, In i) {d : DetectableOutcome ι Out C (real.AdvOut A)}
    (hd : d ∈ (real.exec A t).support) {i : ι} (hi : i ∉ C)
    (hnone : d.outcome.honestOut i hi = none) : ∃ p ∈ C, d.blame = some p := by
  obtain ⟨_, hS⟩ := h C hC A
  have := delivered_or_blame_mem_of_mem_support_idealFairDetectable (hS t ▸ hd)
  grind [ExecutionOutcome.Delivered]

/-- Perfect detectable-abort fair security implies `0`-statistical detectable-abort fair
security. -/
theorem PerfectDetectableFairSecure.statisticallySecure {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {real : DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectDetectableFairSecure k real f) :
    StatisticallyDetectableFairSecure k 0 real f :=
  fun C hC A => match h C hC A with | ⟨S, hS⟩ => ⟨S, fun t => hS t ▸ CloseTo.refl _⟩

/-- Forgetting `blame` turns perfect detectable-abort fair security into ordinary perfect fair
security. -/
theorem PerfectDetectableFairSecure.toFairSecure {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {real : DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (h : PerfectDetectableFairSecure k real f) :
    PerfectMaliciousSecure .fair k real.toRealModel f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S.toFairSimulator, fun t => (congrArg _ (hS t)).trans (map_outcome_idealFairDetectable f C S t)⟩

/-- Forgetting `blame` turns statistical detectable-abort fair security into ordinary statistical
fair security. -/
theorem StatisticallyDetectableFairSecure.toFairSecure {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0∞} {real : DetectableFairModel ι In Out}
    {f : OptFunctionality ι In Out} (h : StatisticallyDetectableFairSecure k ε real f) :
    StatisticallyMaliciousSecure .fair k ε real.toRealModel f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S.toFairSimulator, fun t => by
    simpa only [DetectableFairModel.toRealModel, idealExec, ← map_outcome_idealFairDetectable]
      using (hS t).map _⟩

end DetectableAbort

/-! ### Bridge from semi-honest `MPC.Protocol` (`Basic.lean`) -/

section PassiveBridge

/-- Embed any synchronous `m`-party `Protocol` from `CslibFrontier.Crypto.Protocols.MPC.Basic`
into `RealModel` for **passive (semi-honest)** adversaries: for every coalition `C`, the unique
passive adversary (`PUnit`) executes `proto` honestly and outputs the coalition's joint views. -/
noncomputable def Protocol.toPassiveRealModel {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec) :
    RealModel.{0, 0} (Fin m) In Out where
  Adv _ := PUnit
  baseline _ := PUnit.unit
  AdvOut {C} _ := (i : C) → PartyView In Coins sc i
  exec {C} _ x :=
    (proto.realJoint W C x).map fun ⟨views, outs⟩ =>
      ⟨fun i _ => some (outs i), views⟩

/-- **Passive bridge from `PerfectSemiHonestPrivateLe`:** every `k`-threshold perfectly private
semi-honest `Protocol` (such as `BGW.bgwSumProtocol` or `CircuitEval`'s GMW protocol) satisfies
`PerfectMaliciousSecure .delivery k` in its passive `RealModel` against
`OptFunctionality.ofTotalFunctionality defaultIn f`. -/
theorem PerfectSemiHonestPrivateLe.toPerfectMaliciousSecure {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {k : ℕ}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : MPC.Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivateLe k proto W f S) (defaultIn : ∀ i, In i) :
    PerfectMaliciousSecure .delivery k (Protocol.toPassiveRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) := fun C hC _ =>
  ⟨⟨_, fun tC => PMF.pure (fun i => some (tC i), tC), fun tC yC => ProbComp.eval (S C tC yC)⟩,
    fun t => by
      simp only [Protocol.toPassiveRealModel, idealExec, idealDelivery,
        OptFunctionality.ofTotalFunctionality, (h C hC t).symm, eval_idealJoint,
        patchOptInput_some_self, Option.getD_some, pmf_norm]
      rfl⟩

/-- Threshold (`t`-private) statistical semi-honest privacy with error `ε : ℝ≥0∞`. -/
@[expose] def StatisticallySemiHonestPrivateLe {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} (t : ℕ)
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) (ε : ℝ≥0∞) : Prop :=
  ∀ (I : Finset (Fin m)), I.card ≤ t → ∀ (x : (i : Fin m) → In i),
    CloseTo (ProbComp.eval (idealJoint f I (S I) x)) (proto.realJoint W I x) ε

end PassiveBridge

end Cslib.Crypto.Protocols.MPC.Malicious
