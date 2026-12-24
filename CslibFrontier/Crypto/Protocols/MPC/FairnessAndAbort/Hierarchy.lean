/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Malicious
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Output-Delivery Security Hierarchy, Public-Transcript Blame Upgrade, and Separations

This module extends `Cslib.Crypto.Protocols.MPC.Malicious` (which defines `ExecutionOutcome`,
`RealModel`, `DetectableOutcome`, `DetectableFairModel`, `StatisticallyMaliciousSecure` for
`.delivery`, `.fair`, and `.withAbort`, and `StatisticallyDetectableFairSecure`) directly via
`Cslib.Probability.CloseTo` — with zero parallel outcome/model copies and all public error bounds in
`ℝ≥0` — to complete the four-level malicious MPC output-delivery lattice:

1. **Blamed Guaranteed Output Delivery (`DetectableDelivery`):** extends
   `StatisticallyMaliciousSecure .delivery` to `DetectableFairModel` by requiring `blame = none`.
2. **Fairness:** reuses `StatisticallyDetectableFairSecure` (blamed) and
   `StatisticallyMaliciousSecure .fair` (plain) from `MPC.Malicious`.
3. **Security with Identifiable Abort (`IdentifiableAbort`):** the ideal adversary learns `y_C`
   first and then either delivers `y` to all honest parties (`blame = none`) or unanimously aborts
   all honest parties while blaming a corrupted member `cheater ∈ C` (`NoFalseAccusation`).
4. **Security with Unanimous Abort (`UnanimousAbort`):** after learning `y_C`, the ideal adversary
   either delivers to all honest parties or aborts all honest parties, strictly refining selective
   abort (`StatisticallyMaliciousSecure .withAbort`).

The definitions, public-transcript blame upgrade (`PublicBlameAuditLayer`), and concrete finite
separations in this module are original library developments extending the taxonomy of
`MPC.Malicious` (cf. [DodisRabin2007], §8.1.1 & §8.4.2).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome.Delivered`,
  `Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome.AbortedWithBlame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome.NoFalseAccusation`,
  `Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome.ValidIdAbort`: delivery, blamed-abort,
  and zero-false-accusation predicates on `MPC.Malicious.DetectableOutcome`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.idealDeliveryDetectable`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbortSimulator`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.idealIdentifiableAbort`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.UnanimousAbortSimulator`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.idealUnanimousAbort`: ideal simulators and
  executions for blamed delivery, identifiable abort, and unanimous abort.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.DetectableDelivery`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbort`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.UnanimousAbort`: statistical security predicates
  (with `ε : ℝ≥0` via `CloseTo`) extending `MPC.Malicious`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.TranscriptRealModel`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.PublicBlameAuditLayer`: public-transcript real
  models and zero-oracle blame-audit layers.

## Main results

* Delivery-lattice implications:
  `DetectableDelivery.toDetectableFair`, `DetectableDelivery.toDelivery`,
  `StatisticallyDetectableFairSecure.toIdentifiableAbort`,
  `IdentifiableAbort.toUnanimousAbort`, `fair_toUnanimousAbort`,
  `UnanimousAbort.toWithAbort`, and zero-loss promotion
  `withAbort_toUnanimousAbort_of_all_isUnanimous`.
* Failure probability bounds:
  `IdentifiableAbort.prob_falseAccusation_le`,
  `IdentifiableAbort.succProbability_falseAccusation_le`,
  `IdentifiableAbort.prob_invalidIdAbort_le`, `DetectableDelivery.prob_not_delivered_le`.
* Public-transcript blame upgrade: `PublicBlameAuditLayer.upgrade_identifiableAbort`.
* Strict reverse separations:
  `exists_detectableFair_not_delivery`, `exists_identifiableAbort_not_fair`,
  `exists_unanimousAbort_not_identifiableAbort`, `exists_withAbort_not_unanimousAbort`.
-/

public section

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Probability
open scoped NNReal

universe u v

/-! ### 1. Predicates on `MPC.Malicious.DetectableOutcome` -/

namespace Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome

variable {ι : Type u} {Out : ι → Type u} {C : Finset ι} {AdvOut : Type u}

/-- Clean delivery: every honest party receives an output and no party is blamed. -/
@[expose] def Delivered (o : DetectableOutcome ι Out C AdvOut) : Prop :=
  o.outcome.Delivered ∧ o.blame = none

/-- Unanimous identifiable abort: all honest parties abort and unanimously blame a corrupted party
`cheater ∈ C`. -/
@[expose] def AbortedWithBlame (o : DetectableOutcome ι Out C AdvOut) : Prop :=
  o.outcome.Aborted ∧ ∃ cheater ∈ C, o.blame = some cheater

/-- Zero false accusation: whenever any party `cheater` is blamed, it belongs to the corrupted
coalition `C` (no honest party is ever framed). -/
@[expose] def NoFalseAccusation (o : DetectableOutcome ι Out C AdvOut) : Prop :=
  ∀ cheater : ι, o.blame = some cheater → cheater ∈ C

/-- Valid identifiable-abort outcome: either all honest parties receive outputs with `blame = none`,
or all honest parties abort and blame a member of `C`. -/
@[expose] def ValidIdAbort (o : DetectableOutcome ι Out C AdvOut) : Prop :=
  o.Delivered ∨ o.AbortedWithBlame

/-- Clean delivery satisfies `NoFalseAccusation`. -/
theorem Delivered.noFalseAccusation {o : DetectableOutcome ι Out C AdvOut}
    (h : o.Delivered) : o.NoFalseAccusation := fun _ hc => by
  simp [h.2] at hc

/-- Unanimous blamed abort satisfies `NoFalseAccusation`. -/
theorem AbortedWithBlame.noFalseAccusation {o : DetectableOutcome ι Out C AdvOut}
    (h : o.AbortedWithBlame) : o.NoFalseAccusation := fun cheater hc => by
  obtain ⟨_, p, hp, hpeq⟩ := h
  exact Option.some.inj (hc.symm.trans hpeq) ▸ hp

/-- Every valid identifiable-abort outcome satisfies `NoFalseAccusation`. -/
theorem ValidIdAbort.noFalseAccusation {o : DetectableOutcome ι Out C AdvOut}
    (h : o.ValidIdAbort) : o.NoFalseAccusation :=
  h.elim Delivered.noFalseAccusation AbortedWithBlame.noFalseAccusation

/-- Every valid identifiable-abort outcome satisfies honest-party unanimity. -/
theorem ValidIdAbort.isUnanimous {o : DetectableOutcome ι Out C AdvOut}
    (h : o.ValidIdAbort) : o.outcome.IsUnanimous :=
  h.elim (fun hd => hd.1.isUnanimous) (fun ha => ha.1.isUnanimous)

end Cslib.Crypto.Protocols.MPC.Malicious.DetectableOutcome

/-! ### 2. Output-Delivery Hierarchy Extending `MPC.Malicious` -/

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

section IdealModels

/-- Ideal execution for **blamed guaranteed output delivery**: evaluates `f` and delivers outputs
to every honest party with `blame = none`. -/
@[expose] noncomputable def idealDeliveryDetectable {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (DetectableOutcome ι Out C AdvOut) :=
  (idealDelivery f C S t).map fun o => ⟨o, none⟩

/-- Ideal-world simulator for **security with identifiable abort (ID-Abort)**: chooses effective
coalition inputs `t'C`, receives `C`'s ideal outputs `y_C` from `f` *first*, and then either
delivers `y` to all honest parties (`Sum.inr a`, `blame = none`) or aborts all honest parties while
unanimously blaming a corrupted member `cheater : C` (`Sum.inl (cheater, a)`). Because `C` is
empty when `C = ∅`, all-honest executions necessarily deliver. -/
structure IdentifiableAbortSimulator (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) where
  /-- Simulator internal state passed from input choice to post-output delivery/abort choice. -/
  State : Type u
  /-- Choose effective coalition inputs and internal state given `C`'s true inputs. -/
  chooseInput : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State)
  /-- After learning `C`'s ideal outputs `y_C`, either unanimously abort while blaming
  `cheater : C` (`Sum.inl (cheater, a)`) or deliver outputs to all honest parties (`Sum.inr a`). -/
  decideOutcome : State → ((i : C) → Out i.val) → PMF (Sum (C × AdvOut) AdvOut)

/-- Ideal execution `IDEAL_{S, f}^{id-abort}(t)` for **security with identifiable abort**. -/
@[expose] noncomputable def idealIdentifiableAbort {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : IdentifiableAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (DetectableOutcome ι Out C AdvOut) :=
  (S.chooseInput (fun i => t i.val)).bind fun ⟨t'C, st⟩ =>
    (f (patchOptInput C t t'C)).bind fun y =>
      (S.decideOutcome st (fun i => y i.val)).map fun dec =>
        match dec with
        | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
        | .inr a => ⟨⟨fun i _ => some (y i), a⟩, none⟩

/-- Ideal-world simulator for **security with unanimous abort**: chooses effective inputs `t'C`,
receives `C`'s ideal outputs `y_C`, and then chooses a single delivery flag `deliv : Bool` shared
by all honest parties (`true` = all receive outputs, `false` = all abort when `C.Nonempty`). -/
structure UnanimousAbortSimulator (ι : Type u) (In Out : ι → Type u)
    (C : Finset ι) (AdvOut : Type u) where
  /-- Simulator internal state. -/
  State : Type u
  /-- Choose effective coalition inputs and internal state. -/
  chooseInput : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State)
  /-- After learning `C`'s ideal outputs, choose a unanimous delivery flag and `AdvOut`. -/
  decideUnanimous : State → ((i : C) → Out i.val) → PMF (Bool × AdvOut)

/-- Ideal execution `IDEAL_{S, f}^{u-abort}(t)` for **security with unanimous abort**. -/
@[expose] noncomputable def idealUnanimousAbort {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : UnanimousAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (ExecutionOutcome ι Out C AdvOut) :=
  (S.chooseInput (fun i => t i.val)).bind fun ⟨t'C, st⟩ =>
    (f (patchOptInput C t t'C)).bind fun y =>
      (S.decideUnanimous st (fun i => y i.val)).map fun ⟨deliv, a⟩ =>
        ⟨fun i _ => if C.Nonempty then (if deliv then some (y i) else none) else some (y i), a⟩

/-! #### Exact zero-loss simulator embeddings -/

/-- Embed a `DeliverySimulator` into `DetectableFairSimulator` by never aborting. -/
@[expose] noncomputable def deliveryToDetectableFair {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : DeliverySimulator ι In Out C AdvOut) :
    DetectableFairSimulator ι In Out C AdvOut where
  AbortState := PEmpty
  DeliverState := S.State
  chooseAction tC := (S.chooseInput tC).map Sum.inr
  finishAbort := PEmpty.elim
  finishDeliver := S.finish

/-- Embedding a `DeliverySimulator` into `DetectableFairSimulator` preserves exact ideal laws. -/
@[simp, scoped grind =]
theorem idealFairDetectable_deliveryToDetectableFair {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealFairDetectable f C (deliveryToDetectableFair S) t = idealDeliveryDetectable f C S t := by
  simp [idealFairDetectable, idealDeliveryDetectable, idealDelivery, deliveryToDetectableFair,
    pmf_norm]

/-- Projecting `idealDeliveryDetectable` onto `outcome` recovers `idealDelivery`. -/
@[simp, scoped grind =]
theorem map_outcome_idealDeliveryDetectable {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    (idealDeliveryDetectable f C S t).map DetectableOutcome.outcome = idealDelivery f C S t := by
  rw [idealDeliveryDetectable, PMF.map_comp]
  exact PMF.map_id (idealDelivery f C S t)

/-- Embed a `DetectableFairSimulator` into `IdentifiableAbortSimulator`: on early abort
`Sum.inl (p, sa)`, submit `⊥` (`none`) for coalition `C`, ignore `y_C`, and abort blaming `p`;
on delivery `Sum.inr (t'C, sd)`, submit `t'C` and deliver to all honest parties. -/
@[expose] noncomputable def detectableFairToIdAbort {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : DetectableFairSimulator ι In Out C AdvOut) :
    IdentifiableAbortSimulator ι In Out C AdvOut where
  State := Sum (C × S.AbortState) S.DeliverState
  chooseInput tC := (S.chooseAction tC).map fun act =>
    match act with
    | .inl ⟨p, sa⟩ => (fun _ => none, .inl ⟨p, sa⟩)
    | .inr ⟨t'C, sd⟩ => (t'C, .inr sd)
  decideOutcome st yC :=
    match st with
    | .inl ⟨p, sa⟩ => (S.finishAbort sa).map fun a => .inl ⟨p, a⟩
    | .inr sd => (S.finishDeliver sd yC).map Sum.inr

/-- Embedding a `DetectableFairSimulator` into `IdentifiableAbortSimulator` preserves exact laws. -/
@[simp, scoped grind =]
theorem idealIdentifiableAbort_detectableFairToIdAbort {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : DetectableFairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealIdentifiableAbort f C (detectableFairToIdAbort S) t = idealFairDetectable f C S t := by
  simp only [idealIdentifiableAbort, idealFairDetectable, detectableFairToIdAbort, pmf_norm]
  peel_binds act
  cases act with
  | inl p =>
    rcases p with ⟨c, sa⟩
    simp only [pmf_norm, PMF.bind_const]
  | inr p =>
    rcases p with ⟨t'C, sd⟩
    simp only [pmf_norm]

/-- Forget the blamed cheater to embed an `IdentifiableAbortSimulator` into
`UnanimousAbortSimulator`. -/
@[expose] noncomputable def idAbortToUnanimous {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : IdentifiableAbortSimulator ι In Out C AdvOut) :
    UnanimousAbortSimulator ι In Out C AdvOut where
  State := S.State
  chooseInput := S.chooseInput
  decideUnanimous st yC := (S.decideOutcome st yC).map fun dec =>
    match dec with
    | .inl ⟨_, a⟩ => (false, a)
    | .inr a => (true, a)

/-- Projecting `idealIdentifiableAbort` onto `outcome` coincides with `idealUnanimousAbort`. -/
@[simp, scoped grind =]
theorem map_outcome_idealIdentifiableAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : IdentifiableAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    (idealIdentifiableAbort f C S t).map DetectableOutcome.outcome =
      idealUnanimousAbort f C (idAbortToUnanimous S) t := by
  simp only [idealIdentifiableAbort, idealUnanimousAbort, idAbortToUnanimous, pmf_norm]
  peel_binds p
  peel_binds y
  peel_binds dec
  cases dec with
  | inl q =>
    have hne : C.Nonempty := ⟨q.1.val, q.1.property⟩
    simp [hne]
  | inr a => simp

/-- Embed a `FairSimulator` into `UnanimousAbortSimulator`. -/
@[expose] noncomputable def fairToUnanimous {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : FairSimulator ι In Out C AdvOut) :
    UnanimousAbortSimulator ι In Out C AdvOut where
  State := Sum S.AbortState S.DeliverState
  chooseInput tC := (S.chooseAction tC).map fun act =>
    match act with
    | .inl sa => (fun _ => none, .inl sa)
    | .inr ⟨t'C, sd⟩ => (t'C, .inr sd)
  decideUnanimous st yC :=
    match st with
    | .inl sa => (S.finishAbort sa).map (false, ·)
    | .inr sd => (S.finishDeliver sd yC).map (true, ·)

/-- Embedding a `FairSimulator` into `UnanimousAbortSimulator` preserves exact ideal laws. -/
@[simp, scoped grind =]
theorem idealUnanimousAbort_fairToUnanimous {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : FairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealUnanimousAbort f C (fairToUnanimous S) t = idealFair f C S t := by
  simp only [idealUnanimousAbort, idealFair, fairToUnanimous, pmf_norm]
  peel_binds act
  cases act with
  | inl sa =>
    have hne : C.Nonempty := S.abort_nonempty _ sa act_mem
    simp only [hne, pmf_norm, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  | inr p => simp only [pmf_norm, ↓reduceIte, ite_self]

/-- Embed a `UnanimousAbortSimulator` into `AbortSimulator` (selective abort). -/
@[expose] noncomputable def unanimousToSelective {ι : Type u} {In Out : ι → Type u}
    {C : Finset ι} {AdvOut : Type u} (S : UnanimousAbortSimulator ι In Out C AdvOut) :
    AbortSimulator ι In Out C AdvOut where
  State := S.State
  chooseInput := S.chooseInput
  decideDelivery st yC := (S.decideUnanimous st yC).map fun ⟨deliv, a⟩ => (fun _ _ => deliv, a)

/-- Embedding a `UnanimousAbortSimulator` into `AbortSimulator` preserves exact ideal laws. -/
@[simp, scoped grind =]
theorem idealWithAbort_unanimousToSelective {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type u}
    (S : UnanimousAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealWithAbort f C (unanimousToSelective S) t = idealUnanimousAbort f C S t := by
  simp [idealWithAbort, idealUnanimousAbort, unanimousToSelective, pmf_norm]

/-! #### Support invariants of ideal executions -/

/-- Every supported outcome of `idealDeliveryDetectable` delivers all honest outputs with
`blame = none`. -/
theorem delivered_of_mem_support_idealDeliveryDetectable {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : DeliverySimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : DetectableOutcome ι Out C AdvOut}
    (ho : o ∈ (idealDeliveryDetectable f C S t).support) : o.Delivered := by
  supp_cases ho [idealDeliveryDetectable, idealDelivery]
  exact ⟨fun _ _ => rfl, rfl⟩

/-- Every supported outcome of `idealIdentifiableAbort` satisfies `ValidIdAbort`. -/
theorem validIdAbort_of_mem_support_idealIdentifiableAbort {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : IdentifiableAbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : DetectableOutcome ι Out C AdvOut}
    (ho : o ∈ (idealIdentifiableAbort f C S t).support) : o.ValidIdAbort := by
  supp_cases ho [idealIdentifiableAbort] with ⟨_, -, _, -, dec, -, ho⟩
  cases dec with
  | inl q =>
    subst ho
    exact Or.inr ⟨fun _ _ => rfl, q.1.val, q.1.property, rfl⟩
  | inr a =>
    subst ho
    exact Or.inl ⟨fun _ _ => rfl, rfl⟩

/-- Every supported outcome of `idealIdentifiableAbort` satisfies `NoFalseAccusation`. -/
theorem noFalseAccusation_of_mem_support_idealIdentifiableAbort {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : IdentifiableAbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : DetectableOutcome ι Out C AdvOut}
    (ho : o ∈ (idealIdentifiableAbort f C S t).support) : o.NoFalseAccusation :=
  (validIdAbort_of_mem_support_idealIdentifiableAbort ho).noFalseAccusation

/-- Every supported outcome of `idealIdentifiableAbort` with `C = ∅` delivers all outputs. -/
theorem delivered_of_mem_support_idealIdentifiableAbort_empty {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {AdvOut : Type u}
    {S : IdentifiableAbortSimulator ι In Out ∅ AdvOut} {t : ∀ i, In i}
    {o : DetectableOutcome ι Out ∅ AdvOut}
    (ho : o ∈ (idealIdentifiableAbort f ∅ S t).support) : o.Delivered := by
  rcases validIdAbort_of_mem_support_idealIdentifiableAbort ho with hd | ⟨_, c, hc, _⟩
  · exact hd
  · exact (Finset.notMem_empty c hc).elim

/-- Every supported outcome of `idealUnanimousAbort` satisfies honest-party unanimity
(`o.IsUnanimous`). -/
theorem isUnanimous_of_mem_support_idealUnanimousAbort {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type u}
    {S : UnanimousAbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : ExecutionOutcome ι Out C AdvOut} (ho : o ∈ (idealUnanimousAbort f C S t).support) :
    o.IsUnanimous := by
  supp_cases ho [idealUnanimousAbort] with ⟨_, -, _, -, ⟨deliv, _⟩, -, rfl⟩
  by_cases hC : C.Nonempty
  · cases deliv
    · exact Or.inr fun _ _ => by simp [hC]
    · exact Or.inl fun _ _ => by simp [hC]
  · exact Or.inl fun _ _ => by simp [hC]

/-! #### New security predicates extending `MPC.Malicious` -/

/-- **Blamed Guaranteed Output Delivery (`DetectableDelivery`)** with statistical error `ε : ℝ≥0`
against coalitions of size at most `k`: every honest party receives the ideal output with
`blame = none`. -/
@[expose] def DetectableDelivery {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : DetectableFairModel.{u, v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : DeliverySimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, CloseTo (real.exec A t) (idealDeliveryDetectable f C S t) ε

/-- **Security with Identifiable Abort (`IdentifiableAbort`)** with statistical error `ε : ℝ≥0`
against coalitions of size at most `k`: the ideal adversary may learn `y_C` first and then either
deliver `y` to all honest parties (`blame = none`) or unanimously abort all honest parties while
blaming a corrupted party `cheater ∈ C`. -/
@[expose] def IdentifiableAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : DetectableFairModel.{u, v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : IdentifiableAbortSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, CloseTo (real.exec A t) (idealIdentifiableAbort f C S t) ε

/-- **Security with Unanimous Abort (`UnanimousAbort`)** with statistical error `ε : ℝ≥0` against
coalitions of size at most `k` on `MPC.Malicious.RealModel`: after learning `y_C`, either all
honest parties receive ideal outputs or all abort. -/
@[expose] def UnanimousAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : RealModel.{u, v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : UnanimousAbortSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, CloseTo (real.exec A t) (idealUnanimousAbort f C S t) ε

open Classical in
/-- Concrete game testing whether a `DetectableFairModel` execution falsely accuses an honest party
(`o.blame = some cheater` with `cheater ∉ C`). -/
@[expose] noncomputable def falseAccusationGame {ι : Type u} {In Out : ι → Type u}
    (real : DetectableFairModel.{u, v} ι In Out) {C : Finset ι} (A : real.Adv C)
    (t : ∀ i, In i) : Game :=
  (real.exec A t).map fun o => decide (¬ o.NoFalseAccusation)

/-! #### Delivery-lattice implications and failure bounds -/

/-- **Hierarchy Step 1 (`DetectableDelivery → StatisticallyDetectableFairSecure`)**. -/
theorem DetectableDelivery.toDetectableFair {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : DetectableDelivery k ε real f) :
    StatisticallyDetectableFairSecure k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨deliveryToDetectableFair S, fun t => by
    simpa [idealFairDetectable_deliveryToDetectableFair] using hS t⟩

/-- Forgetting `blame` projects `DetectableDelivery` to `StatisticallyMaliciousSecure .delivery`. -/
theorem DetectableDelivery.toDelivery {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : DetectableDelivery k ε real f) :
    StatisticallyMaliciousSecure .delivery k ε real.toRealModel f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨S, fun t => by
    simpa [DetectableFairModel.toRealModel, idealExec, map_outcome_idealDeliveryDetectable] using
      (hS t).map DetectableOutcome.outcome⟩

/-- **Hierarchy Step 2 (`StatisticallyDetectableFairSecure → IdentifiableAbort`)**. -/
theorem detectableFair_toIdentifiableAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : StatisticallyDetectableFairSecure k ε real f) :
    IdentifiableAbort k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨detectableFairToIdAbort S, fun t => by
    simpa [idealIdentifiableAbort_detectableFairToIdAbort] using hS t⟩

/-- **Hierarchy Step 3 (`IdentifiableAbort → UnanimousAbort`)**. -/
theorem IdentifiableAbort.toUnanimousAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : IdentifiableAbort k ε real f) :
    UnanimousAbort k ε real.toRealModel f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨idAbortToUnanimous S, fun t => by
    simpa [DetectableFairModel.toRealModel, map_outcome_idealIdentifiableAbort] using
      (hS t).map DetectableOutcome.outcome⟩

/-- Plain fair security implies security with unanimous abort. -/
theorem fair_toUnanimousAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : RealModel.{u, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : StatisticallyMaliciousSecure .fair k ε real f) :
    UnanimousAbort k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨fairToUnanimous S, fun t => by
    simpa [idealExec, idealUnanimousAbort_fairToUnanimous] using hS t⟩

/-- **Hierarchy Step 4 (`UnanimousAbort → StatisticallyMaliciousSecure .withAbort`)**. -/
theorem UnanimousAbort.toWithAbort {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : RealModel.{u, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : UnanimousAbort k ε real f) :
    StatisticallyMaliciousSecure .withAbort k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨unanimousToSelective S, fun t => by
    simpa [idealExec, idealWithAbort_unanimousToSelective] using hS t⟩

/-- Monotonicity of `IdentifiableAbort` in error `ε` and antitonicity in threshold `k`. -/
theorem IdentifiableAbort.mono {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k₁ k₂ : ℕ} {ε₁ ε₂ : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : IdentifiableAbort k₂ ε₁ real f) (hk : k₁ ≤ k₂)
    (hε : ε₁ ≤ ε₂) : IdentifiableAbort k₁ ε₂ real f := fun C hC A =>
  let ⟨S, hS⟩ := h C (hC.trans hk) A
  ⟨S, fun t => (hS t).mono (ENNReal.coe_le_coe.mpr hε)⟩

/-- Monotonicity of `UnanimousAbort` in error `ε` and antitonicity in threshold `k`. -/
theorem UnanimousAbort.mono {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k₁ k₂ : ℕ} {ε₁ ε₂ : ℝ≥0} {real : RealModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : UnanimousAbort k₂ ε₁ real f) (hk : k₁ ≤ k₂)
    (hε : ε₁ ≤ ε₂) : UnanimousAbort k₁ ε₂ real f := fun C hC A =>
  let ⟨S, hS⟩ := h C (hC.trans hk) A
  ⟨S, fun t => (hS t).mono (ENNReal.coe_le_coe.mpr hε)⟩

/-- **Zero-loss promotion from `.withAbort` to `UnanimousAbort`**: if a protocol satisfies
`StatisticallyMaliciousSecure .withAbort k ε` and every outcome in its real-execution support is
unanimous (`o.IsUnanimous`), then it satisfies `UnanimousAbort k ε` with the exact same error
`ε`. -/
theorem withAbort_toUnanimousAbort_of_all_isUnanimous {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0} {real : RealModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : StatisticallyMaliciousSecure .withAbort k ε real f)
    (hunanimous : ∀ {C : Finset ι}, C.card ≤ k → ∀ (A : real.Adv C) (t : ∀ i, In i)
      {o : ExecutionOutcome ι Out C (real.AdvOut A)},
      o ∈ (real.exec A t).support → o.IsUnanimous) :
    UnanimousAbort k ε real f := by
  classical
  intro C hC A
  obtain ⟨S, hS⟩ := h C hC A
  let collapse : ExecutionOutcome ι Out C (real.AdvOut A) →
      ExecutionOutcome ι Out C (real.AdvOut A) := fun o =>
    if o.Delivered then o else ⟨fun _ _ => none, o.advOut⟩
  let Su : UnanimousAbortSimulator ι In Out C (real.AdvOut A) :=
    { State := S.State
      chooseInput := S.chooseInput
      decideUnanimous := fun st yC =>
        (S.decideDelivery st yC).map fun ⟨deliv, a⟩ =>
          (decide (∀ i (hi : i ∉ C), deliv i hi = true), a) }
  refine ⟨Su, fun t => ?_⟩
  have hreal : (real.exec A t).map collapse = real.exec A t := by
    refine (PMF.map_congr_on_support _ collapse id fun o ho => ?_).trans (PMF.map_id _)
    rcases hunanimous hC A t ho with hd | ha
    · exact ite_eq_left hd
    · by_cases hd : o.Delivered
      · exact ite_eq_left hd
      · dsimp only [collapse, id]
        rw [ite_eq_right hd]
        exact ExecutionOutcome.ext (funext₂ fun i hi => (ha i hi).symm) rfl
  have hideal : (idealWithAbort f C S t).map collapse = idealUnanimousAbort f C Su t := by
    simp only [idealWithAbort, idealUnanimousAbort, Su, pmf_norm]
    peel_binds p; peel_binds y; peel_binds d
    rcases d with ⟨deliv, a⟩
    by_cases hCne : C.Nonempty
    · by_cases hall : ∀ i (hi : i ∉ C), deliv i hi = true
      · have hd : (⟨fun i hi => if C.Nonempty then (if deliv i hi then some (y i) else none)
            else some (y i), a⟩ : ExecutionOutcome ι Out C (real.AdvOut A)).Delivered :=
          fun i hi => by simp [hCne, hall i hi]
        dsimp only [collapse]
        rw [ite_eq_left hd]
        exact congrArg PMF.pure
          (ExecutionOutcome.ext (funext₂ fun i hi => by simp [hCne, hall i hi, hall]) rfl)
      · have hnd : ¬ (⟨fun i hi => if C.Nonempty then (if deliv i hi then some (y i) else none)
            else some (y i), a⟩ : ExecutionOutcome ι Out C (real.AdvOut A)).Delivered := fun hd =>
          hall fun i hi => by
            have h1 := hd i hi
            by_cases hb : deliv i hi = true <;> simp_all
        dsimp only [collapse]
        rw [ite_eq_right hnd]
        simp [hCne, hall]
    · have hd : (⟨fun i hi => if C.Nonempty then (if deliv i hi then some (y i) else none)
          else some (y i), a⟩ : ExecutionOutcome ι Out C (real.AdvOut A)).Delivered :=
        fun i hi => by simp [hCne]
      dsimp only [collapse]
      rw [ite_eq_left hd]
      simp [hCne]
  simpa only [idealExec, hreal, hideal] using (hS t).map collapse

/-- Under `IdentifiableAbort k ε`, the probability of falsely accusing an honest party is at most
`ε`. -/
theorem IdentifiableAbort.prob_falseAccusation_le {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : IdentifiableAbort k ε real f) {C : Finset ι}
    (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i) :
    Pr[real.exec A t, {o | ¬ o.NoFalseAccusation}] ≤ (ε : ℝ) := by
  obtain ⟨_, hS⟩ := h C hC A
  have hle := (hS t).toOuterMeasure_not_le_of_support fun _ =>
    noFalseAccusation_of_mem_support_idealIdentifiableAbort
  ennreal_to_real at hle
  exact hle

/-- Under `IdentifiableAbort k ε`, `Game.succProbability (falseAccusationGame real A t) ≤ ε`. -/
theorem IdentifiableAbort.succProbability_falseAccusation_le {ι : Type u} {In Out : ι → Type u}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : IdentifiableAbort k ε real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i) :
    Game.succProbability (falseAccusationGame real A t) ≤ ε := by
  classical
  obtain ⟨_, hS⟩ := h C hC A
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  simpa only [decide_eq_true_eq] using
    (hS t).toOuterMeasure_not_le_of_support fun _ =>
      noFalseAccusation_of_mem_support_idealIdentifiableAbort

/-- Under `IdentifiableAbort k ε`, any violation of `ValidIdAbort` occurs with probability at most
`ε`. -/
theorem IdentifiableAbort.prob_invalidIdAbort_le {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : IdentifiableAbort k ε real f) {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C)
    (t : ∀ i, In i) :
    Pr[real.exec A t, {o | ¬ o.ValidIdAbort}] ≤ (ε : ℝ) := by
  obtain ⟨_, hS⟩ := h C hC A
  have hle := (hS t).toOuterMeasure_not_le_of_support fun _ =>
    validIdAbort_of_mem_support_idealIdentifiableAbort
  ennreal_to_real at hle
  exact hle

/-- Under `DetectableDelivery k ε`, failure of clean delivery (`¬ o.Delivered`) occurs with
probability at most `ε`. -/
theorem DetectableDelivery.prob_not_delivered_le {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : DetectableFairModel.{u, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : DetectableDelivery k ε real f) {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C)
    (t : ∀ i, In i) :
    Pr[real.exec A t, {o | ¬ o.Delivered}] ≤ (ε : ℝ) := by
  obtain ⟨_, hS⟩ := h C hC A
  have hle := (hS t).toOuterMeasure_not_le_of_support fun _ =>
    delivered_of_mem_support_idealDeliveryDetectable
  ennreal_to_real at hle
  exact hle

end IdealModels

/-! ### 3. Public-Transcript Blame Audit Layer (Zero Coalition Oracle) -/

/-- A malicious MPC execution model emitting an explicit public broadcast transcript `Transcript`
visible to all parties (and independent of coalition `C` and adversary `A`), together with a public
abort predicate `aborted : Transcript → Bool` consistent with unanimous delivery/abort on every
supported execution outcome. -/
structure TranscriptRealModel (ι : Type) (In Out : ι → Type) where
  /-- Public broadcast transcript visible to every party and any public blame verifier. -/
  Transcript : Type
  /-- Public abort indicator computed solely from the broadcast transcript. -/
  aborted : Transcript → Bool
  /-- Adversary type indexed by corrupted coalition `C`. -/
  Adv : Finset ι → Type v
  /-- Baseline execution for every coalition, including the all-honest case. -/
  baseline : ∀ C, Adv C
  /-- Adversary auxiliary output type (before appending the public transcript). -/
  AdvOut : {C : Finset ι} → Adv C → Type
  /-- Real execution emitting both the party/adversary outcome and the public transcript. -/
  exec : {C : Finset ι} → (A : Adv C) → (∀ i, In i) →
    PMF (ExecutionOutcome ι Out C (AdvOut A) × Transcript)
  /-- On every supported run, `aborted tr = false` implies unanimous honest delivery (`o.Delivered`)
  and `aborted tr = true` implies unanimous honest abort (`o.Aborted`). -/
  aborted_iff_honest : ∀ {C : Finset ι} (A : Adv C) (t : ∀ i, In i) {o tr},
    (o, tr) ∈ (exec A t).support →
    (aborted tr = false → o.Delivered) ∧ (aborted tr = true → o.Aborted)

namespace TranscriptRealModel

variable {ι : Type} {In Out : ι → Type}

/-- Project a `TranscriptRealModel` to a `RealModel` whose adversary output includes `some tr`
whenever the corrupted coalition `C` is nonempty (and `none` when `C = ∅`). -/
@[expose] noncomputable def toPublicRealModel (model : TranscriptRealModel.{v} ι In Out) :
    RealModel.{0, v} ι In Out where
  Adv := model.Adv
  baseline := model.baseline
  AdvOut A := model.AdvOut A × Option model.Transcript
  exec {C} A t :=
    (model.exec A t).map fun ⟨o, tr⟩ =>
      ⟨o.honestOut, (o.advOut, if C.Nonempty then some tr else none)⟩

end TranscriptRealModel

/-- **Public-transcript blame-audit layer** attached to a `TranscriptRealModel`: its sole field
`audit : model.Transcript → PMF (Option ι)` reads *only* the public broadcast transcript — taking
zero coalition `C`, zero adversary `A`, and zero adversary output parameters. -/
structure PublicBlameAuditLayer {ι : Type} {In Out : ι → Type}
    (model : TranscriptRealModel.{v} ι In Out) where
  /-- Purely public blame verification procedure invoked when `model.aborted tr = true`. -/
  audit : model.Transcript → PMF (Option ι)

namespace PublicBlameAuditLayer

variable {ι : Type} {In Out : ι → Type} {model : TranscriptRealModel.{v} ι In Out}

/-- Real-transcript soundness of a `PublicBlameAuditLayer` at threshold `k` with error
`ε_audit : ℝ≥0`: for every coalition `C` with `C.card ≤ k`, every adversary `A`, and every input
profile `t`, the probability under `model.exec A t` that the transcript aborts without
`layer.audit tr` identifying a corrupted party `c ∈ C` is at most `ε_audit`. -/
@[expose] def Sound (layer : PublicBlameAuditLayer model) (k : ℕ) (ε_audit : ℝ≥0) : Prop :=
  ∀ {C : Finset ι}, C.card ≤ k → ∀ (A : model.Adv C) (t : ∀ i, In i),
    Pr[(model.exec A t).bind fun ⟨_, tr⟩ =>
        if model.aborted tr then (layer.audit tr).map fun b => (true, b)
        else PMF.pure (false, none),
      {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c}] ≤ (ε_audit : ℝ)

/-- Upgrade `model` into a `DetectableFairModel` purely by post-processing the public transcript
`tr`: if `model.aborted tr = true`, attach `blame ← layer.audit tr`; otherwise attach
`blame = none`. -/
@[expose] noncomputable def upgrade (layer : PublicBlameAuditLayer model) :
    DetectableFairModel.{0, v} ι In Out where
  Adv := model.Adv
  baseline := model.baseline
  AdvOut A := model.AdvOut A × Option model.Transcript
  exec {C} A t :=
    (model.exec A t).bind fun ⟨o, tr⟩ =>
      let o' : ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript) :=
        ⟨o.honestOut, (o.advOut, if C.Nonempty then some tr else none)⟩
      if model.aborted tr then
        (layer.audit tr).map fun b => ⟨o', b⟩
      else
        PMF.pure ⟨o', none⟩

/-- Forgetting blame from `layer.upgrade` recovers `model.toPublicRealModel`. -/
theorem upgrade_toRealModel (layer : PublicBlameAuditLayer model) :
    layer.upgrade.toRealModel = model.toPublicRealModel := by
  unfold DetectableFairModel.toRealModel upgrade TranscriptRealModel.toPublicRealModel
  congr 1
  funext C A t
  simp only [pmf_norm]
  refine (congrArg (PMF.bind _) (funext fun ⟨o, tr⟩ => ?_)).trans (PMF.bind_pure_comp _ _)
  by_cases hab : model.aborted tr = true
  · simp only [ite_eq_left hab, pmf_norm]
    exact PMF.map_const _ _
  · simp [hab]

private noncomputable def clampBlame [DecidableEq ι] {C : Finset ι} (hCne : C.Nonempty)
    (b : Option ι) : C :=
  match b with
  | some c => if hc : c ∈ C then ⟨c, hc⟩ else ⟨hCne.choose, hCne.choose_spec⟩
  | none => ⟨hCne.choose, hCne.choose_spec⟩

open Classical in
private noncomputable def effectiveAborted (model : TranscriptRealModel.{v} ι In Out)
    (C : Finset ι) (honestDelivered : Bool) (trOpt : Option model.Transcript) : Bool :=
  if ∃ i : ι, i ∉ C then !honestDelivered
  else match trOpt with | some tr => model.aborted tr | none => false

private noncomputable def auditOrDeliver [DecidableEq ι] (layer : PublicBlameAuditLayer model)
    {C : Finset ι} (isAborted : Bool) (trOpt : Option model.Transcript) : PMF (Option C) :=
  if hCne : C.Nonempty then
    if isAborted then
      match trOpt with
      | some tr => (layer.audit tr).map fun b => some (clampBlame hCne b)
      | none => PMF.pure (some ⟨hCne.choose, hCne.choose_spec⟩)
    else PMF.pure none
  else PMF.pure none

open Classical in
private noncomputable def attachClamped [DecidableEq ι] (layer : PublicBlameAuditLayer model)
    {C : Finset ι} (A : model.Adv C)
    (o' : ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)) :
    PMF (DetectableOutcome ι Out C (model.AdvOut A × Option model.Transcript)) :=
  (layer.auditOrDeliver (C := C)
      (effectiveAborted model C (decide o'.Delivered) o'.advOut.2) o'.advOut.2).map fun bl =>
    ⟨o', bl.map Subtype.val⟩

private noncomputable def clampedDecDist [DecidableEq ι] (layer : PublicBlameAuditLayer model)
    {C : Finset ι} (A : model.Adv C) (deliv : Bool)
    (a' : model.AdvOut A × Option model.Transcript) :
    PMF (Sum (C × (model.AdvOut A × Option model.Transcript))
      (model.AdvOut A × Option model.Transcript)) :=
  (layer.auditOrDeliver (C := C) (effectiveAborted model C deliv a'.2) a'.2).map fun bl =>
    match bl with
    | some c => .inl (c, a')
    | none => .inr a'

open Classical in
private theorem effectiveAborted_of_mem_support {C : Finset ι}
    {A : model.Adv C} {t : ∀ i, In i} {o : ExecutionOutcome ι Out C (model.AdvOut A)}
    {tr : model.Transcript} (hmem : (o, tr) ∈ (model.exec A t).support) :
    effectiveAborted model C (decide (⟨o.honestOut, (o.advOut, some tr)⟩ :
      ExecutionOutcome ι Out C _).Delivered) (some tr) = model.aborted tr := by
  have hcons := model.aborted_iff_honest A t hmem
  unfold effectiveAborted
  split_ifs with hH
  · cases hab : model.aborted tr
    · simp only [Bool.not_eq_false']
      exact decide_eq_true (hcons.1 hab)
    · obtain ⟨i₀, hi₀⟩ := hH
      have hnd : ¬ (⟨o.honestOut, (o.advOut, some tr)⟩ :
          ExecutionOutcome ι Out C _).Delivered := fun hd => by
        simpa [hcons.2 hab i₀ hi₀] using hd i₀ hi₀
      simp [hnd]
  · rfl

private theorem upgrade_close_to_clamped [DecidableEq ι] {k : ℕ} {ε_audit : ℝ≥0}
    (layer : PublicBlameAuditLayer model) (haudit : layer.Sound k ε_audit)
    {C : Finset ι} (hC : C.card ≤ k) (A : model.Adv C) (t : ∀ i, In i) :
    CloseTo (α := DetectableOutcome ι Out C (model.AdvOut A × Option model.Transcript))
      (layer.upgrade.exec A t)
      ((model.toPublicRealModel.exec A t).bind (layer.attachClamped A)) ε_audit := by
  classical
  have haud_enn : ((model.exec A t).bind fun ⟨_, tr⟩ =>
      if model.aborted tr then (layer.audit tr).map fun b => (true, b)
      else PMF.pure (false, none)).toOuterMeasure
        {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c} ≤ (ε_audit : ENNReal) := by
    have h := haudit hC A t
    ennreal_to_real
    exact h
  intro E
  change Set (DetectableOutcome ι Out C (model.AdvOut A × Option model.Transcript)) at E
  simp only [upgrade, TranscriptRealModel.toPublicRealModel, PMF.bind_map,
    PMF.toOuterMeasure_bind_apply] at haud_enn ⊢
  refine (tsum_le_tsum fun ⟨o, tr⟩ => ?_).trans
    ((tsum_add ..).le.trans (add_le_add le_rfl haud_enn))
  by_cases hmem : (o, tr) ∈ (model.exec A t).support
  · rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases hab : model.aborted tr = true
    · have hbad : ((layer.audit tr).map fun b => (true, b)).toOuterMeasure
          {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c} =
          (layer.audit tr).toOuterMeasure {b | ¬ ∃ c ∈ C, b = some c} := by
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
        ext b
        simp
      simp only [hab, ↓reduceIte, hbad]
      by_cases hCne : C.Nonempty
      · have heff := (effectiveAborted_of_mem_support hmem).trans hab
        simp only [hCne, ↓reduceIte, attachClamped, heff, auditOrDeliver, dite_true, pmf_norm]
        exact CloseTo.map_of_bad (layer.audit tr) {b | ¬ ∃ c ∈ C, b = some c} _ _
          (fun b _ hok => by
            obtain ⟨c, hc, rfl⟩ := not_not.mp hok
            simp [clampBlame, hc]) E
      · have huniv : (layer.audit tr).toOuterMeasure {b | ¬ ∃ c ∈ C, b = some c} = 1 := by
          rw [show ({b | ¬ ∃ c ∈ C, b = some c} : Set (Option ι)) = Set.univ from
            Set.eq_univ_iff_forall.mpr fun _ ⟨c, hc, _⟩ => hCne ⟨c, hc⟩, PMF.toOuterMeasure_apply]
          simp
        rw [huniv]
        exact (PMF.toOuterMeasure_le_one _ E).trans le_add_self
    · have hfab : model.aborted tr = false := Bool.eq_false_iff.mpr hab
      simp only [hab, Bool.false_eq_true, ↓reduceIte]
      by_cases hCne : C.Nonempty
      · have heff := (effectiveAborted_of_mem_support hmem).trans hfab
        simp only [hCne, ↓reduceIte, attachClamped, heff, auditOrDeliver, dite_true,
          Bool.false_eq_true, pmf_norm, Option.map_none, le_self_add]
      · simp only [hCne, ↓reduceIte, attachClamped, auditOrDeliver, dite_false, pmf_norm,
          Option.map_none, le_self_add]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]

/-- **Public-Transcript Blame Upgrade Theorem**: composing any `TranscriptRealModel` whose public
projection achieves `UnanimousAbort k ε_base` with a purely public `PublicBlameAuditLayer`
(`audit : model.Transcript → PMF (Option ι)`, zero coalition/adversary oracle!) that is
`Sound k ε_audit` on real transcripts yields `IdentifiableAbort k (ε_base + ε_audit)` with exact
additive error `ε_base + ε_audit : ℝ≥0`. -/
theorem upgrade_identifiableAbort [DecidableEq ι]
    {k : ℕ} {ε_base ε_audit : ℝ≥0} {f : OptFunctionality ι In Out}
    (layer : PublicBlameAuditLayer model)
    (hbase : UnanimousAbort k ε_base model.toPublicRealModel f)
    (haudit : layer.Sound k ε_audit) :
    IdentifiableAbort k (ε_base + ε_audit) layer.upgrade f := by
  classical
  intro C hC A
  change model.Adv C at A
  obtain ⟨Sb, hSb⟩ := hbase C hC A
  let S_id : IdentifiableAbortSimulator ι In Out C (model.AdvOut A × Option model.Transcript) :=
    { State := Sb.State, chooseInput := Sb.chooseInput
      decideOutcome := fun st yC =>
        (Sb.decideUnanimous st yC).bind fun ⟨deliv, a'⟩ => layer.clampedDecDist A deliv a' }
  refine ⟨S_id, fun t => ?_⟩
  have hEq : (idealUnanimousAbort f C Sb t).bind (layer.attachClamped A) =
      idealIdentifiableAbort f C S_id t := by
    simp only [idealUnanimousAbort, idealIdentifiableAbort, S_id, pmf_norm]
    peel_binds p; peel_binds y; peel_binds d
    rcases d with ⟨deliv, a'⟩
    simp only [attachClamped, clampedDecDist, pmf_norm]
    by_cases hCne : C.Nonempty
    · by_cases hH : ∃ i : ι, i ∉ C
      · cases deliv
        · obtain ⟨i₀, hi₀⟩ := hH
          simp only [hCne, ↓reduceIte, effectiveAborted, show ∃ i : ι, i ∉ C from ⟨i₀, hi₀⟩,
            Bool.false_eq_true, auditOrDeliver, dite_true, Bool.not_false]
          split_ifs with hD
          · cases a'.2 <;> (simp only [pmf_norm, Option.map_some]; rfl)
          · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hD
            exact absurd (hD i₀ hi₀) (by simp)
        · simp only [hCne, ↓reduceIte, effectiveAborted, hH, auditOrDeliver, dite_true,
            Bool.not_true, Bool.false_eq_true, pmf_norm]
          split_ifs with hD
          · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hD
            exact absurd (fun _ _ => rfl) hD
          · simp only [pmf_norm, Option.map_none]; rfl
      · simp only [effectiveAborted, hH, ↓reduceIte]
        refine congrArg (PMF.map · _) (funext fun bl => ?_)
        cases bl <;> exact DetectableOutcome.ext
          (ExecutionOutcome.ext (funext₂ fun i hi => (hH ⟨i, hi⟩).elim) rfl) rfl
    · simp only [auditOrDeliver, dite_eq_right hCne, ite_eq_right hCne, pmf_norm]; rfl
  rw [ENNReal.coe_add, add_comm]
  exact (upgrade_close_to_clamped layer haudit hC A t).trans
    (hEq ▸ (hSb t).bind_left (layer.attachClamped A))

end PublicBlameAuditLayer

/-! ### 4. Strict Reverse Separations (All Four Arrows Irreversible) -/

section Separations

/-- Deterministic 2-party XOR functionality mapping `none` (`⊥`) to `false`. -/
@[expose] noncomputable def twoPartyXorFunc :
    OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun x _ => Bool.xor ((x 0).getD false) ((x 1).getD false)

/-- Explicit 2-party model separating `StatisticallyDetectableFairSecure` (and `.fair`) from
`DetectableDelivery` (and `.delivery`): any nonempty coalition `C` may abort before evaluation
while blaming its minimum member. -/
@[expose] noncomputable def earlyAbortModel :
    DetectableFairModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := PUnit.unit
  AdvOut _ := PUnit
  exec {C} _ t :=
    if hC : C.Nonempty then
      PMF.pure ⟨⟨fun _ _ => none, ()⟩, some (C.min' hC)⟩
    else
      PMF.pure ⟨⟨fun _ _ => some (Bool.xor (t 0) (t 1)), ()⟩, none⟩

/-- **Separation 1 (`Fairness ↛ Delivery`)**: `earlyAbortModel` satisfies exact (`0`-error)
`StatisticallyDetectableFairSecure 1 0` (hence `StatisticallyMaliciousSecure .fair 1 0` on
`.toRealModel`), yet fails `StatisticallyMaliciousSecure .delivery 1 ε` (and
`DetectableDelivery 1 ε`) for every `ε < 1`. -/
theorem exists_detectableFair_not_delivery :
    StatisticallyDetectableFairSecure 1 (0 : ℝ≥0) earlyAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 →
        ¬ StatisticallyMaliciousSecure .delivery 1 ε earlyAbortModel.toRealModel twoPartyXorFunc ∧
        ¬ DetectableDelivery 1 ε earlyAbortModel twoPartyXorFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε => ?_⟩
  · by_cases hC : C.Nonempty
    · refine ⟨{
        AbortState := PUnit, DeliverState := PEmpty
        chooseAction := fun _ => PMF.pure (.inl (⟨C.min' hC, C.min'_mem hC⟩, ()))
        finishAbort := fun _ => PMF.pure (), finishDeliver := PEmpty.elim }, fun t => ?_⟩
      simp [earlyAbortModel, hC, idealFairDetectable, pmf_norm]
    · refine ⟨{
        AbortState := PEmpty, DeliverState := PUnit
        chooseAction := fun tC => PMF.pure (.inr (fun i => some (tC i), ()))
        finishAbort := PEmpty.elim, finishDeliver := fun _ _ => PMF.pure () }, fun t => ?_⟩
      simp [earlyAbortModel, hC, idealFairDetectable, twoPartyXorFunc,
        OptFunctionality.ofDeterministic, pmf_norm]
  · have hnotDel : ¬ StatisticallyMaliciousSecure .delivery 1 ε earlyAbortModel.toRealModel
        twoPartyXorFunc := by
      intro hdel
      let A0 : earlyAbortModel.toRealModel.Adv {0} := PUnit.unit
      have hbound := hdel.prob_not_delivered_le (C := {0}) (by simp) A0 (fun _ => false)
      let o0 : ExecutionOutcome (Fin 2) (fun _ => Bool) {0}
          (earlyAbortModel.toRealModel.AdvOut A0) := ⟨fun _ _ => none, PUnit.unit⟩
      have hnot : ¬ o0.Delivered := fun hd => by simpa [o0] using hd 1 (by decide)
      have hone : (earlyAbortModel.toRealModel.exec A0 (fun _ => false)).toOuterMeasure
          {o | ¬ o.Delivered} = 1 := by
        have hexec : earlyAbortModel.toRealModel.exec A0 (fun _ => false) = PMF.pure o0 := by
          simp [earlyAbortModel, DetectableFairModel.toRealModel, A0, o0]
        rw [hexec, PMF.toOuterMeasure_pure_apply]
        simp [hnot]
      rw [hone] at hbound
      exact not_lt_of_ge (ENNReal.coe_le_coe.mp (by simpa using hbound)) hε
    exact ⟨hnotDel, fun hd => hnotDel hd.toDelivery⟩

/-- Explicit 2-party model separating `IdentifiableAbort` from fairness: when `C.Nonempty`, the
adversary learns `t 0 ^^ t 1`, outputs it as `advOut`, and aborts while blaming `C.min'`. -/
@[expose] noncomputable def learnThenAbortModel :
    DetectableFairModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := PUnit.unit
  AdvOut _ := Bool
  exec {C} _ t :=
    if hC : C.Nonempty then
      PMF.pure ⟨⟨fun _ _ => none, Bool.xor (t 0) (t 1)⟩, some (C.min' hC)⟩
    else
      PMF.pure ⟨⟨fun _ _ => some (Bool.xor (t 0) (t 1)), false⟩, none⟩

private theorem idealFair_abort_event_indep_honest
    (S : FairSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool)
    (t₀ t₁ : Fin 2 → Bool) (h0 : t₀ 0 = t₁ 0) :
    (idealFair twoPartyXorFunc {0} S t₀).toOuterMeasure
        {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true} =
      (idealFair twoPartyXorFunc {0} S t₁).toOuterMeasure
        {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true} := by
  have hrestrict : (fun i : ({0} : Finset (Fin 2)) => t₀ i.val) =
      fun i : ({0} : Finset (Fin 2)) => t₁ i.val := by
    funext ⟨i, hi⟩; simpa [Finset.mem_singleton.mp hi] using h0
  rw [idealFair, idealFair, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, hrestrict]
  refine tsum_congr fun act => ?_
  cases act with
  | inl sa => rfl
  | inr p =>
    have hzero (t : Fin 2 → Bool) :
        ((twoPartyXorFunc (patchOptInput {0} t p.1)).bind fun y =>
          (S.finishDeliver p.2 fun i => y i.val).map fun a =>
            ({ honestOut := fun i _ => some (y i), advOut := a } :
              ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool)).toOuterMeasure
            {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true} = 0 :=
      PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
        supp_cases ho; simp at hmem
    rw [hzero t₀, hzero t₁]

/-- **Separation 2 (`IdentifiableAbort ↛ Fairness`)**: `learnThenAbortModel` satisfies exact
(`0`-error) `IdentifiableAbort 1 0`, yet fails both `StatisticallyMaliciousSecure .fair 1 ε` and
`StatisticallyDetectableFairSecure 1 ε` for every `ε < 1 / 2`. -/
theorem exists_identifiableAbort_not_fair :
    IdentifiableAbort 1 0 learnThenAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 / 2 →
        ¬ StatisticallyMaliciousSecure .fair 1 ε learnThenAbortModel.toRealModel twoPartyXorFunc ∧
        ¬ StatisticallyDetectableFairSecure 1 ε learnThenAbortModel twoPartyXorFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε => ?_⟩
  · refine ⟨{
      State := PUnit, chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
      decideOutcome := fun _ yC =>
        if hC : C.Nonempty then
          PMF.pure (.inl (⟨C.min' hC, C.min'_mem hC⟩, yC ⟨C.min' hC, C.min'_mem hC⟩))
        else PMF.pure (.inr false) }, fun t => ?_⟩
    by_cases hC : C.Nonempty <;>
      simp [learnThenAbortModel, hC, idealIdentifiableAbort, twoPartyXorFunc,
        OptFunctionality.ofDeterministic, pmf_norm]
  · have hplain : ¬ StatisticallyMaliciousSecure .fair 1 ε learnThenAbortModel.toRealModel
        twoPartyXorFunc := by
      intro hfair
      let A0 : learnThenAbortModel.toRealModel.Adv {0} := PUnit.unit
      obtain ⟨S, hS⟩ := hfair {0} (by simp) A0
      let t (b : Bool) : Fin 2 → Bool := fun i => if i = 0 then false else b
      let E : Set (ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) :=
        {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true}
      have hreal (b : Bool) : (learnThenAbortModel.toRealModel.exec A0 (t b)).toOuterMeasure E =
          if b then 1 else 0 := by
        let oB : ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool := ⟨fun _ _ => none, b⟩
        have hto : (PMF.pure oB).toOuterMeasure E = if b then 1 else 0 := by
          rw [PMF.toOuterMeasure_pure_apply]; cases b <;> simp [E, oB]
        have hexec : (learnThenAbortModel.toRealModel.exec A0 (t b) :
            PMF (ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool)) = PMF.pure oB := by
          simp [learnThenAbortModel, DetectableFairModel.toRealModel, A0, t, oB]
        exact (congrArg (fun p => p.toOuterMeasure E) hexec).trans hto
      have hsum : (1 : ENNReal) ≤ (ε : ENNReal) + ε := by
        have h1 : (1 : ENNReal) ≤
            (idealFair twoPartyXorFunc {0} S (t false)).toOuterMeasure E + ε := by
          have heq : (idealFair twoPartyXorFunc {0} S (t true)).toOuterMeasure E =
              (idealFair twoPartyXorFunc {0} S (t false)).toOuterMeasure E :=
            idealFair_abort_event_indep_honest S (t true) (t false) rfl
          rw [← heq]
          simpa [idealExec, hreal true] using hS (t true) E
        exact h1.trans (add_le_add
          (by simpa [idealExec, hreal false] using (hS (t false)).symm E) le_rfl)
      ennreal_to_real at hsum
      linarith
    exact ⟨hplain, fun hf => hplain hf.toFairSecure⟩

/-- Explicit 2-party model separating unanimous abort from identifiable abort: on abort with
`C = {0}`, falsely blames honest party `1`. -/
@[expose] noncomputable def falseBlameAbortModel :
    DetectableFairModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := PUnit.unit
  AdvOut _ := PUnit
  exec {C} _ t :=
    if C.Nonempty then
      PMF.pure ⟨⟨fun _ _ => none, ()⟩, some 1⟩
    else
      PMF.pure ⟨⟨fun _ _ => some (Bool.xor (t 0) (t 1)), ()⟩, none⟩

/-- **Separation 3 (`UnanimousAbort ↛ IdentifiableAbort`)**: `falseBlameAbortModel.toRealModel`
satisfies exact `UnanimousAbort 1 0`, yet `falseBlameAbortModel` achieves
`Game.succProbability (falseAccusationGame ...) = 1` and fails `IdentifiableAbort 1 ε` for every
`ε < 1`. -/
theorem exists_unanimousAbort_not_identifiableAbort :
    UnanimousAbort 1 0 falseBlameAbortModel.toRealModel twoPartyXorFunc ∧
      Game.succProbability (falseAccusationGame falseBlameAbortModel (C := {0}) ()
          (fun _ => false)) = 1 ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ IdentifiableAbort 1 ε falseBlameAbortModel twoPartyXorFunc := by
  have hone : Game.succProbability (falseAccusationGame falseBlameAbortModel (C := {0}) ()
      (fun _ => false)) = 1 := by
    have hfalse : ¬ (⟨⟨fun _ _ => none, ()⟩, some (1 : Fin 2)⟩ :
        DetectableOutcome (Fin 2) (fun _ => Bool) {0} PUnit).NoFalseAccusation := fun h => by
      simpa using h 1 rfl
    simp [falseAccusationGame, falseBlameAbortModel, hfalse, Game.succProbability]
  refine ⟨fun C _ _ => ?_, hone, fun ε hε hid => ?_⟩
  · refine ⟨{
      State := PUnit, chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
      decideUnanimous := fun _ _ => PMF.pure (false, ()) }, fun t => ?_⟩
    by_cases hC : C.Nonempty <;>
      simp [falseBlameAbortModel, DetectableFairModel.toRealModel, idealUnanimousAbort,
        twoPartyXorFunc, OptFunctionality.ofDeterministic, hC, pmf_norm]
  · have hbound := hid.succProbability_falseAccusation_le (C := {0}) (by simp) () (fun _ => false)
    rw [hone] at hbound
    exact not_lt_of_ge hbound hε

/-- Deterministic 3-party constant-`true` functionality. -/
@[expose] noncomputable def threePartyConstFunc :
    OptFunctionality (Fin 3) (fun _ => Unit) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun _ _ => true

/-- Explicit 3-party model separating selective abort from unanimous abort: when `C = {0}`,
party `1` receives `some true` while party `2` receives `none`. -/
@[expose] noncomputable def selectiveSplitModel :
    RealModel.{0, 0} (Fin 3) (fun _ => Unit) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := PUnit.unit
  AdvOut _ := PUnit
  exec {C} _ _ :=
    if C.Nonempty then
      PMF.pure ⟨fun i _ => if i = 1 then some true else none, ()⟩
    else
      PMF.pure ⟨fun _ _ => some true, ()⟩

/-- **Separation 4 (`WithAbort ↛ UnanimousAbort`)**: `selectiveSplitModel` satisfies exact
`StatisticallyMaliciousSecure .withAbort 1 0`, yet fails `UnanimousAbort 1 ε` for every `ε < 1`. -/
theorem exists_withAbort_not_unanimousAbort :
    StatisticallyMaliciousSecure .withAbort 1 (0 : ℝ≥0) selectiveSplitModel threePartyConstFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ UnanimousAbort 1 ε selectiveSplitModel threePartyConstFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε hun => ?_⟩
  · refine ⟨{
      State := PUnit, chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
      decideDelivery := fun _ _ => PMF.pure (fun i _ => decide (i = 1), ()) }, fun t => ?_⟩
    by_cases hC : C.Nonempty <;>
      simp [selectiveSplitModel, idealExec, idealWithAbort, threePartyConstFunc,
        OptFunctionality.ofDeterministic, hC, pmf_norm]
  · let A0 : selectiveSplitModel.Adv {0} := PUnit.unit
    obtain ⟨S, hS⟩ := hun {0} (by simp) A0
    have hbound := (hS (fun _ => ())).toOuterMeasure_not_le_of_support
      (P := ExecutionOutcome.IsUnanimous) fun _ ho =>
        isUnanimous_of_mem_support_idealUnanimousAbort ho
    let o0 : ExecutionOutcome (Fin 3) (fun _ => Bool) {0} (selectiveSplitModel.AdvOut A0) :=
      ⟨fun i _ => if i = (1 : Fin 3) then some true else none, PUnit.unit⟩
    have hnotUnanimous : ¬ o0.IsUnanimous := by
      rintro (hd | ha)
      · simpa [o0] using hd 2 (by decide)
      · simpa [o0] using ha 1 (by decide)
    have hone : (selectiveSplitModel.exec A0 (fun _ => ())).toOuterMeasure
        {o | ¬ o.IsUnanimous} = 1 := by
      have hexec : selectiveSplitModel.exec A0 (fun _ => ()) = PMF.pure o0 := by
        simp [selectiveSplitModel, A0, o0]
      rw [hexec, PMF.toOuterMeasure_pure_apply]
      simp [hnotUnanimous]
    rw [hone] at hbound
    exact not_lt_of_ge (ENNReal.coe_le_coe.mp (by simpa using hbound)) hε

end Separations

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
