/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatch

/-!
# Ideal `n`-party single-dealer Verifiable Secret Sharing functionality `fvss`

This module defines the `n`-party single-dealer ideal verifiable secret sharing (VSS) functionality
`fvss` (`Cslib.Crypto.Protocols.UC.fvss`), a construction of this library for the call-bounded
static-corruption pull-based UC execution model (`#6043`, `#8377`, `#10521`;
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, after `[Canetti2020]`; no cited paper's VSS
functionality figure is transcribed verbatim), together with its zero-call-budget, deal-consistency,
agreement, binding, honest-dealer validity, and deal-phase privacy theorems.

## Ideal functionality box (`fvss n dealer S L leak`)

```text
+------------------------------------------------------------------------------+
| Functionality F_vss(n, dealer, S, L, leak)  [static corrupt set C : Finset]  |
+------------------------------------------------------------------------------+
| State: corrupt := C, submitted := none, dealOutcome := none,                 |
|        honestOpen := false, openReqs := ∅, dealtDelivered := ∅,              |
|        openDelivered := ∅                                                    |
|                                                                              |
| 1. Deal submission (party i -> F_vss: .deal s):                              |
|    If i = dealer and submitted = none and dealOutcome = none:                |
|      record submitted := some s.                                             |
|                                                                              |
| 2. Deal latch & leakage (adversary Adv -> F_vss):                            |
|    * .poll: returns status(leak <$> submitted, dealtStatus, openedSecret,    |
|             openReqs, dealtDelivered, openDelivered), where openedSecret is  |
|             revealed ONLY once honestOpen = true.                            |
|    * .finalizeDeal: if dealer ∉ C, submitted = some s, dealOutcome = none:   |
|        latch dealOutcome := some (some s).  (No-op while submitted = none.)  |
|    * .corruptDeal v?: if dealer ∈ C and dealOutcome = none:                  |
|        latch dealOutcome := some v?  (some s' = commit s', none = abort).    |
|    * .deliverDeal i: if dealOutcome ≠ none, add i to dealtDelivered.         |
|      Party i polling (.poll) now receives .dealt (if some s') or .aborted.   |
|                                                                              |
| 3. Reconstruction / Open (party i -> .openReq; Adv -> .deliverOpen i):       |
|    * .openReq from party i: if dealOutcome = some (some _) and               |
|      i ∈ dealtDelivered, add i to openReqs; if i ∉ C, set honestOpen := true.|
|    * .deliverOpen i: if dealOutcome = some (some _), honestOpen = true,      |
|      i ∈ dealtDelivered, and i ∈ openReqs, add i to openDelivered.           |
|      Party i polling (.poll) now receives .reconstructed v.                  |
+------------------------------------------------------------------------------+
```

## Leakage parameter (`fvssHiding` vs. `fvssCommitted`)

`fvss` is parameterized by an explicit deal-phase leakage map `leak : S → L`:

* `fvssHiding n dealer S` sets `L = Unit` and `leak := fun _ => ()`: the zero-leakage ideal VSS
  functionality (the deal phase reveals nothing about an honest dealer's secret `s`, motivated by
  hiding commitment schemes such as `[Pedersen1991]`; note that Pedersen-style VSS binds only
  computationally and therefore cannot realize `fvssHiding` against unbounded adversaries —
  computational realizations are tracked under `#5293`).
* `fvssCommitted n dealer S G g` sets `L = G` and `leak := fun s => s • g`: the group-committed
  ideal VSS functionality intended as the target of the companion Feldman VSS realization in the
  `(fsmt, fbc)`-hybrid model (`#8377`; algebraic Feldman share verification lives in
  `CslibFrontier/Crypto/Protocols/SecretSharing/Shamir/Feldman.lean`), which publishes `C_0 = s • g`
  during dealing and leaks nothing beyond `s • g` before reconstruction. When `· • g` is injective,
  `s • g` determines `s` information-theoretically, so statistical UC realization of `fvssCommitted`
  expresses simulation, commitment, and binding rather than information-theoretic secrecy.

## Model-specific mechanics (pull vs. push and threshold differences)

Because `CslibFrontier/Crypto/Protocols/UC/Execution.lean` is pull-based and statically corrupted,
`fvss` is a safety specification with six explicit library conventions (`#6043`, `#8377`, `#10521`):

1. **Pull-only polling, adversary-scheduled delivery, and safety-only scope:** parties retrieve
   outputs via `.poll` (`VSSState.partyView`) rather than receiving pushed messages, and the
   adversary schedules `.finalizeDeal`, `.deliverDeal`, and `.deliverOpen` via backdoor queries.
   `fvss` enforces neither liveness nor dealer-independent reconstruction; realizing protocols
   supply separate completeness witnesses (including reconstruction after a corrupted dealer stops
   cooperating).
2. **No threshold parameter:** `fvss` has no threshold `t`; any corruption-size bound `C.card ≤ t`
   is carried as a hypothesis of the realizing protocol's UC realization theorem.
3. **Static corruption, honest-dealer non-preemption, and corrupt-dealer `.deal`:** `corrupt := C`
   is fixed at `init`. Calling `.finalizeDeal` before an honest dealer submits `.deal s` is a
   no-op, so the adversary cannot pre-empt an honest dealer to force `.aborted`. A corrupted
   dealer's `.deal m` is recorded in `submitted` (and visible as `submittedLeak`) while
   `dealOutcome = none`, but has no effect on `dealOutcome`, which is fixed solely by
   `.corruptDeal`.
4. **First-write latches, receipt-before-open, and per-requester output:** `submitted` and
   `dealOutcome` are write-once; `.openReq` is ignored until `i ∈ dealtDelivered` (once
   `.deliverDeal i` has fired, regardless of whether party `i` has polled yet) with a non-aborting
   `dealOutcome`; and `.deliverOpen i` requires `i ∈ dealtDelivered ∧ i ∈ openReqs ∧ honestOpen =
   true`, so only parties that requested reconstruction can receive `.reconstructed v`.
5. **Honest-open gate (`honestOpen`):** when **exactly `t`** parties are corrupted in a
   threshold-`t` scheme, the first honest party revealing its share during reconstruction combines
   with the `t` corrupt shares to determine the secret immediately. `fvss` conservatively unlocks
   `openedSecret` (and `.deliverOpen`) as soon as any single honest party `i ∉ C` invokes
   `.openReq` after `.deliverDeal i` (promising less deal-to-open privacy than a threshold-counting
   functionality when `C.card < t`), while keeping `openedSecret = none` against corrupt-only
   `.openReq` queries.
6. **Call-bounded execution model:** `fvss_polyBounded` bounds oracle calls per activation (`0`)
   in the statistical call-bounded UC layer (`#6043`); wire encodings and strict-PPT certificates
   are out of scope here and left to future computational-layer work (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VSSInput`, `Cslib.Crypto.Protocols.UC.VSSOutput`,
  `Cslib.Crypto.Protocols.UC.VSSBackQ`, `Cslib.Crypto.Protocols.UC.VSSStatus`,
  `Cslib.Crypto.Protocols.UC.VSSBackR`, `Cslib.Crypto.Protocols.UC.VSSState`: ports and state of
  `fvss`, with pure transitions `VSSState.partyView`, `VSSState.status`, `VSSState.onInput`, and
  `VSSState.onBackdoor`.
* `Cslib.Crypto.Protocols.UC.fvss`, `Cslib.Crypto.Protocols.UC.fvssHiding`,
  `Cslib.Crypto.Protocols.UC.fvssCommitted`: the leakage-parameterized, zero-leakage, and
  group-committed ideal VSS functionalities.
* `Cslib.Crypto.Protocols.UC.VSSProg`, `Cslib.Crypto.Protocols.UC.NoHonestOpenReq`: routed program
  abbreviation and deal-phase query predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.fvss_polyBounded`: `fvss` has polynomial call budget `0`.
* `Cslib.Crypto.Protocols.UC.fvss_deal_consistency`: once any party receives `.aborted`, no later
  reachable state outputs `.dealt` or `.reconstructed` (together with `fvss_binding`, no reachable
  execution splits between `.aborted` and `.dealt`/`.reconstructed`).
* `Cslib.Crypto.Protocols.UC.fvss_agreement`: for every static corruption set `C` (including
  `dealer ∈ C`), any two `.reconstructed` outputs along a reachable execution are equal.
* `Cslib.Crypto.Protocols.UC.fvss_binding`: once any party receives `.dealt`, a unique secret `v`
  is locked — no later state can output `.aborted` and every later `.reconstructed w` equals `v`.
* `Cslib.Crypto.Protocols.UC.fvss_validity_of_init`, `Cslib.Crypto.Protocols.UC.fvss_validity`:
  when `dealer ∉ C`, no party ever receives `.aborted` and every `.reconstructed` output equals
  the dealer's submitted secret.
* `Cslib.Crypto.Protocols.UC.fvss_deal_privacy`: for every static corruption set `C` (including
  `dealer ∈ C`), whenever `leak s₁ = leak s₂`, any program without honest `.openReq` queries has
  the exact same output computation under secrets `s₁` and `s₂`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal-functionality
  framework context.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991]: Sections 2–3, hiding commitment context for `fvssHiding`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface and state -/

/-- Party inputs to `fvss`: `dealer` submits a secret with `deal s`, any party requests
reconstruction with `openReq`, and any party polls for its current output with `poll`. -/
inductive VSSInput (S : Type) : Type
  | deal (s : S)
  | openReq
  | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fvss`: deal receipt (`dealt`), corrupt-dealer abort (`aborted`), or
reconstructed secret (`reconstructed s`). -/
inductive VSSOutput (S : Type) : Type
  | dealt
  | aborted
  | reconstructed (s : S)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fvss`: inspect status (`poll`), latch an honest dealer's submitted secret
(`finalizeDeal`), latch the common deal outcome for a corrupted dealer (`corruptDeal v?`, with
`none` = abort), deliver the deal outcome to party `i` (`deliverDeal i`), or deliver the
reconstructed secret to party `i` (`deliverOpen i`). -/
inductive VSSBackQ (n : ℕ) (S : Type) : Type
  | poll
  | finalizeDeal
  | corruptDeal (v : Option S)
  | deliverDeal (i : Fin n)
  | deliverOpen (i : Fin n)
  deriving DecidableEq, Repr

/-- Status snapshot returned to the adversary on `VSSBackQ.poll`. During the deal phase (while
`honestOpen = false`), only `submittedLeak = leak <$> submitted` is visible and `openedSecret` is
`none`. -/
structure VSSStatus (n : ℕ) (S L : Type) : Type where
  /-- Public deal-phase leakage of the dealer's submission (`none` before submission). -/
  submittedLeak : Option L
  /-- Deal latch status: `none` while pending, `some false` if aborted, `some true` if dealt. -/
  dealt : Option Bool
  /-- Reconstructed secret, revealed only once an honest party has requested reconstruction. -/
  openedSecret : Option S
  /-- Parties that have submitted an admissible `openReq`. -/
  openReqs : Finset (Fin n)
  /-- Parties that have been delivered their deal-phase output. -/
  dealtDelivered : Finset (Fin n)
  /-- Parties that have been delivered their reconstructed secret. -/
  openDelivered : Finset (Fin n)
  deriving DecidableEq

/-- Backdoor replies of `fvss`: status snapshot or acknowledgement. -/
inductive VSSBackR (n : ℕ) (S L : Type) : Type
  | status (st : VSSStatus n S L)
  | ack
  deriving DecidableEq

/-- Private state of `fvss n dealer S L leak`. -/
structure VSSState (n : ℕ) (S : Type) : Type where
  /-- Static corruption set `C`, fixed at initialization. -/
  corrupt : Finset (Fin n)
  /-- First secret submitted by `dealer` while `dealOutcome` is still `none`. -/
  submitted : Option S := none
  /-- Immutable deal-phase outcome once latched: `none` = pending, `some none` = aborted,
  `some (some v)` = committed to secret `v`. -/
  dealOutcome : Option (Option S) := none
  /-- Whether at least one honest party (`i ∉ corrupt`) has invoked `openReq` after
  `deliverDeal i`. -/
  honestOpen : Bool := false
  /-- Parties that have submitted `openReq` after `deliverDeal i`. -/
  openReqs : Finset (Fin n) := ∅
  /-- Parties whose deal-phase output (`dealt` or `aborted`) has been released. -/
  dealtDelivered : Finset (Fin n) := ∅
  /-- Parties whose reconstructed secret has been released. -/
  openDelivered : Finset (Fin n) := ∅
  deriving DecidableEq

/-! ### Pure transitions and ideal functionalities -/

/-- Party `i`'s current poll output in `fvss`: `none` before deal delivery, `some .aborted` on
abort, `some .dealt` after deal delivery, and `some (.reconstructed v)` after open delivery. -/
def VSSState.partyView {n : ℕ} {S : Type} (i : Fin n) (s : VSSState n S) : Option (VSSOutput S) :=
  match s.dealOutcome with
  | none => none
  | some none => if i ∈ s.dealtDelivered then some .aborted else none
  | some (some v) =>
    if i ∈ s.openDelivered then some (.reconstructed v)
    else if i ∈ s.dealtDelivered then some .dealt
    else none

/-- Adversary backdoor status snapshot in `fvss` under leakage function `leak : S → L`. -/
def VSSState.status {n : ℕ} {S L : Type} (leak : S → L) (s : VSSState n S) : VSSStatus n S L where
  submittedLeak := s.submitted.map leak
  dealt := s.dealOutcome.map Option.isSome
  openedSecret :=
    if s.honestOpen then
      match s.dealOutcome with
      | some (some v) => some v
      | _ => none
    else none
  openReqs := s.openReqs
  dealtDelivered := s.dealtDelivered
  openDelivered := s.openDelivered

/-- Pure party-port transition of `fvss n dealer S L leak`. -/
def VSSState.onInput {n : ℕ} {S : Type} (dealer i : Fin n) (x : VSSInput S) (s : VSSState n S) :
    Option (VSSOutput S) × VSSState n S :=
  match x with
  | .deal m =>
    if i = dealer ∧ s.submitted.isNone ∧ s.dealOutcome.isNone then
      (none, { s with submitted := some m })
    else (none, s)
  | .openReq =>
    match s.dealOutcome with
    | some (some _) =>
      if i ∈ s.dealtDelivered then
        (none, { s with
          openReqs := insert i s.openReqs
          honestOpen := if i ∉ s.corrupt then true else s.honestOpen })
      else (none, s)
    | _ => (none, s)
  | .poll => (s.partyView i, s)

/-- Pure backdoor transition of `fvss n dealer S L leak`. Calling `finalizeDeal` before an honest
dealer submits is a no-op; `corruptDeal` is enabled only when `dealer ∈ s.corrupt`; `deliverOpen i`
requires `honestOpen = true`, `i ∈ dealtDelivered`, and `i ∈ openReqs`. -/
def VSSState.onBackdoor {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (q : VSSBackQ n S) (s : VSSState n S) : VSSBackR n S L × VSSState n S :=
  match q with
  | .poll => (.status (s.status leak), s)
  | .finalizeDeal =>
    match s.submitted with
    | some m =>
      if dealer ∉ s.corrupt ∧ s.dealOutcome.isNone then
        (.ack, { s with dealOutcome := some (some m) })
      else (.ack, s)
    | none => (.ack, s)
  | .corruptDeal v =>
    if dealer ∈ s.corrupt ∧ s.dealOutcome.isNone then
      (.ack, { s with dealOutcome := some v })
    else (.ack, s)
  | .deliverDeal i =>
    if s.dealOutcome.isSome then
      (.ack, { s with dealtDelivered := insert i s.dealtDelivered })
    else (.ack, s)
  | .deliverOpen i =>
    match s.dealOutcome with
    | some (some _) =>
      if s.honestOpen ∧ i ∈ s.dealtDelivered ∧ i ∈ s.openReqs then
        (.ack, { s with openDelivered := insert i s.openDelivered })
      else (.ack, s)
    | _ => (.ack, s)

/-- Leakage-parameterized `n`-party single-dealer ideal verifiable secret sharing functionality
`fvss n dealer S L leak` for the pull-based static-corruption UC execution model (`#8377`, `#6043`,
`#10521`). Note that `fvss` carries no threshold parameter `t` and flips `honestOpen := true`
(unlocking `openedSecret` and `.deliverOpen`) on the first single honest `.openReq` after
`.deliverDeal`, matching `(n, t)`-threshold VSS during the deal phase and at maximal corruption
`C.card = t` while providing weaker partial-reconstruction privacy when `C.card < t`. -/
def fvss (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) where
  State := VSSState n S
  init _ C := pure { corrupt := C }
  onInput i x s := pure (s.onInput dealer i x)
  onBackdoor q s := pure (s.onBackdoor dealer leak q)

/-- Zero-leakage ideal VSS functionality (`L = Unit`, `leak := fun _ => ()`): reveals nothing about
an honest dealer's secret during the deal phase. -/
abbrev fvssHiding (n : ℕ) (dealer : Fin n) (S : Type) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S Unit) :=
  fvss n dealer S Unit fun _ => ()

/-- Group-committed ideal VSS functionality (`L = G`, `leak := fun s => s • g`): reveals only the
public commitment `s • g` during the deal phase; intended as the ideal target for the companion
Feldman VSS realization in the `(fsmt, fbc)`-hybrid model (`#8377`). -/
abbrev fvssCommitted (n : ℕ) (dealer : Fin n) (S G : Type) [SMul S G] (g : G) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S G) :=
  fvss n dealer S G fun s => s • g

end Cslib.Crypto.Protocols.UC

end

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Call budgets -/

private theorem fvss_isBounded (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) :
    ((fvss n dealer S L leak).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fvss` has polynomial call budget `0`. -/
theorem fvss_polyBounded (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L) :
    (fvss n dealer S L leak).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fvss_isBounded n dealer S L leak κ C

/-! ### Reachable-state agreement, consistency, binding, and validity -/

/-- Environment/adversary program calling the routed interface of `fvss`. -/
abbrev VSSProg (n : ℕ) (S L α : Type) : Type :=
  ProbOracleComp
    (protocolSpec n (VSSInput S) (VSSOutput S)
      (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L))) α

/-- Reflexive, transitive per-activation invariant of `fvss`: `corrupt` is constant, `submitted`
and `dealOutcome` are write-once, and with an honest dealer any latched `dealOutcome` equals
`some m` for the recorded `submitted = some m`. -/
private abbrev VSSStepRel {n : ℕ} {S : Type} (dealer : Fin n) :
    VSSState n S → VSSState n S → Prop :=
  SubmitLatchRel (fun s => dealer ∉ s.corrupt) VSSState.submitted VSSState.dealOutcome

private theorem vssStepRel_onInput {n : ℕ} {S : Type} (dealer i : Fin n) (x : VSSInput S)
    (s : VSSState n S) : VSSStepRel dealer s (s.onInput dealer i x).2 := by
  rcases s with ⟨cor, sub, out, ho, reqs, ddel, odel⟩
  cases x <;> dsimp only [VSSState.onInput]
  · split_ifs with h
    · exact SubmitLatchRel.submit Iff.rfl h.2.1 rfl
    · exact SubmitLatchRel.refl _ _ _ _
  · rcases out with _ | _ | _ <;> try exact SubmitLatchRel.refl _ _ _ _
    dsimp only
    split_ifs <;> exact SubmitLatchRel.of_eq Iff.rfl rfl rfl
  · exact SubmitLatchRel.refl _ _ _ _

private theorem vssStepRel_onBackdoor {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (q : VSSBackQ n S) (s : VSSState n S) : VSSStepRel dealer s (s.onBackdoor dealer leak q).2 := by
  rcases s with ⟨cor, sub, out, ho, reqs, ddel, odel⟩
  cases q <;> dsimp only [VSSState.onBackdoor]
  · exact SubmitLatchRel.refl _ _ _ _
  · rcases sub with _ | m
    · exact SubmitLatchRel.refl _ _ _ _
    · split_ifs with h
      · exact SubmitLatchRel.finalize Iff.rfl rfl h.2 rfl rfl
      · exact SubmitLatchRel.refl _ _ _ _
  · split_ifs with h
    · exact SubmitLatchRel.corruptLatch Iff.rfl (fun hn => hn h.1) h.2 rfl
    · exact SubmitLatchRel.refl _ _ _ _
  · split_ifs <;> exact SubmitLatchRel.of_eq Iff.rfl rfl rfl
  · rcases out with _ | _ | _ <;> try exact SubmitLatchRel.refl _ _ _ _
    dsimp only
    split_ifs <;> exact SubmitLatchRel.of_eq Iff.rfl rfl rfl

private theorem vssStepRel_runFrom {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (prog : VSSProg n S L α) (s : VSSState n S)
    {a : α} {s₂ : VSSState n S}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog s)).support) :
    VSSStepRel dealer s s₂ := by
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fvss n dealer S L leak).toProtocol κ C)
    (VSSStepRel dealer) (SubmitLatchRel.refl _ _ _)
    (fun hab hbc => SubmitLatchRel.trans hab hbc) ?_ prog s hx
  rintro (⟨i, x'⟩ | bq) s' r hr <;> rw [Machine.mem_support_closeEval_pure.mp hr]
  · exact vssStepRel_onInput dealer i x' s'
  · exact vssStepRel_onBackdoor dealer leak bq s'

private theorem outcome_of_partyView_eq_some {n : ℕ} {S : Type} {i : Fin n} {s : VSSState n S}
    {out : VSSOutput S} (h : s.partyView i = some out) :
    match out with
    | .dealt => ∃ v, s.dealOutcome = some (some v)
    | .aborted => s.dealOutcome = some none
    | .reconstructed v => s.dealOutcome = some (some v) := by
  dsimp only [VSSState.partyView] at h
  rcases ho : s.dealOutcome with _ | _ | m <;> simp only [ho] at h
  · cases h
  · split_ifs at h
    cases h
    rfl
  · split_ifs at h <;> cases h
    · rfl
    · exact ⟨m, rfl⟩

/-- Deal-phase consistency of `fvss`: for every static corruption set `C` (including `dealer ∈ C`),
once any party receives `.aborted` on `poll`, no party at any subsequent reachable state can
receive `.dealt` or `.reconstructed`. -/
theorem fvss_deal_consistency {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (prog : VSSProg n S L α) {s₁ s₂ : VSSState n S} {a : α}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog s₁)).support)
    {i j : Fin n} (hab : s₁.partyView i = some .aborted) :
    s₂.partyView j ≠ some .dealt ∧ ∀ v, s₂.partyView j ≠ some (.reconstructed v) := by
  have ho₂ : s₂.dealOutcome = some none :=
    (vssStepRel_runFrom dealer leak κ C prog s₁ hx).outcome_mono none
      (outcome_of_partyView_eq_some hab)
  refine ⟨fun h => ?_, fun _ h => ?_⟩
  · obtain ⟨_, hw⟩ := outcome_of_partyView_eq_some h
    cases ho₂.symm.trans hw
  · cases ho₂.symm.trans (outcome_of_partyView_eq_some h)

/-- Agreement of `fvss`: for every static corruption set `C` (including `dealer ∈ C`), if party `i`
receives `.reconstructed v₁` at state `s₁` and party `j` receives `.reconstructed v₂` at any state
`s₂` reachable from `s₁`, then `v₁ = v₂`. -/
theorem fvss_agreement {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (prog : VSSProg n S L α) {s₁ s₂ : VSSState n S} {a : α}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog s₁)).support)
    {i j : Fin n} {v₁ v₂ : S} (h₁ : s₁.partyView i = some (.reconstructed v₁))
    (h₂ : s₂.partyView j = some (.reconstructed v₂)) :
    v₁ = v₂ :=
  Option.some.inj (Option.some.inj
    (((vssStepRel_runFrom dealer leak κ C prog s₁ hx).outcome_mono (some v₁)
      (outcome_of_partyView_eq_some h₁)).symm.trans (outcome_of_partyView_eq_some h₂)))

/-- Binding / commitment of `fvss`: for every static corruption set `C` (including `dealer ∈ C`),
once any party `i` receives `.dealt` at state `s₁`, a unique secret `v` is already locked in
`s₁.dealOutcome = some (some v)`: at every reachable state `s₂`, no party can receive `.aborted`,
and every party receiving `.reconstructed w` receives `w = v`. -/
theorem fvss_binding {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (prog : VSSProg n S L α) {s₁ s₂ : VSSState n S} {a : α}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog s₁)).support)
    {i : Fin n} (hdealt : s₁.partyView i = some .dealt) :
    ∃ v, s₁.dealOutcome = some (some v) ∧
      (∀ j, s₂.partyView j ≠ some .aborted) ∧
      (∀ j w, s₂.partyView j = some (.reconstructed w) → w = v) := by
  obtain ⟨v, hv⟩ := outcome_of_partyView_eq_some hdealt
  have hv₂ : s₂.dealOutcome = some (some v) :=
    (vssStepRel_runFrom dealer leak κ C prog s₁ hx).outcome_mono (some v) hv
  exact ⟨v, hv, fun _ hab => (by cases hv₂.symm.trans (outcome_of_partyView_eq_some hab)),
    fun _ _ hw =>
      Option.some.inj (Option.some.inj ((outcome_of_partyView_eq_some hw).symm.trans hv₂))⟩

private theorem fvss_validity_of_latch {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (prog : VSSProg n S L α) {s₁ s₂ : VSSState n S} {a : α}
    (hd : dealer ∉ s₁.corrupt) (hout : s₁.dealOutcome = none)
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog s₁)).support) :
    VSSStepRel dealer s₁ s₂ ∧ (∀ i, s₂.partyView i ≠ some .aborted) ∧
      (∀ i v, s₂.partyView i = some (.reconstructed v) → s₂.submitted = some v) := by
  have hrel := vssStepRel_runFrom dealer leak κ C prog s₁ hx
  refine ⟨hrel, fun _ hab => ?_, fun _ _ hv => ?_⟩
  · cases (hrel.honest_outcome_of_none hd hout (outcome_of_partyView_eq_some hab)).choose_spec.2
  · obtain ⟨_, hsub, hmv⟩ := hrel.honest_outcome_of_none hd hout (outcome_of_partyView_eq_some hv)
    exact Option.some.inj hmv ▸ hsub

/-- Honest-dealer validity of `fvss` from initialization: when `dealer ∉ C`, along any execution
starting from `{ corrupt := C }`, no party ever receives `.aborted`, and every party receiving
`.reconstructed v` receives the dealer's recorded submission `s₂.submitted = some v`. -/
theorem fvss_validity_of_init {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C) (prog : VSSProg n S L α)
    {a : α} {s₂ : VSSState n S}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog
        { corrupt := C })).support) :
    (∀ i, s₂.partyView i ≠ some .aborted) ∧
      (∀ i v, s₂.partyView i = some (.reconstructed v) → s₂.submitted = some v) :=
  let ⟨_, hno, hrec⟩ := fvss_validity_of_latch dealer leak κ C prog hd rfl hx
  ⟨hno, hrec⟩

/-- Honest-dealer validity of `fvss` after submission: when `dealer ∉ C`, once `dealer` submits `m`
from `{ corrupt := C }`, along any subsequent run `prog` no party ever receives `.aborted`, and
every party receiving `.reconstructed v` receives `v = m`. -/
theorem fvss_validity {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C) (m : S) (prog : VSSProg n S L α)
    {a : α} {s₂ : VSSState n S}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog
        (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal m)).2)).support) :
    (∀ i, s₂.partyView i ≠ some .aborted) ∧
      (∀ i v, s₂.partyView i = some (.reconstructed v) → v = m) := by
  have hstate : (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal m)).2 =
      { corrupt := C, submitted := some m } := by
    simp [VSSState.onInput]
  obtain ⟨hrel, hno, hrec⟩ := fvss_validity_of_latch dealer leak κ C prog
    (by rw [hstate]; exact hd) (by rw [hstate]) hx
  refine ⟨hno, fun i v hv => ?_⟩
  exact Option.some.inj ((hrec i v hv).symm.trans (hrel.submitted_mono m (by rw [hstate])))

/-! ### Deal-phase privacy (leakage invariance before honest reconstruction) -/

/-- Syntactic query predicate excluding honest-party `.openReq` inputs (`i ∉ C`); right-hand
(network or adversary) queries are unconstrained. Because `ProbOracleComp.QueriesSatisfy` walks
every syntactic continuation in a program tree, this constrains all syntactic branches rather than
only reachable ones. -/
@[expose] def NoHonestOpenReq {n : ℕ} {S R : Type} (C : Finset (Fin n)) :
    ((Fin n × VSSInput S) ⊕ R) → Prop
  | .inl (i, .openReq) => i ∈ C
  | _ => True

private structure VSSDealEquiv {n : ℕ} {S L : Type} (C : Finset (Fin n)) (leak : S → L)
    (s₁ s₂ : VSSState n S) : Prop where
  corrupt₁ : s₁.corrupt = C
  corrupt₂ : s₂.corrupt = C
  honestOpen₁ : s₁.honestOpen = false
  honestOpen₂ : s₂.honestOpen = false
  submitted_leak : s₁.submitted.map leak = s₂.submitted.map leak
  dealOutcome_shape : s₁.dealOutcome.map Option.isSome = s₂.dealOutcome.map Option.isSome
  openReqs_eq : s₁.openReqs = s₂.openReqs
  dealtDelivered_eq : s₁.dealtDelivered = s₂.dealtDelivered
  openDelivered₁ : s₁.openDelivered = ∅
  openDelivered₂ : s₂.openDelivered = ∅

private theorem vssDealEquiv_outcome_cases {n : ℕ} {S L : Type} {C : Finset (Fin n)}
    {leak : S → L} {s₁ s₂ : VSSState n S} (h : VSSDealEquiv C leak s₁ s₂) :
    (s₁.dealOutcome = none ∧ s₂.dealOutcome = none) ∨
      (s₁.dealOutcome = some none ∧ s₂.dealOutcome = some none) ∨
      (∃ v₁ v₂, s₁.dealOutcome = some (some v₁) ∧ s₂.dealOutcome = some (some v₂)) := by
  have hsh := h.dealOutcome_shape
  rcases h₁ : s₁.dealOutcome with _ | _ | v₁ <;>
    rcases h₂ : s₂.dealOutcome with _ | _ | v₂ <;> simp_all

private theorem vssDealEquiv_partyView {n : ℕ} {S L : Type} {C : Finset (Fin n)} {leak : S → L}
    {s₁ s₂ : VSSState n S} (h : VSSDealEquiv C leak s₁ s₂) (i : Fin n) :
    s₁.partyView i = s₂.partyView i := by
  dsimp only [VSSState.partyView]
  rcases vssDealEquiv_outcome_cases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨v₁, v₂, h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, h.dealtDelivered_eq]
  · rw [h₁, h₂, h.openDelivered₁, h.openDelivered₂, h.dealtDelivered_eq]
    simp only [Finset.notMem_empty, ↓reduceIte]

private theorem vssDealEquiv_submitted_isNone {n : ℕ} {S L : Type} {C : Finset (Fin n)}
    {leak : S → L} {s₁ s₂ : VSSState n S} (h : VSSDealEquiv C leak s₁ s₂) :
    s₁.submitted.isNone = s₂.submitted.isNone := by
  simpa only [Option.isNone_map] using congrArg Option.isNone h.submitted_leak

private theorem vssDealEquiv_outcome_isNone {n : ℕ} {S L : Type} {C : Finset (Fin n)}
    {leak : S → L} {s₁ s₂ : VSSState n S} (h : VSSDealEquiv C leak s₁ s₂) :
    s₁.dealOutcome.isNone = s₂.dealOutcome.isNone := by
  simpa only [Option.isNone_map] using congrArg Option.isNone h.dealOutcome_shape

private theorem vss_onBackdoor_deliverOpen_of_not_honestOpen {n : ℕ} {S L : Type}
    (dealer : Fin n) (leak : S → L) (i : Fin n) {s : VSSState n S} (h : s.honestOpen = false) :
    s.onBackdoor dealer leak (.deliverOpen i) = (.ack, s) := by
  dsimp only [VSSState.onBackdoor]
  rcases s.dealOutcome with _ | _ | _
  · rfl
  · rfl
  · simp only [h, Bool.false_eq_true, false_and, ↓reduceIte]

private theorem vssDealEquiv_onInput {n : ℕ} {S L : Type} {C : Finset (Fin n)} {leak : S → L}
    {s₁ s₂ : VSSState n S} (h : VSSDealEquiv C leak s₁ s₂) (dealer i : Fin n) (x : VSSInput S)
    (hx : x = .openReq → i ∈ C) :
    (s₁.onInput dealer i x).1 = (s₂.onInput dealer i x).1 ∧
      VSSDealEquiv C leak (s₁.onInput dealer i x).2 (s₂.onInput dealer i x).2 := by
  cases x with
  | deal m =>
    dsimp only [VSSState.onInput]
    rw [vssDealEquiv_submitted_isNone h, vssDealEquiv_outcome_isNone h]
    split_ifs
    · exact ⟨rfl, ⟨h.corrupt₁, h.corrupt₂, h.honestOpen₁, h.honestOpen₂, rfl,
        h.dealOutcome_shape, h.openReqs_eq, h.dealtDelivered_eq,
        h.openDelivered₁, h.openDelivered₂⟩⟩
    · exact ⟨rfl, h⟩
  | openReq =>
    have hiC : i ∈ C := hx rfl
    dsimp only [VSSState.onInput]
    rcases vssDealEquiv_outcome_cases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨_, _, h₁, h₂⟩
    · rw [h₁, h₂]
      exact ⟨rfl, h⟩
    · rw [h₁, h₂]
      exact ⟨rfl, h⟩
    · rw [h₁, h₂, h.corrupt₁, h.corrupt₂, h.dealtDelivered_eq]
      simp only [hiC, not_true_eq_false, ↓reduceIte]
      split_ifs
      · exact ⟨rfl, ⟨rfl, rfl, h.honestOpen₁, h.honestOpen₂, h.submitted_leak, rfl,
          congrArg (insert i) h.openReqs_eq, rfl, h.openDelivered₁, h.openDelivered₂⟩⟩
      · exact ⟨rfl, h⟩
  | poll => exact ⟨vssDealEquiv_partyView h i, h⟩

private theorem vssDealEquiv_onBackdoor {n : ℕ} {S L : Type} {C : Finset (Fin n)} {leak : S → L}
    {s₁ s₂ : VSSState n S} (h : VSSDealEquiv C leak s₁ s₂) (dealer : Fin n)
    (q : VSSBackQ n S) :
    (s₁.onBackdoor dealer leak q).1 = (s₂.onBackdoor dealer leak q).1 ∧
      VSSDealEquiv C leak (s₁.onBackdoor dealer leak q).2 (s₂.onBackdoor dealer leak q).2 := by
  cases q with
  | poll =>
    refine ⟨congrArg VSSBackR.status ?_, h⟩
    simp only [VSSState.status, h.submitted_leak, h.dealOutcome_shape, h.honestOpen₁,
      h.honestOpen₂, h.openReqs_eq, h.dealtDelivered_eq, h.openDelivered₁, h.openDelivered₂,
      Bool.false_eq_true, ↓reduceIte]
  | finalizeDeal =>
    have hsl := h.submitted_leak
    dsimp only [VSSState.onBackdoor]
    rcases h₁ : s₁.submitted with _ | m₁ <;> rcases h₂ : s₂.submitted with _ | m₂ <;>
      first | exact ⟨rfl, h⟩ | simp [h₁, h₂] at hsl
    rw [h.corrupt₁, h.corrupt₂, vssDealEquiv_outcome_isNone h]
    dsimp only
    split_ifs <;> first | exact ⟨rfl, h⟩ | exact ⟨rfl, ⟨rfl, rfl, h.honestOpen₁, h.honestOpen₂,
      by simpa only [h₁, h₂] using h.submitted_leak, rfl, h.openReqs_eq,
      h.dealtDelivered_eq, h.openDelivered₁, h.openDelivered₂⟩⟩
  | corruptDeal v =>
    dsimp only [VSSState.onBackdoor]
    rw [h.corrupt₁, h.corrupt₂, vssDealEquiv_outcome_isNone h]
    split_ifs <;> first | exact ⟨rfl, h⟩ | exact ⟨rfl, ⟨rfl, rfl, h.honestOpen₁, h.honestOpen₂,
      h.submitted_leak, rfl, h.openReqs_eq, h.dealtDelivered_eq,
      h.openDelivered₁, h.openDelivered₂⟩⟩
  | deliverDeal i =>
    have hoSome : s₁.dealOutcome.isSome = s₂.dealOutcome.isSome := by
      simpa only [Option.isSome_map] using congrArg Option.isSome h.dealOutcome_shape
    dsimp only [VSSState.onBackdoor]
    rw [hoSome]
    split_ifs <;> first | exact ⟨rfl, h⟩ | exact ⟨rfl, ⟨h.corrupt₁, h.corrupt₂, h.honestOpen₁,
      h.honestOpen₂, h.submitted_leak, h.dealOutcome_shape, h.openReqs_eq,
      congrArg (insert i) h.dealtDelivered_eq, h.openDelivered₁, h.openDelivered₂⟩⟩
  | deliverOpen i =>
    rw [vss_onBackdoor_deliverOpen_of_not_honestOpen dealer leak i h.honestOpen₁,
      vss_onBackdoor_deliverOpen_of_not_honestOpen dealer leak i h.honestOpen₂]
    exact ⟨rfl, h⟩

/-- Deal-phase privacy (leakage invariance) of `fvss`: for every static corruption set `C`
(including `dealer ∈ C`), when two secrets `s₁, s₂` have the same deal-phase leakage
`leak s₁ = leak s₂`, any program `prog` making no honest `.openReq` queries produces the exact same
output computation whether `dealer` submitted `s₁` or `s₂` (including arbitrary adversary backdoor
queries, corrupt-party `.openReq`/`.poll` calls, and honest deal-phase polling). -/
theorem fvss_deal_privacy {n : ℕ} {S L α : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) {s₁ s₂ : S} (hleak : leak s₁ = leak s₂)
    (prog : VSSProg n S L α) (hnoOpen : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) prog) :
    (Prod.fst <$> (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog
        (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s₁)).2) =
      (Prod.fst <$> (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom prog
        (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s₂)).2) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  have hinit : VSSDealEquiv C leak
      (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s₁)).2
      (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s₂)).2 := by
    simp only [VSSState.onInput, Option.isNone_none, and_self, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, congrArg some hleak, rfl, rfl, rfl, rfl, rfl⟩
  exact corruptRouter_ideal_runFrom_intertwine_of_pure
    (fvss n dealer S L leak) (fvss n dealer S L leak) κ C
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun q => NoHonestOpenReq C (.inl q)) (fun _ => True) (VSSDealEquiv C leak)
    (fun i x _ _ _ hq hR => vssDealEquiv_onInput hR dealer i x fun heq => by subst heq; exact hq)
    (fun i x _ _ hi _ hR => vssDealEquiv_onInput hR dealer i x fun _ => hi)
    (fun bq _ _ _ hR => vssDealEquiv_onBackdoor hR dealer bq)
    prog (hnoOpen.mono fun q hq => by rcases q with _ | _ <;> exact hq)
    _ _ hinit (pure ∘ Prod.fst) (pure ∘ Prod.fst) (fun _ _ _ _ => rfl)

end Cslib.Crypto.Protocols.UC
