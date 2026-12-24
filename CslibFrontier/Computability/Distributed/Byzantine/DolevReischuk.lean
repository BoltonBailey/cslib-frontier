/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
public import Mathlib.Data.Finset.Card

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Fixed-Round Quadratic (`Ω(t²)`) Message Lower Bounds for Broadcast and Agreement

This module formalizes intermediate fixed-round steps motivated by
[Dolev and Reischuk][DolevReischuk1985]: any deterministic synchronous protocol solving
general-omission broadcast (`SolvesOmissionBroadcast`, over an arbitrary message type `M` with
designated `silent : M`), authenticated Byzantine broadcast (`AuthProtocol`, as a corollary), or
unauthenticated Byzantine agreement (`SyncProtocol`) over a nontrivial value domain `V` against up
to `t` faults in a fixed number of rounds `R` on `n ≥ t + 2` processes admits a faulty coalition of
size at most `t` forcing at least `(t + 1) ^ 2 / 4` honest inter-process (`i ≠ j`) point-to-point
transmissions.

## Scope relative to Dolev–Reischuk (1985)

* **Fixed decision round `R`:** matching `Cslib.Distributed.Byzantine.Basic` and `DolevStrong`,
  termination is fixed at round `R` rather than arbitrary or early-stopping termination.
* **`Ω(t²)` honest inter-process message bound:** `dolevReischuk_omissionBroadcast_message_lb`
  establishes the quadratic `(t + 1) ^ 2 / 4` honest inter-process (`i ≠ j`) message lower bound
  for any `SyncProtocol P V V S M` resilient only to general-omission (`OmissionFault`, send and
  receive omission) faults, covering arbitrary signed payloads, nested cryptographic signatures,
  and private point-to-point channels while outputting an explicit pure receive-omission witness.
  None of these theorems formalize the paper's `Ω(n + t²)` authenticated message bound, `Ω(nt)`
  signature bound, or `Ω(nt)` unauthenticated message bound.
* **`AuthProtocol` corollary scope and `Unforgeable` polarity:**
  `dolevReischuk_authBroadcast_message_lb` specializes `dolevReischuk_omissionBroadcast_message_lb`
  to `AuthProtocol`. Because `hsol : π.SolvesAuthenticatedBroadcast t R`
  places `AuthProtocol.Unforgeable` in hypothesis position, three upper-bound simplifications of
  `AuthProtocol` narrow the class of protocols covered by that corollary (polarity flip):
  (1) `Unforgeable` checks only value-and-signer membership rather than nested-chain order;
  (2) `Unforgeable` quantifies over any recipient `dst : P` rather than restricting faulty senders
  to signatures they actually received (allowing eavesdropping/replay); and
  (3) `AuthProtocol` fixes messages to `List (SignedChain P V)` rather than arbitrary tagged or
  cryptographic payloads. Use `dolevReischuk_omissionBroadcast_message_lb` for the general bound.
* **Registration status:** this module is an intermediate fixed-round step; primary-source
  locator verification against the published journal PDF of [Dolev and Reischuk][DolevReischuk1985]
  and `register_result` registration remain open.

## Main definitions

* `Cslib.Distributed.Byzantine.honestMessagesSent`: total inter-process (`i ≠ j`) non-`silent`
  point-to-point messages emitted by honest processes in `SyncProtocol` over `R` rounds.
* `Cslib.Distributed.Byzantine.honestAuthNonemptySends`: total inter-process (`i ≠ j`) honest
  `(round, sender, target)` triples emitting at least one `SignedChain` in `AuthProtocol`.
* `Cslib.Distributed.Byzantine.OmissionFault`, `Cslib.Distributed.Byzantine.omissionState`,
  `Cslib.Distributed.Byzantine.omissionAdv`,
  `Cslib.Distributed.Byzantine.SolvesOmissionBroadcast`,
  `Cslib.Distributed.Byzantine.AuthProtocol.toSyncProtocol`: general-omission fault model,
  fixed-round omission-resilient broadcast specification over arbitrary message types `M`, and
  embedding of `AuthProtocol` into `SyncProtocol`.

## Main results

* `Cslib.Distributed.Byzantine.honestAuthNonemptySends_le_correctMessagesSent`: non-empty honest
  inter-process sends are bounded above by `AuthProtocol.correctMessagesSent`.
* `Cslib.Distributed.Byzantine.state_omissionAdv_eq_omissionState`,
  `Cslib.Distributed.Byzantine.omissionAdv_unforgeable`,
  `AuthProtocol.solvesOmissionBroadcast_of_solvesAuthenticatedBroadcast`:
  bridge lemmas relating `omissionAdv` to `omissionState`, establishing unforgeability of
  general-omission adversaries, and reducing `SolvesAuthenticatedBroadcast` to
  `SolvesOmissionBroadcast`.
* `Cslib.Distributed.Byzantine.dolevReischuk_omissionBroadcast_message_lb`: fixed-round
  `(t + 1) ^ 2 / 4` honest message lower bound for any `SyncProtocol P V V S M` solving broadcast
  under general-omission faults (`OmissionFault`), returning an explicit pure receive-omission
  adversary.
* `Cslib.Distributed.Byzantine.dolevReischuk_authBroadcast_message_lb`: `AuthProtocol` corollary
  specializing `dolevReischuk_omissionBroadcast_message_lb` to `SolvesAuthenticatedBroadcast`.
* `Cslib.Distributed.Byzantine.dolevReischuk_byzantineAgreement_message_lb`: fixed-round
  `(t + 1) ^ 2 / 4` lower bound on honest inter-process non-`silent` messages for
  `SyncProtocol P V V S M` with `[Nontrivial V]` and `n ≥ t + 2`.
* `Cslib.Distributed.Byzantine.dolevReischuk_vs_dolevStrong_tight`: pairs
  `dolevReischuk_authBroadcast_message_lb` with `dolevStrong_correctMessagesSent_le` (`O(n²)`) on
  the same execution.

## References

* [D. Dolev, R. Reischuk,
  *Bounds on information exchange for Byzantine agreement*][DolevReischuk1985]
* [D. Dolev, H. R. Strong,
  *Authenticated algorithms for Byzantine agreement*][DolevStrong1983]
-/

public section

namespace Cslib.Distributed.Byzantine

/-! ### Public message-counting definitions -/

/-- Total inter-process (`i ≠ j`) non-`silent` point-to-point messages sent by honest processes
`j ∉ F` over the first `R` rounds of a `SyncProtocol` execution. -/
@[expose] noncomputable def honestMessagesSent {P In Out S M : Type*} [Fintype P] [DecidableEq P]
    (π : SyncProtocol P In Out S M) (silent : M)
    (F : Finset P) (adv : ℕ → P → P → M) (x : P → In) (R : ℕ) : ℕ :=
  open Classical in
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ.erase j,
    if π.send r j (π.state F adv x r j) i = silent then 0 else 1

/-- Total inter-process (`i ≠ j`) `(round, sender, target)` triples with `round < R` and honest
`sender ∉ F` in which at least one signed chain is emitted (`send ... ≠ []`). -/
@[expose] def honestAuthNonemptySends {P V S : Type*} {dealer : P} [Fintype P] [DecidableEq P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ.erase j,
    if (π.send r j (π.state F adv input r j) i).isEmpty then 0 else 1

/-- Every non-empty inter-process list emission contributes at most its length to
`AuthProtocol.correctMessagesSent`. -/
theorem honestAuthNonemptySends_le_correctMessagesSent {P V S : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    honestAuthNonemptySends π F adv input R ≤ π.correctMessagesSent F adv input R :=
  Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
    (Finset.sum_le_sum fun i _ => by cases π.send r j (π.state F adv input r j) i <;> simp).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun _ _ _ => Nat.zero_le _)

/-! ### Shared combinatorial and silent-trace isolation machinery -/

section SharedSyncIsolation

open Finset

variable {P In Out S M : Type*} [DecidableEq P]

private def silentTrace (π : SyncProtocol P In Out S M) (silent : M) (a : P) (input : In) : ℕ → S
  | 0 => π.init a input
  | r + 1 => π.update r a (silentTrace π silent a input r)
      (fun src => if src = a then π.send r a (silentTrace π silent a input r) a else silent)

private def silentDecision (π : SyncProtocol P In Out S M) (silent : M) (a : P) (input : In)
    (R : ℕ) : Out :=
  π.output a (silentTrace π silent a input R)

private def syncSilentAdv (π : SyncProtocol P In Out S M) (silent : M) (v₀ : In) :
    ℕ → P → P → M :=
  fun r p i => π.send r p (silentTrace π silent p v₀ r) i

private noncomputable def syncIsolatedIn [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) (R : ℕ) (a_star : P) : Finset P :=
  open Classical in
  (Finset.univ \ A).filter fun j =>
    ∃ r ∈ Finset.range R,
      π.send r j (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r j) a_star ≠ silent

private noncomputable def syncIsolatedSet [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) (R : ℕ) (a_star : P) : Finset P :=
  (A.erase a_star) ∪ syncIsolatedIn π silent A v₀ v_in R a_star

private def syncIsolatedAdv (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) (R : ℕ) (a_star : P) : ℕ → P → P → M :=
  fun r j i =>
    if r < R then
      if i = a_star then silent
      else if j ∈ A.erase a_star then syncSilentAdv π silent v₀ r j i
      else π.send r j (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r j) i
    else silent

private lemma notMem_syncIsolatedSet_self [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    {A : Finset P} (v₀ v_in : In) (R : ℕ) {a_star : P} (ha_star : a_star ∈ A) :
    a_star ∉ syncIsolatedSet π silent A v₀ v_in R a_star := by
  classical
  simp [syncIsolatedSet, syncIsolatedIn, ha_star]

private lemma mem_syncIsolatedSet_of_mem_A [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    {A : Finset P} (v₀ v_in : In) (R : ℕ) {a_star p : P} (hpA : p ∈ A) (hpa : p ≠ a_star) :
    p ∈ syncIsolatedSet π silent A v₀ v_in R a_star :=
  Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hpa, hpA⟩)

private lemma sync_isolated_sim [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (v₀ v_in : In) {R : ℕ} {A : Finset P} {a_star : P} (ha_star : a_star ∈ A) :
    let F₂ := syncIsolatedSet π silent A v₀ v_in R a_star
    let adv₂ := syncIsolatedAdv π silent A v₀ v_in R a_star
    let x₂ : P → In := fun i => if i = a_star then v₀ else v_in
    ∀ r ≤ R,
      π.state F₂ adv₂ x₂ r a_star = silentTrace π silent a_star v₀ r ∧
      ∀ i ∉ F₂, i ≠ a_star →
        π.state F₂ adv₂ x₂ r i = π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r i := by
  intro F₂ adv₂ x₂ r hrR
  classical
  have ha_not : a_star ∉ F₂ := notMem_syncIsolatedSet_self π silent v₀ v_in R ha_star
  induction r with
  | zero => exact ⟨by simp [SyncProtocol.state, silentTrace, x₂],
      fun i _ hi => by simp [SyncProtocol.state, x₂, hi]⟩
  | succ r ih =>
    obtain ⟨ih_a, ih_rest⟩ := ih (Nat.le_of_succ_le hrR)
    have hnotA {src : P} (hF : src ∉ F₂) (ha : src ≠ a_star) : src ∉ A :=
      fun h => hF (mem_syncIsolatedSet_of_mem_A π silent v₀ v_in R h ha)
    refine ⟨?_, fun i hiF hi_a => ?_⟩
    · simp only [SyncProtocol.state, silentTrace, ih_a]
      refine congrArg _ (funext fun src => ?_)
      by_cases hsF : src ∈ F₂
      · simp [hsF, adv₂, syncIsolatedAdv, show r < R from hrR,
          show src ≠ a_star from fun h => ha_not (h ▸ hsF)]
      · rcases eq_or_ne src a_star with rfl | hsa
        · simp [hsF, ih_a]
        · have hsil : π.send r src (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r src)
              a_star = silent := by_contra fun hne => hsF (mem_union_right _ (mem_filter.2
            ⟨mem_sdiff.2 ⟨mem_univ _, hnotA hsF hsa⟩, r, mem_range.2 hrR, hne⟩))
          simp [hsF, hsa, ih_rest src hsF hsa, hsil]
    · simp only [SyncProtocol.state]
      refine congrArg₂ _ (ih_rest i hiF hi_a) (funext fun src => ?_)
      by_cases hsF : src ∈ F₂
      · by_cases hsA : src ∈ A <;>
          simp [hsF, hsA, show src ≠ a_star from fun h => ha_not (h ▸ hsF), adv₂, syncIsolatedAdv,
            show r < R from hrR, hi_a]
      · rcases eq_or_ne src a_star with rfl | hsa
        · simp [hsF, ha_star, ih_a, syncSilentAdv]
        · simp [hsF, hnotA hsF hsa, ih_rest src hsF hsa]

private lemma dolevReischuk_lb_core {V : Type*} [Fintype P] [Nontrivial V]
    (π : SyncProtocol P V V S M) (silent : M) {t R : ℕ} (ht : t + 2 ≤ Fintype.card P)
    {U : Finset P} (hU : t + 1 ≤ U.card)
    (hcontra : ∀ (A : Finset P) (v₀ v_in : V), A ⊆ U → A.card ≤ t →
      ∀ a_star ∈ A, a_star ∉ syncIsolatedSet π silent A v₀ v_in R a_star →
        (syncIsolatedSet π silent A v₀ v_in R a_star).card ≤ t →
        ∀ h ∉ syncIsolatedSet π silent A v₀ v_in R a_star, h ∉ A → h ≠ a_star →
          v_in = silentDecision π silent a_star v₀ R) :
    ∃ (A : Finset P) (v₀ v_in : V), A ⊆ U ∧ A.card ≤ t ∧
      (t + 1) ^ 2 / 4 ≤
        honestMessagesSent π silent A (syncSilentAdv π silent v₀) (fun _ => v_in) R := by
  classical
  obtain ⟨v₀, v₁, hv_ne⟩ := exists_pair_ne V
  by_cases ht0 : t = 0
  · exact ⟨∅, v₀, v₀, empty_subset _, by simp, by simp [ht0]⟩
  let S₀ := U.filter fun a => silentDecision π silent a v₀ R = v₀
  obtain ⟨v_in, S, hSU, hScard, hSne⟩ : ∃ (v_in : V) (S : Finset P),
      S ⊆ U ∧ (t + 1) / 2 ≤ S.card ∧ ∀ a ∈ S, silentDecision π silent a v₀ R ≠ v_in := by
    by_cases h : (t + 1) / 2 ≤ S₀.card
    · exact ⟨v₁, S₀, filter_subset _ _, h, fun a ha heq =>
        hv_ne ((mem_filter.1 ha).2.symm.trans heq)⟩
    · have : (U \ S₀).card + S₀.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      exact ⟨v₀, U \ S₀, sdiff_subset, by omega, fun a ha heq =>
        (mem_sdiff.1 ha).2 (mem_filter.2 ⟨(mem_sdiff.1 ha).1, heq⟩)⟩
  obtain ⟨A, hAS, hA_card⟩ := exists_subset_card_eq hScard
  refine ⟨A, v₀, v_in, hAS.trans hSU, by omega, by_contra fun hlt => ?_⟩
  have hprod : (t + 1) ^ 2 / 4 = A.card * (t - A.card + 1) := by
    set r := (t + 1) % 2
    have hsq : (t + 1) ^ 2 = 4 * (A.card * (t - A.card + 1)) + r ^ 2 := by
      rw [show t + 1 = 2 * A.card + r by omega, show t - A.card + 1 = A.card + r by omega]
      ring
    have hr : r = 0 ∨ r = 1 := Nat.mod_two_eq_zero_or_one (t + 1)
    rcases hr with hr | hr <;> simp only [hr] at hsq <;> omega
  have hsum : ∑ a ∈ A, (syncIsolatedIn π silent A v₀ v_in R a).card ≤
      honestMessagesSent π silent A (syncSilentAdv π silent v₀) (fun _ => v_in) R := by
    refine le_trans ?_ (sum_le_sum fun r _ => sum_le_sum fun j hj =>
      sum_le_sum_of_subset_of_nonneg
        (fun a ha => mem_erase.2 ⟨fun h => (mem_sdiff.1 hj).2 (h ▸ ha), mem_univ a⟩)
        fun _ _ _ => Nat.zero_le _)
    simp_rw [sum_comm (s := univ \ A)]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [card_eq_sum_ones, syncIsolatedIn, sum_filter]
    refine (sum_le_sum fun j _ => ?_).trans_eq sum_comm
    split_ifs with hj
    · obtain ⟨r, hr, hne⟩ := hj
      exact le_trans (by simp [hne]) (single_le_sum (fun _ _ => Nat.zero_le _) hr)
    · exact Nat.zero_le _
  obtain ⟨a_star, ha_star, ha_lt⟩ := exists_lt_of_sum_lt
    (show ∑ a ∈ A, (syncIsolatedIn π silent A v₀ v_in R a).card < ∑ _a ∈ A, (t - A.card + 1) by
      simpa [sum_const] using hsum.trans_lt (hprod ▸ not_le.1 hlt))
  have hF₂_card : (syncIsolatedSet π silent A v₀ v_in R a_star).card ≤ t := by
    finset_card [syncIsolatedSet]
  obtain ⟨h, -, hh⟩ : ∃ h ∈ (univ : Finset P),
      h ∉ insert a_star (syncIsolatedSet π silent A v₀ v_in R a_star) := by finset_card
  simp only [mem_insert, not_or] at hh
  exact hSne a_star (hAS ha_star) (hcontra A v₀ v_in (hAS.trans hSU) (by omega) a_star ha_star
    (notMem_syncIsolatedSet_self π silent v₀ v_in R ha_star) hF₂_card h hh.2
    (fun hA => hh.2 (mem_syncIsolatedSet_of_mem_A π silent v₀ v_in R hA hh.1)) hh.1).symm

end SharedSyncIsolation

/-! ### General-Omission Broadcast Model and Fixed-Round `Ω(t²)` Lower Bound -/

section OmissionBroadcastLB

open Finset

variable {P In Out V S M : Type*} [DecidableEq P]

/-- General-omission fault mask on `P`: at step `r`, a faulty process `j ∈ F` may omit receiving
from `src ≠ j` (`omitRecv r j src = true`, observing `silent` instead) and may omit sending to
`dst ≠ j` (`omitSend r j dst = true`, delivering `silent` instead), while otherwise executing its
honest protocol transitions faithfully. -/
structure OmissionFault (P : Type*) where
  /-- Whether faulty receiver `j` drops the incoming message from `src ≠ j` in step `r`. -/
  omitRecv : ℕ → P → P → Bool
  /-- Whether faulty sender `j` drops the outgoing message to `dst ≠ j` in step `r`. -/
  omitSend : ℕ → P → P → Bool

/-- Local state of process `i` after `r` rounds under general-omission fault set `F` and mask `om`
(inter-process links `src ≠ i` may be omitted by a faulty sender or receiver; local self-messages
`src = i` are never omitted). -/
@[expose] def omissionState (π : SyncProtocol P In Out S M) (silent : M)
    (F : Finset P) (om : OmissionFault P) (x : P → In) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i =>
    let σ := omissionState π silent F om x r
    π.update r i (σ i) fun src =>
      if src = i then π.send r i (σ i) i
      else if i ∈ F ∧ om.omitRecv r i src then silent
      else if src ∈ F ∧ om.omitSend r src i then silent
      else π.send r src (σ src) i

/-- Point-to-point adversary message table induced by general-omission fault `(F, om)` for feeding
into `SyncProtocol.state` and `honestMessagesSent`. -/
@[expose] def omissionAdv (π : SyncProtocol P In Out S M) (silent : M)
    (F : Finset P) (om : OmissionFault P) (x : P → In) : ℕ → P → P → M :=
  fun r j i =>
    if om.omitSend r j i then silent
    else π.send r j (omissionState π silent F om x r j) i

/-- `π` solves fixed-round synchronous broadcast over arbitrary message type `M` against up to `t`
general-omission faults (`OmissionFault`) in `R` rounds with broadcaster `dealer` and designated
`silent : M` message. Only `dealer` receives the broadcast input (`nonDealerInit`). -/
structure SolvesOmissionBroadcast (π : SyncProtocol P V V S M) (silent : M) (dealer : P)
    (t R : ℕ) : Prop where
  /-- Only `dealer` receives the broadcast input; non-dealer initial states ignore the input. -/
  nonDealerInit : ∀ i ≠ dealer, ∀ v₁ v₂, π.init i v₁ = π.init i v₂
  /-- Agreement: all honest processes decide the same value after `R` rounds. -/
  agreement : ∀ F : Finset P, F.card ≤ t → ∀ (om : OmissionFault P) (v : V),
    ∀ i ∉ F, ∀ j ∉ F,
      π.output i (omissionState π silent F om (fun _ => v) R i) =
        π.output j (omissionState π silent F om (fun _ => v) R j)
  /-- Validity: if `dealer` is honest, all honest processes decide `v` after `R` rounds. -/
  validity : ∀ F : Finset P, F.card ≤ t → dealer ∉ F → ∀ (om : OmissionFault P) (v : V),
    ∀ i ∉ F, π.output i (omissionState π silent F om (fun _ => v) R i) = v

/-- On every honest process `i ∉ F`, running `π.state` against `omissionAdv` matches
`omissionState` at every round. -/
theorem state_omissionAdv_eq_omissionState (π : SyncProtocol P In Out S M) (silent : M)
    (F : Finset P) (om : OmissionFault P) (x : P → In) :
    ∀ r, ∀ i ∉ F,
      π.state F (omissionAdv π silent F om x) x r i = omissionState π silent F om x r i
  | 0, _, _ => rfl
  | r + 1, i, hi => by
    simp only [SyncProtocol.state, omissionState,
      state_omissionAdv_eq_omissionState π silent F om x r i hi]
    refine congrArg _ (funext fun src => ?_)
    by_cases hsi : src = i
    · subst hsi
      simp [hi, state_omissionAdv_eq_omissionState π silent F om x r src hi]
    · by_cases hsF : src ∈ F
      · simp [hsi, hi, hsF, omissionAdv]
      · simp [hsi, hi, hsF, state_omissionAdv_eq_omissionState π silent F om x r src hsF]

private def receiveOnlyOmission : OmissionFault P where
  omitRecv _ _ _ := true
  omitSend _ _ _ := false

private def isolatedOmission (A : Finset P) (R : ℕ) (a_star : P) : OmissionFault P where
  omitRecv _ j _ := decide (j ∈ A.erase a_star)
  omitSend r _ dst := decide (r < R ∧ dst = a_star)

private lemma omissionState_receiveOnly (π : SyncProtocol P V V S M) (silent : M) {dealer : P}
    (hnd : ∀ i ≠ dealer, ∀ v₁ v₂, π.init i v₁ = π.init i v₂)
    {A : Finset P} (hAd : dealer ∉ A) (v₀ v_in : V) :
    ∀ r, (∀ j ∈ A, omissionState π silent A receiveOnlyOmission (fun _ => v_in) r j =
        silentTrace π silent j v₀ r) ∧
      (∀ i ∉ A, omissionState π silent A receiveOnlyOmission (fun _ => v_in) r i =
        π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r i)
  | 0 => ⟨fun j hj => hnd j (fun h => hAd (h ▸ hj)) v_in v₀, fun _ _ => rfl⟩
  | r + 1 => by
    obtain ⟨ihA, ihNot⟩ := omissionState_receiveOnly π silent hnd hAd v₀ v_in r
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · simp only [omissionState, silentTrace, ihA j hj]
      refine congrArg _ (funext fun src => ?_)
      by_cases hsj : src = j <;> simp [hsj, hj, receiveOnlyOmission]
    · simp only [omissionState, SyncProtocol.state, ihNot i hi]
      refine congrArg _ (funext fun src => ?_)
      rcases eq_or_ne src i with rfl | hsi
      · simp [hi]
      · by_cases hsA : src ∈ A
        · have hnr : ¬(i ∈ A ∧ (receiveOnlyOmission (P := P)).omitRecv r i src = true) := by
            simp [hi]
          simp only [hsi, hnr, hsA, ↓reduceIte]
          rw [ihA src hsA]
          rfl
        · simp [hsi, hi, hsA, ihNot src hsA]

private lemma omissionState_isolated [Fintype P] (π : SyncProtocol P V V S M) (silent : M)
    {dealer : P} (hnd : ∀ i ≠ dealer, ∀ v₁ v₂, π.init i v₁ = π.init i v₂)
    {A : Finset P} (hAd : dealer ∉ A) (v₀ v_in : V) {R : ℕ} {a_star : P} (ha_star : a_star ∈ A) :
    let F₂ := syncIsolatedSet π silent A v₀ v_in R a_star
    let om₂ := isolatedOmission A R a_star
    ∀ r ≤ R,
      omissionState π silent F₂ om₂ (fun _ => v_in) r a_star =
        silentTrace π silent a_star v₀ r ∧
      (∀ j ∈ A.erase a_star, omissionState π silent F₂ om₂ (fun _ => v_in) r j =
        silentTrace π silent j v₀ r) ∧
      (∀ p ∉ A, omissionState π silent F₂ om₂ (fun _ => v_in) r p =
        π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r p) := by
  intro F₂ om₂ r hrR
  classical
  have ha_not : a_star ∉ F₂ := notMem_syncIsolatedSet_self π silent v₀ v_in R ha_star
  induction r with
  | zero =>
    exact ⟨hnd a_star (fun h => hAd (h ▸ ha_star)) v_in v₀,
      fun j hj => hnd j (fun h => hAd (h ▸ (mem_erase.1 hj).2)) v_in v₀, fun _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨ih_a, ih_er, ih_notA⟩ := ih (Nat.le_of_succ_le hrR)
    refine ⟨?_, fun j hj => ?_, fun p hp => ?_⟩
    · simp only [omissionState, silentTrace, ih_a]
      refine congrArg _ (funext fun src => ?_)
      rcases eq_or_ne src a_star with rfl | hsa
      · simp
      · by_cases hsF : src ∈ F₂
        · simp [hsa, ha_not, hsF, om₂, isolatedOmission, show r < R from hrR]
        · have hsNotA : src ∉ A :=
            fun h => hsF (mem_syncIsolatedSet_of_mem_A π silent v₀ v_in R h hsa)
          have hsil : π.send r src (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r src)
              a_star = silent := by_contra fun hne => hsF (mem_union_right _ (mem_filter.2
            ⟨mem_sdiff.2 ⟨mem_univ _, hsNotA⟩, r, mem_range.2 hrR, hne⟩))
          simp [hsa, ha_not, hsF, ih_notA src hsNotA, hsil]
    · have hjF : j ∈ F₂ := Finset.mem_union_left _ hj
      have ⟨hja, hjA⟩ := mem_erase.1 hj
      simp only [omissionState, silentTrace, ih_er j hj]
      refine congrArg _ (funext fun src => ?_)
      by_cases hsj : src = j <;> simp [hsj, hjF, hja, hjA, om₂, isolatedOmission]
    · have hp_a : p ≠ a_star := fun h => hp (h ▸ ha_star)
      simp only [omissionState, SyncProtocol.state, ih_notA p hp]
      refine congrArg _ (funext fun src => ?_)
      rcases eq_or_ne src p with rfl | hsp
      · simp [hp]
      · have hnr : ¬(p ∈ F₂ ∧ om₂.omitRecv r p src = true) := by
          simp [om₂, isolatedOmission, hp]
        have hns : ¬(src ∈ F₂ ∧ om₂.omitSend r src p = true) := by
          simp [om₂, isolatedOmission, hp_a]
        simp only [hsp, hnr, hns, ↓reduceIte]
        by_cases hsA : src ∈ A
        · simp only [hsA, ↓reduceIte]
          rcases eq_or_ne src a_star with rfl | hsa
          · rw [ih_a]
            rfl
          · rw [ih_er src (mem_erase.2 ⟨hsa, hsA⟩)]
            rfl
        · simp only [hsA, ↓reduceIte, ih_notA src hsA]

/-- **Fixed-Round General-Omission Broadcast `Ω(t²)` Message Lower Bound** (intermediate fixed-round
step motivated by [Dolev and Reischuk][DolevReischuk1985]): for any `[Nontrivial V]`, arbitrary
message type `M` with designated `silent : M`, and deterministic `SyncProtocol P V V S M` solving
broadcast against up to `t` general-omission (`OmissionFault`) faults in `R` rounds on `n ≥ t + 2`
processes, there exist a faulty coalition `F` (`F.card ≤ t`, `dealer ∉ F`), a pure receive-omission
fault `om` (`∀ r j i, om.omitSend r j i = false`), and a dealer input `v` forcing honest processes
to send at least `(t + 1) ^ 2 / 4` inter-process (`i ≠ j`) non-`silent` messages.

Because `SolvesOmissionBroadcast` requires resilience only to send/receive omissions over arbitrary
`M`, this bound applies simultaneously to protocols using nested cryptographic signature chains,
round/phase tags, recipient-bound payloads, and private channels. -/
theorem dolevReischuk_omissionBroadcast_message_lb [Fintype P] [Nontrivial V]
    (π : SyncProtocol P V V S M) (silent : M) (dealer : P) {t R : ℕ}
    (hsol : SolvesOmissionBroadcast π silent dealer t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (om : OmissionFault P) (v : V),
      F.card ≤ t ∧ dealer ∉ F ∧ (∀ r j i, om.omitSend r j i = false) ∧
      (t + 1) ^ 2 / 4 ≤
        honestMessagesSent π silent F (omissionAdv π silent F om (fun _ => v)) (fun _ => v) R := by
  obtain ⟨A, v₀, v_in, hAU, hA_le, hmsg⟩ := dolevReischuk_lb_core π silent (R := R) ht
    (U := univ.erase dealer) (by finset_card)
    fun A v₀ v_in hAU hA_le a_star ha_star ha_not hF₂ h hhF₂ hhA hha => by
      have hAd : dealer ∉ A := fun h => (mem_erase.1 (hAU h)).1 rfl
      have hval := hsol.validity A hA_le hAd receiveOnlyOmission v_in h hhA
      have hagree := hsol.agreement _ hF₂ (isolatedOmission A R a_star) v_in h hhF₂ a_star ha_not
      have hsim1 := (omissionState_receiveOnly π silent hsol.nonDealerInit hAd v₀ v_in R).2 h hhA
      have hsim2 := omissionState_isolated π silent hsol.nonDealerInit hAd v₀ v_in ha_star R le_rfl
      rw [hsim1] at hval
      rw [hsim2.2.2 h hhA, hsim2.1] at hagree
      exact hval.symm.trans hagree
  have hAd : dealer ∉ A := fun h => (mem_erase.1 (hAU h)).1 rfl
  have hmsg_eq : honestMessagesSent π silent A
      (omissionAdv π silent A receiveOnlyOmission (fun _ => v_in)) (fun _ => v_in) R =
      honestMessagesSent π silent A (syncSilentAdv π silent v₀) (fun _ => v_in) R := by
    classical
    refine sum_congr rfl fun r _ => sum_congr rfl fun j hj => sum_congr rfl fun i _ => ?_
    have hjA : j ∉ A := (mem_sdiff.1 hj).2
    rw [state_omissionAdv_eq_omissionState π silent A receiveOnlyOmission (fun _ => v_in) r j hjA,
      (omissionState_receiveOnly π silent hsol.nonDealerInit hAd v₀ v_in r).2 j hjA]
  exact ⟨A, receiveOnlyOmission, v_in, hA_le, hAd, fun _ _ _ => rfl, hmsg_eq ▸ hmsg⟩

end OmissionBroadcastLB

/-! ### Authenticated Broadcast Fixed-Round `Ω(t²)` Corollary -/

section AuthBroadcastLB

open Finset

variable {P V S : Type*} [Fintype P] [DecidableEq P] {dealer : P}

omit [Fintype P] in
/-- View an `AuthProtocol` as a `SyncProtocol` over `List (SignedChain P V)` with silent message
`[]`. -/
@[expose] def AuthProtocol.toSyncProtocol (π : AuthProtocol P V S dealer) :
    SyncProtocol P V V S (List (SignedChain P V)) where
  init i v := if i = dealer then π.initDealer v else π.initOther i
  send := π.send
  update := π.update
  output := π.output

omit [Fintype P] in
private lemma toSyncProtocol_state_eq (π : AuthProtocol P V S dealer)
    (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V) :
    ∀ r i, π.toSyncProtocol.state F adv (fun _ => input) r i = π.state F adv input r i
  | 0, _ => rfl
  | r + 1, i => congrArg₂ _ (toSyncProtocol_state_eq π F adv input r i) (funext fun src => by
      simp only [AuthProtocol.selectMsg, toSyncProtocol_state_eq π F adv input r]
      rfl)

private lemma honestAuthNonemptySends_eq_honestMessagesSent (π : AuthProtocol P V S dealer)
    (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    honestAuthNonemptySends π F adv input R =
      honestMessagesSent π.toSyncProtocol [] F adv (fun _ => input) R :=
  sum_congr rfl fun r _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [toSyncProtocol_state_eq]
    cases h : π.send r j (π.state F adv input r j) i <;> simp [AuthProtocol.toSyncProtocol, h]

omit [Fintype P] in
private def omissionViewAdv (π : AuthProtocol P V S dealer) (F : Finset P) (om : OmissionFault P)
    (v : V) (j : P) : ℕ → P → P → List (SignedChain P V) :=
  fun r src dst =>
    if j ∈ F ∧ om.omitRecv r j src then []
    else if src ∈ F ∧ om.omitSend r src j then []
    else π.send r src (omissionState π.toSyncProtocol [] F om (fun _ => v) r src) dst

private lemma omissionState_eq_single_view (π : AuthProtocol P V S dealer) (F : Finset P)
    (om : OmissionFault P) (v : V) (j : P) :
    ∀ r, omissionState π.toSyncProtocol [] F om (fun _ => v) r j =
      π.state (univ.erase j) (omissionViewAdv π F om v j) v r j
  | 0 => rfl
  | r + 1 => by
    simp only [omissionState, AuthProtocol.state, omissionState_eq_single_view π F om v j r]
    refine congrArg _ (funext fun src => ?_)
    by_cases hsj : src = j
    · subst hsj
      simp [AuthProtocol.selectMsg, AuthProtocol.toSyncProtocol]
    · simp [AuthProtocol.selectMsg, AuthProtocol.toSyncProtocol, hsj, omissionViewAdv]

omit [Fintype P] in
private lemma omissionState_signers_provenance [Finite P] (π : AuthProtocol P V S dealer)
    (hws : π.WellSigned) (F : Finset P) (om : OmissionFault P) (v : V) :
    ∀ (r : ℕ) (j dst : P) (c : SignedChain P V),
      c ∈ π.send r j (omissionState π.toSyncProtocol [] F om (fun _ => v) r j) dst →
      ∀ k ∈ c.signers, k ∉ F →
        ∃ r', (r' < r ∨ (r' = r ∧ j = k)) ∧ ∃ dst' : P,
          ∃ c' ∈ π.send r' k (omissionState π.toSyncProtocol [] F om (fun _ => v) r' k) dst',
            c'.value = c.value ∧ k ∈ c'.signers := fun r =>
  Nat.strong_induction_on r fun r ih j dst c hc k hk hkF => by
    let := Fintype.ofFinite P
    rcases eq_or_ne k j with rfl | hkj
    · exact ⟨r, Or.inr ⟨rfl, rfl⟩, dst, c, hc, rfl, hk⟩
    · have hc' : c ∈ π.send r j (π.state (univ.erase j) (omissionViewAdv π F om v j) v r j) dst :=
        omissionState_eq_single_view π F om v j r ▸ hc
      obtain ⟨r₁, hr₁, src, c₀, hc₀, hval₀, hk₀⟩ :=
        hws (univ.erase j) (omissionViewAdv π F om v j) v r j dst c hc' k hk hkj
      have hc₀_send : c₀ ∈ π.send r₁ src
          (omissionState π.toSyncProtocol [] F om (fun _ => v) r₁ src) j := by
        unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hc₀
        by_cases hsj : src = j
        · subst hsj
          simpa [omissionState_eq_single_view π F om v src r₁] using hc₀
        · simp only [mem_erase.2 ⟨hsj, mem_univ _⟩, ↓reduceIte] at hc₀
          dsimp only [omissionViewAdv] at hc₀
          split_ifs at hc₀ <;> first | simp at hc₀ | exact hc₀
      obtain ⟨r', hr', dst', c', hc', hval', hk'⟩ := ih r₁ hr₁ src j c₀ hc₀_send k hk₀ hkF
      exact ⟨r', Or.inl (by omega), dst', c', hc', hval'.trans hval₀, hk'⟩

omit [Fintype P] in
/-- Every general-omission adversary on a well-signed `AuthProtocol` is `Unforgeable`. -/
theorem omissionAdv_unforgeable [Finite P] (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    (F : Finset P) (om : OmissionFault P) (v : V) :
    π.Unforgeable F v (omissionAdv π.toSyncProtocol [] F om (fun _ => v)) :=
  fun r j hjF i c hc k hk hkF => by
    dsimp only [omissionAdv, AuthProtocol.toSyncProtocol] at hc
    split_ifs at hc with hs
    · simp at hc
    · obtain ⟨r', hr', dst', c', hc', hval', hk'⟩ :=
        omissionState_signers_provenance π hws F om v r j i c hc k hk hkF
      have hr_lt : r' < r := hr'.elim id fun ⟨_, hjk⟩ => absurd (hjk ▸ hjF) hkF
      have hst : omissionState π.toSyncProtocol [] F om (fun _ => v) r' k =
          π.state F (omissionAdv π.toSyncProtocol [] F om (fun _ => v)) v r' k := by
        rw [← toSyncProtocol_state_eq, state_omissionAdv_eq_omissionState _ _ _ _ _ r' k hkF]
      exact ⟨r', hr_lt, dst', c', hst ▸ hc', hval', hk'⟩

omit [Fintype P] in
/-- Every `AuthProtocol` solving authenticated Byzantine broadcast (`SolvesAuthenticatedBroadcast`)
in particular solves general-omission broadcast (`SolvesOmissionBroadcast`). -/
theorem AuthProtocol.solvesOmissionBroadcast_of_solvesAuthenticatedBroadcast [Finite P]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) :
    SolvesOmissionBroadcast π.toSyncProtocol [] dealer t R where
  nonDealerInit i hi _ _ := by simp [AuthProtocol.toSyncProtocol, hi]
  agreement F hF om v i hi j hj := by
    have hunf := omissionAdv_unforgeable π hsol.wellSigned F om v
    have hagree := hsol.agreement F hF _ v hunf i hi j hj
    simp only [AuthProtocol.decision, ← toSyncProtocol_state_eq,
      state_omissionAdv_eq_omissionState _ _ _ _ _ R i hi,
      state_omissionAdv_eq_omissionState _ _ _ _ _ R j hj] at hagree
    exact hagree
  validity F hF hFd om v i hi := by
    have hunf := omissionAdv_unforgeable π hsol.wellSigned F om v
    have hval := hsol.validity F hF hFd _ v hunf i hi
    simp only [AuthProtocol.decision, ← toSyncProtocol_state_eq,
      state_omissionAdv_eq_omissionState _ _ _ _ _ R i hi] at hval
    exact hval

/-- Intermediate `AuthProtocol` corollary of `dolevReischuk_omissionBroadcast_message_lb` (motivated
by [Dolev and Reischuk][DolevReischuk1985]; falls short of the general authenticated lower bound on
its own because `hsol : π.SolvesAuthenticatedBroadcast t R` places `AuthProtocol.Unforgeable` in
hypothesis position, restricting `π` to `List (SignedChain P V)` payloads resilient to
value-only signature splicing and eavesdropping across arbitrary `dst : P` — see
`dolevReischuk_omissionBroadcast_message_lb` for the model-general omission-resilient lower bound):
for any `[Nontrivial V]` and `AuthProtocol P V S dealer` solving authenticated broadcast against `t`
faults in `R` rounds on `n ≥ t + 2` processes, there exist a faulty coalition `F` (`F.card ≤ t`,
`dealer ∉ F`), a pure receive-omission fault `om` (`∀ r j i, om.omitSend r j i = false`), and a
dealer input `v` whose induced unforgeable omission adversary forces at least `(t + 1) ^ 2 / 4`
honest inter-process (`i ≠ j`) non-empty sends and signed chains. -/
theorem dolevReischuk_authBroadcast_message_lb [Nontrivial V]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ dealer ∉ F ∧
        (∃ om : OmissionFault P, (∀ r j i, om.omitSend r j i = false) ∧
          adv = omissionAdv π.toSyncProtocol [] F om (fun _ => v)) ∧
        π.Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ honestAuthNonemptySends π F adv v R ∧
        (t + 1) ^ 2 / 4 ≤ π.correctMessagesSent F adv v R := by
  obtain ⟨F, om, v, hF, hFd, hnoSend, hmsg⟩ :=
    dolevReischuk_omissionBroadcast_message_lb π.toSyncProtocol [] dealer
      (π.solvesOmissionBroadcast_of_solvesAuthenticatedBroadcast hsol) ht
  let adv := omissionAdv π.toSyncProtocol [] F om (fun _ => v)
  rw [← honestAuthNonemptySends_eq_honestMessagesSent] at hmsg
  exact ⟨F, adv, v, hF, hFd, ⟨om, hnoSend, rfl⟩,
    omissionAdv_unforgeable π hsol.wellSigned F om v,
    hmsg, hmsg.trans (honestAuthNonemptySends_le_correctMessagesSent π F adv v R)⟩

end AuthBroadcastLB

/-! ### Byzantine Agreement Fixed-Round `Ω(t²)` Lower Bound -/

section ByzantineAgreementLB

variable {P V S M : Type*} [Fintype P] [DecidableEq P]

/-- **Fixed-Round Byzantine Agreement `Ω(t²)` Message Lower Bound**: for any `[Nontrivial V]`,
`SyncProtocol P V V S M` solving Byzantine agreement against up to `t` faults in a fixed number of
rounds `R` on `n ≥ t + 2` processes, and any designated `silent : M` message, there exist a faulty
coalition `F` (`F.card ≤ t`), an omission/silent-trace adversary `adv`, and an input profile `x`
forcing honest processes to emit at least `(t + 1) ^ 2 / 4` inter-process (`i ≠ j`) non-`silent`
point-to-point messages.

This is an intermediate fixed-round step motivated by [Dolev and Reischuk][DolevReischuk1985]; it
fixes the decision round `R` and proves the `(t + 1) ^ 2 / 4` honest message bound rather than the
paper's `Ω(nt)` unauthenticated message bound under arbitrary termination. -/
theorem dolevReischuk_byzantineAgreement_message_lb [Nontrivial V]
    (π : SyncProtocol P V V S M) (silent : M) {t R : ℕ}
    (hsol : π.SolvesByzantineAgreement t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → M) (x : P → V),
      F.card ≤ t ∧ (t + 1) ^ 2 / 4 ≤ honestMessagesSent π silent F adv x R := by
  obtain ⟨A, v₀, v_in, -, hA_le, hmsg⟩ := dolevReischuk_lb_core π silent (R := R) ht
    (U := Finset.univ) (by finset_card)
    fun A v₀ v_in _ hA_le a_star ha_star ha_not hF₂ h hhF₂ hhA hha => by
      have hsim := sync_isolated_sim π silent v₀ v_in ha_star R le_rfl
      have hval := hsol.validity A hA_le (syncSilentAdv π silent v₀) (fun _ => v_in) v_in
        (fun _ _ => rfl) h hhA
      have hagree := hsol.agreement _ hF₂ (syncIsolatedAdv π silent A v₀ v_in R a_star)
        (fun i => if i = a_star then v₀ else v_in) h hhF₂ a_star ha_not
      simp only [SyncProtocol.decision] at hval hagree
      simpa [silentDecision, hsim.2 h hhF₂ hha, hval, hsim.1] using hagree
  exact ⟨A, syncSilentAdv π silent v₀, fun _ => v_in, hA_le, hmsg⟩

end ByzantineAgreementLB

/-! ### Simultaneous Tightness vs. Dolev–Strong -/

/-- **Fixed-Round `Ω(t²)` Lower Bound vs. Dolev–Strong `O(n²)` Upper Bound**: for `R ≥ t + 1`,
`n ≥ t + 2`, and any `[DecidableEq V] [Nontrivial V]`, `dolevStrong` simultaneously satisfies the
`(t + 1) ^ 2 / 4` lower bound and the `2 * (n - F.card) * (n - 1)` upper bound on the same
execution `(F, adv, v)`. -/
theorem dolevReischuk_vs_dolevStrong_tight {P V : Type*} [Fintype P] [LinearOrder P]
    [DecidableEq V] [Nontrivial V] (dealer : P) (v₀ : V) {t R : ℕ}
    (hR : t + 1 ≤ R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ (dolevStrong P V dealer v₀ t).Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ (dolevStrong P V dealer v₀ t).correctMessagesSent F adv v R ∧
        (dolevStrong P V dealer v₀ t).correctMessagesSent F adv v R ≤
          2 * (Fintype.card P - F.card) * (Fintype.card P - 1) := by
  have hsol := dolevStrong_solvesAuthenticatedBroadcast (P := P) (V := V) dealer v₀ t hR
  obtain ⟨F, adv, v, hF, _, _, hunf, _, hlb⟩ := dolevReischuk_authBroadcast_message_lb _ hsol ht
  exact ⟨F, adv, v, hF, hunf, hlb, dolevStrong_correctMessagesSent_le dealer v₀ t F adv v R⟩

end Cslib.Distributed.Byzantine
