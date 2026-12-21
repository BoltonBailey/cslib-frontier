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
# Fixed-Round Quadratic (`Ω(t²)`) Message Lower Bounds for Byzantine Broadcast and Agreement

This module formalizes an intermediate fixed-round step motivated by
[Dolev and Reischuk][DolevReischuk1985]: any deterministic synchronous protocol solving
authenticated Byzantine broadcast (`AuthProtocol`) or unauthenticated Byzantine agreement
(`SyncProtocol`) over a nontrivial value domain `V` against up to `t` faults in a fixed number of
rounds `R` on `n ≥ t + 2` processes admits an adversary of size at most `t` that forces at least
`(t + 1) ^ 2 / 4` honest inter-process (`i ≠ j`) point-to-point transmissions.

## Scope relative to Dolev–Reischuk (1985)

* **Fixed decision round `R`:** matching `Cslib.Distributed.Byzantine.Basic` and `DolevStrong`,
  termination is fixed at round `R` rather than arbitrary or early-stopping termination.
* **`Ω(t²)` honest inter-process message bound:** both lower bounds establish the quadratic
  `(t + 1) ^ 2 / 4` honest inter-process (`i ≠ j`) message lower bound using only omission /
  silent-trace isolation faults (without cryptographic or silence-on-false assumptions). They do
  not formalize the paper's `Ω(n + t²)` authenticated message bound, `Ω(nt)` signature bound, or
  `Ω(nt)` unauthenticated message bound.
* **Registration status:** this module is an intermediate fixed-round step; primary-source
  locator verification against the published journal PDF of [Dolev and Reischuk][DolevReischuk1985]
  and `register_result` registration remain open.

## Main definitions

* `Cslib.Distributed.Byzantine.honestMessagesSent`: total inter-process (`i ≠ j`) non-`silent`
  point-to-point messages emitted by honest processes in `SyncProtocol` over `R` rounds.
* `Cslib.Distributed.Byzantine.honestAuthNonemptySends`: total inter-process (`i ≠ j`) honest
  `(round, sender, target)` triples emitting at least one `SignedChain` in `AuthProtocol`.

## Main results

* `Cslib.Distributed.Byzantine.honestAuthNonemptySends_le_correctMessagesSent`: non-empty honest
  inter-process sends are bounded above by `AuthProtocol.correctMessagesSent`.
* `Cslib.Distributed.Byzantine.dolevReischuk_authBroadcast_message_lb`: fixed-round
  `(t + 1) ^ 2 / 4` lower bound on honest inter-process non-empty sends and signed chains for
  `AuthProtocol P V S dealer` with `[Nontrivial V]` and `n ≥ t + 2`.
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

/-! ### Authenticated Broadcast Fixed-Round `Ω(t²)` Lower Bound -/

section AuthBroadcastLB

open Finset

variable {P V S : Type*} [Fintype P] [DecidableEq P] {dealer : P}

omit [Fintype P] in
private def AuthProtocol.toSyncProtocol (π : AuthProtocol P V S dealer) :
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

private lemma state_erase_eq_silentTrace (π : AuthProtocol P V S dealer)
    {j : P} (hj : j ≠ dealer) (v₀ : V) :
    ∀ r, π.state (univ.erase j) (fun _ _ _ => []) v₀ r j =
      silentTrace π.toSyncProtocol [] j v₀ r
  | 0 => by simp [AuthProtocol.state, silentTrace, AuthProtocol.toSyncProtocol, hj]
  | r + 1 => congrArg₂ _ (state_erase_eq_silentTrace π hj v₀ r) (funext fun src => by
      by_cases hsrc : src = j <;> simp [AuthProtocol.selectMsg, AuthProtocol.toSyncProtocol, hsrc,
        state_erase_eq_silentTrace π hj v₀ r])

omit [Fintype P] in
private lemma silentTrace_signers_eq [Finite P] (π : AuthProtocol P V S dealer)
    (hws : π.WellSigned) {j : P} (hj : j ≠ dealer) (v₀ : V) :
    ∀ (r : ℕ) (dst : P) (c : SignedChain P V),
      c ∈ π.send r j (silentTrace π.toSyncProtocol [] j v₀ r) dst → ∀ k ∈ c.signers, k = j :=
  letI := Fintype.ofFinite P
  fun r => Nat.strong_induction_on r fun r ih dst c hc k hk => by_contra fun hkj => by
    obtain ⟨r', hr', src, c₀, hc₀, -, hk₀⟩ := hws (univ.erase j) (fun _ _ _ => []) v₀ r j
      dst c (state_erase_eq_silentTrace π hj v₀ r ▸ hc) k hk hkj
    rcases eq_or_ne src j with rfl | hsrc
    · exact hkj (ih r' hr' src c₀ (by
        simpa [AuthProtocol.receivedAt, AuthProtocol.selectMsg,
          state_erase_eq_silentTrace π hj v₀ r'] using hc₀) k hk₀)
    · simp [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hsrc] at hc₀

omit [Fintype P] in
private lemma auth_receivedAt_provenance [Finite P] (π : AuthProtocol P V S dealer)
    (hws : π.WellSigned) {A : Finset P} (hAd : dealer ∉ A) (v₀ v_in : V) :
    let adv₁ := syncSilentAdv π.toSyncProtocol [] v₀
    ∀ (r : ℕ) (src dst : P) (c : SignedChain P V),
      c ∈ π.receivedAt A adv₁ v_in r src dst → ∀ k ∈ c.signers,
        ∃ r' ≤ r, ∃ dst' : P, ∃ c' ∈ π.receivedAt A adv₁ v_in r' k dst',
          c'.value = c.value ∧ k ∈ c'.signers := fun r =>
  Nat.strong_induction_on r fun r ih src dst c hrec k hk => by
    have hrec' := hrec
    unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hrec
    split_ifs at hrec with hsrc
    · obtain rfl := silentTrace_signers_eq π hws (fun h => hAd (h ▸ hsrc)) v₀ r dst c hrec k hk
      exact ⟨r, le_rfl, dst, c, hrec', rfl, hk⟩
    · rcases eq_or_ne k src with rfl | hksrc
      · exact ⟨r, le_rfl, dst, c, hrec', rfl, hk⟩
      · obtain ⟨r₁, hr₁, src₁, c₀, hc₀, hval, hk₀⟩ := hws A _ v_in r src dst c hrec k hk hksrc
        obtain ⟨r', hr', dst', c', hc', hval', hk'⟩ := ih r₁ hr₁ src₁ src c₀ hc₀ k hk₀
        exact ⟨r', hr'.trans hr₁.le, dst', c', hc', hval'.trans hval, hk'⟩

private lemma auth_isolated_sim (π : AuthProtocol P V S dealer) (v₀ v_in : V) {R : ℕ}
    {A : Finset P} (hAd : dealer ∉ A) {a_star : P} (ha_star : a_star ∈ A) :
    let F₂ := syncIsolatedSet π.toSyncProtocol [] A v₀ v_in R a_star
    let adv₂ := syncIsolatedAdv π.toSyncProtocol [] A v₀ v_in R a_star
    ∀ r ≤ R,
      π.state F₂ adv₂ v_in r a_star = silentTrace π.toSyncProtocol [] a_star v₀ r ∧
      ∀ i ∉ F₂, i ≠ a_star →
        π.state F₂ adv₂ v_in r i = π.state A (syncSilentAdv π.toSyncProtocol [] v₀) v_in r i := by
  intro F₂ adv₂ r hrR
  have hst := SyncProtocol.state_eq_of_init_eq π.toSyncProtocol π.toSyncProtocol
    (fun i => if i = a_star then v₀ else v_in) (fun _ => v_in) rfl rfl (fun i => by
      by_cases hid : i = dealer <;> simp [AuthProtocol.toSyncProtocol, hid,
        show dealer ≠ a_star from fun h => hAd (h ▸ ha_star)]) F₂ adv₂ r
  obtain ⟨ha, hrest⟩ := sync_isolated_sim π.toSyncProtocol [] v₀ v_in ha_star r hrR
  exact ⟨by rw [← toSyncProtocol_state_eq, ← congrFun hst a_star, ha], fun i hiF hia => by
    rw [← toSyncProtocol_state_eq, ← congrFun hst i, hrest i hiF hia, toSyncProtocol_state_eq]⟩

private lemma auth_isolated_unforgeable (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    (v₀ v_in : V) {R : ℕ} {A : Finset P} (hAd : dealer ∉ A) {a_star : P} (ha_star : a_star ∈ A) :
    π.Unforgeable (syncIsolatedSet π.toSyncProtocol [] A v₀ v_in R a_star) v_in
      (syncIsolatedAdv π.toSyncProtocol [] A v₀ v_in R a_star) := fun r j hjF i c hc k hk hkF => by
  dsimp only [syncIsolatedAdv] at hc
  split_ifs at hc with hrR hia hjer <;> try simp at hc
  · exact absurd (silentTrace_signers_eq π hws (fun h => hAd (h ▸ (mem_erase.1 hjer).2))
      v₀ r i c hc k hk ▸ hjF) hkF
  · rw [toSyncProtocol_state_eq] at hc
    obtain ⟨r₁, hr₁, src, c₀, hc₀, hval₀, hk₀⟩ :=
      hws A _ v_in r j i c hc k hk fun h => hkF (h ▸ hjF)
    obtain ⟨r', hr', dst', c', hc', hval', hk'⟩ :=
      auth_receivedAt_provenance π hws hAd v₀ v_in r₁ src j c₀ hc₀ k hk₀
    have hsim := auth_isolated_sim π v₀ v_in hAd ha_star (R := R) r' (by omega)
    refine ⟨r', by omega, dst', c', ?_, hval'.trans hval₀, hk'⟩
    unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hc'
    rcases eq_or_ne k a_star with rfl | hka
    · rw [hsim.1]
      simpa [ha_star, syncSilentAdv, AuthProtocol.toSyncProtocol] using hc'
    · have hkA : k ∉ A :=
        fun h => hkF (mem_syncIsolatedSet_of_mem_A π.toSyncProtocol [] v₀ v_in R h hka)
      simpa [hkA, hsim.2 k hkF hka] using hc'

/-- **Fixed-Round Authenticated Broadcast `Ω(t²)` Message Lower Bound**: for any `[Nontrivial V]`
and `AuthProtocol P V S dealer` solving authenticated broadcast against `t` faults in a fixed
number of rounds `R` on `n ≥ t + 2` processes, there exist a faulty coalition `F` (`F.card ≤ t`),
an unforgeable omission/silent-trace adversary `adv`, and a dealer input `v` forcing honest
processes to perform at least `(t + 1) ^ 2 / 4` inter-process (`i ≠ j`) non-empty send events (and
therefore emit at least as many `SignedChain`s).

This is an intermediate fixed-round step motivated by [Dolev and Reischuk][DolevReischuk1985]; it
fixes the decision round `R` and proves the `(t + 1) ^ 2 / 4` honest message bound rather than the
paper's `Ω(n + t²)` authenticated message or `Ω(nt)` signature bounds under arbitrary
termination. -/
theorem dolevReischuk_authBroadcast_message_lb [Nontrivial V]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ honestAuthNonemptySends π F adv v R ∧
        (t + 1) ^ 2 / 4 ≤ π.correctMessagesSent F adv v R := by
  have hunf (A : Finset P) (hAd : dealer ∉ A) (v₀ v : V) :
      π.Unforgeable A v (syncSilentAdv π.toSyncProtocol [] v₀) := fun r j hj i c hc k hk hkA =>
    absurd (silentTrace_signers_eq π hsol.wellSigned (fun h => hAd (h ▸ hj))
      v₀ r i c hc k hk ▸ hj) hkA
  obtain ⟨A, v₀, v_in, hAU, hA_le, hmsg⟩ := dolevReischuk_lb_core π.toSyncProtocol [] (R := R) ht
    (U := univ.erase dealer) (by finset_card)
    fun A v₀ v_in hAU hA_le a_star ha_star ha_not hF₂ h hhF₂ hhA hha => by
      have hAd : dealer ∉ A := fun h => (mem_erase.1 (hAU h)).1 rfl
      have hsim := auth_isolated_sim π v₀ v_in hAd ha_star R le_rfl
      have hval := hsol.validity A hA_le hAd _ v_in (hunf A hAd v₀ v_in) h hhA
      have hagree := hsol.agreement _ hF₂ _ v_in
        (auth_isolated_unforgeable π hsol.wellSigned v₀ v_in hAd ha_star) h hhF₂ a_star ha_not
      simp only [AuthProtocol.decision, hsim.2 h hhF₂ hha, hsim.1] at hval hagree
      exact hval.symm.trans hagree
  rw [← honestAuthNonemptySends_eq_honestMessagesSent] at hmsg
  exact ⟨A, syncSilentAdv π.toSyncProtocol [] v₀, v_in, hA_le,
    hunf A (fun h => (mem_erase.1 (hAU h)).1 rfl) v₀ v_in,
    hmsg, hmsg.trans (honestAuthNonemptySends_le_correctMessagesSent π A _ v_in R)⟩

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
  obtain ⟨F, adv, v, hF, hunf, _, hlb⟩ := dolevReischuk_authBroadcast_message_lb _ hsol ht
  exact ⟨F, adv, v, hF, hunf, hlb, dolevStrong_correctMessagesSent_le dealer v₀ t F adv v R⟩

end Cslib.Distributed.Byzantine
