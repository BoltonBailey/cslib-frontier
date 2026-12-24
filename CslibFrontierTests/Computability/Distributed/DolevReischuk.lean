/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Byzantine.DolevReischuk
import CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages

/-!
# Concrete Non-Vacuity and Regression Witnesses for `Cslib.Distributed.Byzantine.DolevReischuk`

External-module client witnesses verifying:

* General-omission broadcast lower bound (`dolevReischuk_omissionBroadcast_message_lb`) on a
  concrete 2-round tagged-message (`Option (ℕ × Bool)`) protocol over `Fin 3` (`t = 1, R = 2`),
  forcing `1 ≤ honestMessagesSent` with a pure receive-omission witness (`dealer ∉ F`).
* Authenticated broadcast tightness via `dolevReischuk_vs_dolevStrong_tight` on `dolevStrong`
  over a non-Boolean domain (`Fin 3`, `n = 5, t = 3, R = 4`, forcing `4 ≤ correctMessagesSent`).
* Unauthenticated Byzantine agreement lower bound via `dolevReischuk_byzantineAgreement_message_lb`
  on `om` (`n = 13, t = 4, R = 5`, forcing `6 ≤ honestMessagesSent`).
* Negative scope witnesses confirming why `AuthProtocol.Unforgeable` is strictly weaker in
  lower-bound position: it accepts both out-of-order signature splicing (`[0, 1]`) and
  eavesdropping/replay of honest-to-honest messages across private links.
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.DolevReischuk

open Cslib.Distributed.Byzantine

/-! ### Positive witness: general-omission broadcast with tagged non-`SignedChain` messages -/

private def taggedOmissionBroadcast :
    SyncProtocol (Fin 3) Bool Bool (Option Bool) (Option (ℕ × Bool)) where
  init i v := if i = 0 then some v else none
  send r i s _ :=
    match r with
    | 0 => if i = 0 then s.map fun v => (0, v) else none
    | 1 => if i = 0 then none else s.map fun v => (1, v)
    | _ => none
  update r _ s inbox :=
    match r, s with
    | _, some v => some v
    | 0, none =>
      match inbox 0 with
      | some (0, v) => some v
      | _ => none
    | 1, none =>
      match inbox 1, inbox 2 with
      | some (1, v), _ => some v
      | _, some (1, v) => some v
      | _, _ => none
    | _, none => none
  output _ s := s.getD false

private lemma taggedOmissionBroadcast_honest_val {F : Finset (Fin 3)} (h0 : (0 : Fin 3) ∉ F)
    (om : OmissionFault (Fin 3)) (v : Bool) {i : Fin 3} (hi : i ∉ F) :
    omissionState taggedOmissionBroadcast none F om (fun _ => v) 2 i = some v := by
  by_cases hi0 : i = 0
  · subst hi0; simp [omissionState, taggedOmissionBroadcast]
  · simp [omissionState, taggedOmissionBroadcast, hi0, Ne.symm hi0, h0, hi]

private theorem taggedOmissionBroadcast_solves :
    SolvesOmissionBroadcast taggedOmissionBroadcast none (0 : Fin 3) 1 2 where
  nonDealerInit i hi _ _ := by simp [taggedOmissionBroadcast, hi]
  agreement F hF om v i hi j hj := by
    by_cases h0 : (0 : Fin 3) ∈ F
    · have hF_eq : F = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0, fun x hx => by
          by_contra hx0
          have h2 : ({0, x} : Finset (Fin 3)).card ≤ F.card :=
            Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hx))
          rw [Finset.card_pair (Ne.symm hx0)] at h2
          omega⟩
      subst hF_eq
      match i, j with
      | ⟨0, _⟩, _ => exact absurd (by simp) hi
      | _, ⟨0, _⟩ => exact absurd (by simp) hj
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
        cases h1 : om.omitSend 0 0 1 <;> cases h2 : om.omitSend 0 0 2 <;>
          simp [omissionState, taggedOmissionBroadcast, h1, h2]
      | ⟨_ + 3, hlt⟩, _ | _, ⟨_ + 3, hlt⟩ => omega
    · rw [taggedOmissionBroadcast_honest_val h0 om v hi,
        taggedOmissionBroadcast_honest_val h0 om v hj]; rfl
  validity F _ h0 om v i hi := by
    rw [taggedOmissionBroadcast_honest_val h0 om v hi]; rfl

example :
    ∃ (F : Finset (Fin 3)) (om : OmissionFault (Fin 3)) (v : Bool),
      F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧ (∀ r j i, om.omitSend r j i = false) ∧
      1 ≤ honestMessagesSent taggedOmissionBroadcast none F
        (omissionAdv taggedOmissionBroadcast none F om (fun _ => v)) (fun _ => v) 2 := by
  have ht : 1 + 2 ≤ Fintype.card (Fin 3) := by simp
  simpa using dolevReischuk_omissionBroadcast_message_lb taggedOmissionBroadcast none (0 : Fin 3)
    taggedOmissionBroadcast_solves ht

/-! ### Authenticated and unauthenticated lower-bound witnesses -/

example :
    ∃ (F : Finset (Fin 5)) (adv : ℕ → Fin 5 → Fin 5 → List (SignedChain (Fin 5) (Fin 3)))
      (v : Fin 3), F.card ≤ 3 ∧
      (dolevStrong (Fin 5) (Fin 3) 0 0 3).Unforgeable F v adv ∧
      4 ≤ (dolevStrong (Fin 5) (Fin 3) 0 0 3).correctMessagesSent F adv v 4 ∧
      (dolevStrong (Fin 5) (Fin 3) 0 0 3).correctMessagesSent F adv v 4 ≤
        2 * (5 - F.card) * 4 := by
  have ht : 3 + 2 ≤ Fintype.card (Fin 5) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 5) (V := Fin 3) 0 0 (t := 3) (R := 4)
    (by omega) ht

example (silent : List (Fin 13) → Bool) :
    ∃ (F : Finset (Fin 13)) (adv : ℕ → Fin 13 → Fin 13 → List (Fin 13) → Bool)
      (x : Fin 13 → Bool), F.card ≤ 4 ∧
      6 ≤ honestMessagesSent (om (Fin 13) 4) silent F adv x 5 := by
  have hsol : (om (Fin 13) 4).SolvesByzantineAgreement 4 5 :=
    solvesByzantineAgreement_om (P := Fin 13) (t := 4) (R := 5) (by simp) (by omega)
  have ht : 4 + 2 ≤ Fintype.card (Fin 13) := by simp
  simpa using dolevReischuk_byzantineAgreement_message_lb (om (Fin 13) 4) silent hsol ht

/-! ### Negative scope witnesses for `AuthProtocol.Unforgeable` -/

/-- `AuthProtocol.Unforgeable` accepts out-of-order signature splicing (`[0, 1]`, where honest
dealer `0` never signed a chain containing `1`). -/
example :
    let π := dolevStrong (Fin 4) Bool 0 false 1
    let adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool) :=
      fun r j i => if r = 1 ∧ j = 1 ∧ i = 2 then [⟨true, [0, 1]⟩] else []
    π.Unforgeable {1} true adv := by
  intro π adv r j hj i c hc k hk hkF
  by_cases h : r = 1 ∧ j = 1 ∧ i = 2
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [adv, and_self, ↓reduceIte, List.mem_singleton] at hc
    subst hc
    have hk0 : k = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rfl
      · exact absurd (by simp) hkF
    subst hk0
    exact ⟨0, by omega, 1, ⟨true, [0]⟩, by simp [π, dolevStrong, AuthProtocol.state], rfl,
      by simp⟩
  · simp [adv, h] at hc

private def privateLinkProto : AuthProtocol (Fin 4) Bool (Option Bool) 0 where
  initDealer v := some v
  initOther _ := none
  send r j s dst :=
    if r = 0 ∧ j = 0 ∧ dst = 1 then
      match s with
      | some v => [⟨v, [0]⟩]
      | none => []
    else []
  update _ _ s _ := s
  output _ s := s.getD false

/-- `AuthProtocol.Unforgeable` allows faulty node `3` to eavesdrop on and replay a signature that
honest dealer `0` sent exclusively to honest node `1` (`send ... 3 = []`). -/
example :
    let adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool) :=
      fun r j i => if r = 1 ∧ j = 3 ∧ i = 2 then [⟨true, [0]⟩] else []
    privateLinkProto.Unforgeable {3} true adv ∧
      privateLinkProto.send 0 0 (privateLinkProto.state {3} adv true 0 0) 3 = [] := by
  intro adv
  refine ⟨fun r j hj i c hc k hk hkF => ?_, by simp [privateLinkProto, AuthProtocol.state]⟩
  by_cases h : r = 1 ∧ j = 3 ∧ i = 2
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [adv, and_self, ↓reduceIte, List.mem_singleton] at hc
    subst hc
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨0, by omega, 1, ⟨true, [0]⟩, by simp [privateLinkProto, AuthProtocol.state], rfl,
      by simp⟩
  · simp [adv, h] at hc

end CslibFrontierTests.Distributed.DolevReischuk
