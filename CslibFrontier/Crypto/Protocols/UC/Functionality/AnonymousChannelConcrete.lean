/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete UC security and deanonymization breaks for anonymous channels

This module derives resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` security
bounds for the UC anonymous-channel functionality `fanon` of
`CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel`, in the static-corruption,
call-bounded pull-port UC execution model of `CslibFrontier.Crypto.Protocols.UC.Execution`
(adapted from [Canetti2020], Section 4). All theorems and separations in this file are **original**
library characterizations of `fanon`, `pseudoAnon`, and `leakyAnon`, not cited theorems from
[Canetti2020]:

* **Global honest-client permutation invariance (`fanon_clientPerm_indistinguishableWithin`,
  `fanon_honestClientSwap_indistinguishableWithin`):** for any static corruption set `C` and any
  fixed client permutation `σ` fixing the issuer (`σ 0 = 0`) and corrupted parties
  (`∀ i ∈ C, σ i = i`), relabeling all client queries across the entire execution leaves the joint
  distribution of `fanon` identical, yielding concrete `0` distinguishing advantage across arbitrary
  `Within`. Because `σ` is fixed across the whole execution, permutation invariance captures
  persistent pseudonymity / single-request sender anonymity and does **not** by itself rule out
  persistent-pseudonym cross-request linking (as witnessed by `pseudoAnon` below).
* **Cross-request sender unlinkability (`fanon_crossReqUnlink_indistinguishableWithin`):** for any
  two honest clients `c₁ ≠ 0` and `c₂ ≠ 0` (`c₁ ∉ C`, `c₂ ∉ C`), even after arbitrary prior
  interactions (including earlier requests from `c₁` and `c₂`), switching the sender of a fresh
  challenge request between `c₁` and `c₂` yields exact `0` distinguishing advantage against any
  adversary and environment that does not query `.pollReply h` on the challenge handle `h`.
* **Persistent-pseudonym separation (`pseudoAnon_clientPerm_indistinguishableWithin`,
  `advantage_pseudoAnon_crossReq_eq_one`,
  `not_pseudoAnon_crossReqUnlink_indistinguishableWithin_lt`):**
  modifying `.poll` to expose a per-client persistent pseudonym tag (`pseudoAnon`) still achieves
  exact advantage `0` on `anonPermutedExecGame`, yet is linked across two requests with exact
  advantage `1` on `anonCrossReqGame`.
* **Unauthorized-reply impossibility (`fanon_unauthReply_succWithin`) and reply integrity
  (`fanon_replyIntegrity_succWithin`):** when the issuer `0` is honest (`0 ∉ C`), no adversary can
  induce `fanon` to deliver a reply without an issuer `.sendReply` call, nor forge a different reply
  at an entry whose issuer calls at handle `h₀` only ever supply `rep₀`.
* **Sharp deanonymization separation (`advantage_leakyAnon_senderSwap_eq_one`,
  `not_leakyAnon_senderSwap_indistinguishableWithin_lt`):** modifying only the `.poll` backdoor of
  `fanon` to expose raw client indices (`leakyAnon`) yields an explicit adversary `leakyAnonAdv` and
  environment `leakyAnonEnv` with exact advantage `1`, refuting honest-client-swap
  `Game.IndistinguishableWithin` below error `1` for any `Within` admitting `⟨leakyAnonAdv,
  leakyAnonEnv, z⟩`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AnonExecInstance`: named record bundling an adversary `adv`,
  environment `env`, and auxiliary input `aux`.
* `Cslib.Crypto.Protocols.UC.anonExecGame`,
  `Cslib.Crypto.Protocols.UC.anonPermutedExecGame`: concrete UC execution games under fixed global
  client permutations via `Cslib.Crypto.Protocols.UC.permuteEnv`.
* `Cslib.Crypto.Protocols.UC.AnonNoPollHandle`, `Cslib.Crypto.Protocols.UC.AnonCrossReqAdv`,
  `Cslib.Crypto.Protocols.UC.anonCrossReqProgram`, `Cslib.Crypto.Protocols.UC.anonCrossReqGame`:
  adaptive cross-request sender-unlinkability experiment.
* `Cslib.Crypto.Protocols.UC.AnonNoSendReply`, `Cslib.Crypto.Protocols.UC.anonUnauthReplyGame`:
  unauthorized-reply game for honest issuers.
* `Cslib.Crypto.Protocols.UC.AnonOnlyReplyAt`, `Cslib.Crypto.Protocols.UC.anonReplyIntegrityGame`:
  reply-integrity game for honest issuers.
* `Cslib.Crypto.Protocols.UC.pseudoAnon`, `Cslib.Crypto.Protocols.UC.pseudoAnonAdv`,
  `Cslib.Crypto.Protocols.UC.pseudoAnonCrossReqAdv`: persistent-pseudonym channel separating global
  permutation invariance from cross-request sender unlinkability.
* `Cslib.Crypto.Protocols.UC.leakyAnon`, `Cslib.Crypto.Protocols.UC.leakyAnonAdv`,
  `Cslib.Crypto.Protocols.UC.leakyAnonEnv`: client-index-leaking channel variant and explicit
  deanonymizing attack.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fanon_anonPermuteEnv_eq`
* `Cslib.Crypto.Protocols.UC.fanon_clientPerm_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fanon_honestClientSwap_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.exec_fanon_crossReq_eq`
* `Cslib.Crypto.Protocols.UC.fanon_crossReqUnlink_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fanon_unauthReply_succWithin`
* `Cslib.Crypto.Protocols.UC.fanon_replyIntegrity_succWithin`
* `Cslib.Crypto.Protocols.UC.pseudoAnon_clientPerm_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.advantage_pseudoAnon_crossReq_eq_one`
* `Cslib.Crypto.Protocols.UC.not_pseudoAnon_crossReqUnlink_indistinguishableWithin_lt`
* `Cslib.Crypto.Protocols.UC.advantage_leakyAnon_senderSwap_eq_one`
* `Cslib.Crypto.Protocols.UC.not_leakyAnon_senderSwap_indistinguishableWithin_lt`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: background for the
  execution and UC emulation model adapted in `CslibFrontier.Crypto.Protocols.UC.Execution`. (The
  concrete bounds and separations below are original characterizations of `fanon`, `pseudoAnon`, and
  `leakyAnon`.)
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto.Game Cslib.Probability OracleComp
open scoped NNReal

/-- UC anonymous-channel experiment instance bundling an adversary `adv`, an environment `env`
returning output type `α`, and an auxiliary input `aux : List Bool`. -/
structure AnonExecInstance (n : ℕ) (AdvQ AdvR α : Type) where
  /-- Protocol adversary interacting with the ideal functionality and corrupt router. -/
  adv : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR
  /-- Environment parameterized by security parameter `κ` and auxiliary input `z`. -/
  env : ℕ → List Bool → ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) α
  /-- Auxiliary input string supplied to the environment. -/
  aux : List Bool

/-! ### Global client-permutation games (persistent pseudonymity) for `fanon` -/

section ClientPermutation

variable {n : ℕ} {AdvQ AdvR : Type}

/-- Concrete `Game` obtained by running a UC ideal functionality `F` against an experiment
instance `cfg : AnonExecInstance n AdvQ AdvR Bool` at static corruption set `C` and security
parameter `κ`. -/
@[expose] noncomputable def anonExecGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1))) (cfg : AnonExecInstance n AdvQ AdvR Bool) (κ : ℕ) : Game :=
  (exec F.toProtocol cfg.adv C cfg.env κ cfg.aux).eval

/-- Concrete `Game` obtained by running `F` against `(cfg.adv, permuteEnv σ cfg.env, cfg.aux)`. -/
@[expose] noncomputable def anonPermutedExecGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (σ : Equiv.Perm (Fin (n + 1))) (C : Finset (Fin (n + 1)))
    (cfg : AnonExecInstance n AdvQ AdvR Bool) (κ : ℕ) : Game :=
  (exec F.toProtocol cfg.adv C (permuteEnv σ cfg.env) κ cfg.aux).eval

/-- Executing `fanon` against a client-permuted environment `permuteEnv σ Z` produces the
exact same output distribution as executing against `Z`, whenever `σ` fixes the issuer `0` and all
corrupted parties `C`. -/
theorem exec_fanon_anonPermuteEnv_eq
    (reqDom repDom : ℕ → List Bool → Bool)
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fanon n reqDom repDom).toProtocol A C (permuteEnv σ Z) κ z =
      exec (fanon n reqDom repDom).toProtocol A C Z κ z := by
  refine exec_ideal_permuteEnv_eq (fanon n reqDom repDom) A C σ hfix
    (AnonState.mapClients σ) κ (by simp [fanon, AnonState.mapClients])
    (fun i x s => ?_) (fun q s => ?_) Z z
  · dsimp only [fanon, StateT.run]
    rw [fanonOnInput_client_mapClients reqDom repDom σ h0 i x s, map_pure]
  · dsimp only [fanon, StateT.run]
    rw [fanonOnBackdoor_mapClients σ q s, map_pure]

/-- Concrete global honest-client permutation invariance bound for `fanon`: for any fixed client
permutation `σ` fixing the issuer `0` and all corrupted parties `C`, permuting client queries
globally across the execution has distinguishing advantage `0` under arbitrary `Within`.

This captures global client-relabeling symmetry (persistent pseudonymity / single-request sender
anonymity) and does not by itself exclude persistent-pseudonym cross-request linking (see
`pseudoAnon_clientPerm_indistinguishableWithin` and
`fanon_crossReqUnlink_indistinguishableWithin`). -/
theorem fanon_clientPerm_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance n AdvQ AdvR Bool → Prop) :
    IndistinguishableWithin
      (anonPermutedExecGame (fanon n reqDom repDom) σ C)
      (anonExecGame (fanon n reqDom repDom) C)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ cfg _ =>
    congrArg ProbComp.eval
      (exec_fanon_anonPermuteEnv_eq reqDom repDom cfg.adv C σ h0 hfix cfg.env κ cfg.aux)

/-- Concrete global honest-client swap specialization for any two honest clients `c₁ ≠ 0` and
`c₂ ≠ 0` (`c₁ ∉ C`, `c₂ ∉ C`): globally swapping `c₁` and `c₂` across the execution yields exact
distinguishing advantage `0`. This is a global-permutation (pseudonymity) bound rather than
cross-request unlinkability; see `fanon_crossReqUnlink_indistinguishableWithin`. -/
theorem fanon_honestClientSwap_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1)))
    {c₁ c₂ : Fin (n + 1)} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance n AdvQ AdvR Bool → Prop) :
    IndistinguishableWithin
      (anonPermutedExecGame (fanon n reqDom repDom) (Equiv.swap c₁ c₂) C)
      (anonExecGame (fanon n reqDom repDom) C)
      Within (fun _ _ => 0) :=
  fanon_clientPerm_indistinguishableWithin reqDom repDom C (Equiv.swap c₁ c₂)
    (Equiv.swap_apply_of_ne_of_ne hc₁0.symm hc₂0.symm)
    (fun _ hi => Equiv.swap_apply_of_ne_of_ne (fun h => hc₁C (h ▸ hi)) (fun h => hc₂C (h ▸ hi)))
    Within

end ClientPermutation

/-! ### Cross-request sender unlinkability for `fanon` -/

section CrossRequestUnlinkability

variable {n : ℕ} {AdvQ AdvR : Type}

/-- Query predicate prohibiting party-port `.pollReply h` queries on challenge handle `h`. -/
@[expose] def AnonNoPollHandle {n : ℕ} {AdvQ : Type} (h : ℕ) :
    ((Fin (n + 1) × AnonInput) ⊕ AdvQ) → Prop
  | .inl (_, .pollReply h') => h' ≠ h
  | _ => True

/-- Two-phase adaptive adversary/environment instance for the cross-request sender-unlinkability
experiment: `prep` interacts arbitrarily with the channel (including prior requests from both
challenge clients) and chooses a challenge payload, and `distinguish` interacts further given the
challenge handle output. -/
structure AnonCrossReqAdv (n : ℕ) (AdvQ AdvR : Type) where
  /-- Protocol adversary interacting with the ideal functionality and corrupt router. -/
  adv : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR
  /-- Phase 1: arbitrary prior interactions returning a challenge request payload. -/
  prep : ℕ → List Bool →
    ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) (List Bool)
  /-- Phase 2: arbitrary post-challenge interactions returning a distinguishing bit. -/
  distinguish : ℕ → List Bool → Option AnonOutput →
    ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) Bool
  /-- Auxiliary input string supplied to the environment. -/
  aux : List Bool

/-- Cross-request sender-unlinkability program submitting the challenge payload as party `c`. -/
@[expose] def anonCrossReqProgram (c : Fin (n + 1)) (cfg : AnonCrossReqAdv n AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) Bool := do
  let req ← cfg.prep κ z
  let out ← queryParty c (.sendReq req)
  cfg.distinguish κ z out

/-- Concrete cross-request sender-unlinkability `Game` assigning the challenge request to `c`. -/
@[expose] noncomputable def anonCrossReqGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1))
    (cfg : AnonCrossReqAdv n AdvQ AdvR) (κ : ℕ) : Game :=
  (exec F.toProtocol cfg.adv C (anonCrossReqProgram c cfg) κ cfg.aux).eval

private def AnonClientEqExcept (C : Finset (Fin (n + 1))) (h : ℕ) (s₁ s₂ : AnonState n) : Prop :=
  s₁.secParam = s₂.secParam ∧ s₁.entries.length = s₂.entries.length ∧
    (∀ k, k ≠ h → s₁.entries[k]? = s₂.entries[k]?) ∧
    ∀ e₁, s₁.entries[h]? = some e₁ →
      ∃ e₂, s₂.entries[h]? = some e₂ ∧ e₁.client ∉ C ∧ e₂.client ∉ C ∧
        e₁.req = e₂.req ∧ e₁.reqDelivered = e₂.reqDelivered ∧
        e₁.reply = e₂.reply ∧ e₁.replyDelivered = e₂.replyDelivered

private theorem anonClientEqExcept_set {C : Finset (Fin (n + 1))} {h k : ℕ}
    {s₁ s₂ : AnonState n} {e₁ e₂ : AnonEntry n} (hR : AnonClientEqExcept C h s₁ s₂)
    (hlt₁ : k < s₁.entries.length)
    (hupd : k ≠ h → e₁ = e₂)
    (hupdH : k = h → e₁.client ∉ C ∧ e₂.client ∉ C ∧ e₁.req = e₂.req ∧
      e₁.reqDelivered = e₂.reqDelivered ∧ e₁.reply = e₂.reply ∧
      e₁.replyDelivered = e₂.replyDelivered) :
    AnonClientEqExcept C h { s₁ with entries := s₁.entries.set k e₁ }
      { s₂ with entries := s₂.entries.set k e₂ } := by
  refine ⟨hR.1, by simp [hR.2.1], fun j hj => ?_, fun e₁' he₁' => ?_⟩
  · by_cases hjk : k = j
    · subst hjk
      rw [List.getElem?_set_self hlt₁, List.getElem?_set_self (hR.2.1 ▸ hlt₁), hupd hj]
    · rw [List.getElem?_set_ne hjk, List.getElem?_set_ne hjk]
      exact hR.2.2.1 j hj
  · by_cases hkh : k = h
    · subst hkh
      rw [List.getElem?_set_self hlt₁] at he₁'
      obtain rfl := Option.some.inj he₁'
      exact ⟨e₂, List.getElem?_set_self (hR.2.1 ▸ hlt₁), hupdH rfl⟩
    · rw [List.getElem?_set_ne hkh] at he₁'
      obtain ⟨e₂', he₂', hr⟩ := hR.2.2.2 e₁' he₁'
      exact ⟨e₂', by rwa [List.getElem?_set_ne hkh], hr⟩

private theorem anonClientEqExcept_mapClients_zero {C : Finset (Fin (n + 1))} {h : ℕ}
    {s₁ s₂ : AnonState n} (hR : AnonClientEqExcept C h s₁ s₂) :
    s₁.mapClients (fun _ => 0) = s₂.mapClients (fun _ => 0) := by
  rcases s₁ with ⟨κ₁, es₁⟩
  rcases s₂ with ⟨κ₂, es₂⟩
  obtain ⟨rfl, hlen, hne, hat⟩ := hR
  simp only [AnonState.mapClients, AnonState.mk.injEq, true_and]
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_map]
  by_cases hkh : k = h
  · subst hkh
    cases h1 : es₁[k]? with
    | none => rw [List.getElem?_eq_none (hlen ▸ List.getElem?_eq_none_iff.mp h1)]
    | some e₁ =>
      obtain ⟨e₂, h2, _, _, hreq, hrd, hrep, hrepd⟩ := hat e₁ h1
      simp only [h2, Option.map_some, Option.some.injEq]
      cases e₁; cases e₂; simp_all
  · rw [hne k hkh]

private theorem anonClientEqExcept_updateEntry {α : Type} {C : Finset (Fin (n + 1))} {h : ℕ}
    {s₁ s₂ : AnonState n} (hR : AnonClientEqExcept C h s₁ s₂) (k : ℕ) (out : α)
    (cond : AnonEntry n → Bool) (upd : AnonEntry n → AnonEntry n)
    (hcond : ∀ e₁ e₂, e₁.req = e₂.req → e₁.reqDelivered = e₂.reqDelivered →
      e₁.reply = e₂.reply → e₁.replyDelivered = e₂.replyDelivered → cond e₁ = cond e₂)
    (hupd : ∀ e₁ e₂, e₁.client ∉ C → e₂.client ∉ C → e₁.req = e₂.req →
      e₁.reqDelivered = e₂.reqDelivered → e₁.reply = e₂.reply →
      e₁.replyDelivered = e₂.replyDelivered → cond e₁ = true →
      (upd e₁).client ∉ C ∧ (upd e₂).client ∉ C ∧ (upd e₁).req = (upd e₂).req ∧
      (upd e₁).reqDelivered = (upd e₂).reqDelivered ∧ (upd e₁).reply = (upd e₂).reply ∧
      (upd e₁).replyDelivered = (upd e₂).replyDelivered) :
    let step (s : AnonState n) : α × AnonState n := match s.entries[k]? with
      | some e => if cond e then (out, { s with entries := s.entries.set k (upd e) }) else (out, s)
      | none => (out, s)
    (step s₁).1 = (step s₂).1 ∧ AnonClientEqExcept C h (step s₁).2 (step s₂).2 := by
  dsimp only
  by_cases hkh : k = h
  · subst hkh
    cases h1 : s₁.entries[k]? with
    | none =>
      rw [List.getElem?_eq_none (hR.2.1 ▸ List.getElem?_eq_none_iff.mp h1)]; exact ⟨rfl, hR⟩
    | some e₁ =>
      obtain ⟨e₂, h2, hc1, hc2, hreq, hrd, hrep, hrepd⟩ := hR.2.2.2 e₁ h1
      have hlt₁ := (List.getElem?_eq_some_iff.mp h1).1
      rw [h2]; dsimp only
      rw [hcond e₁ e₂ hreq hrd hrep hrepd]
      split_ifs with hc
      · exact ⟨rfl, anonClientEqExcept_set hR hlt₁ (fun hn => absurd rfl hn)
          (fun _ => hupd e₁ e₂ hc1 hc2 hreq hrd hrep hrepd
            ((hcond e₁ e₂ hreq hrd hrep hrepd).trans hc))⟩
      · exact ⟨rfl, hR⟩
  · rw [← hR.2.2.1 k hkh]
    cases h1 : s₁.entries[k]? with
    | none => exact ⟨rfl, hR⟩
    | some e =>
      have hlt₁ := (List.getElem?_eq_some_iff.mp h1).1
      dsimp only
      split_ifs
      · exact ⟨rfl, anonClientEqExcept_set hR hlt₁ (fun _ => rfl) (fun heq => absurd heq hkh)⟩
      · exact ⟨rfl, hR⟩

private theorem anonClientEqExcept_onBackdoor {C : Finset (Fin (n + 1))} {h : ℕ}
    {s₁ s₂ : AnonState n} (hR : AnonClientEqExcept C h s₁ s₂) (q : AnonBackQ) :
    (fanonOnBackdoor q s₁).1 = (fanonOnBackdoor q s₂).1 ∧
      AnonClientEqExcept C h (fanonOnBackdoor q s₁).2 (fanonOnBackdoor q s₂).2 := by
  cases q with
  | poll =>
    have h1 := congrArg Prod.fst (fanonOnBackdoor_mapClients (fun _ => 0) .poll s₁)
    have h2 := congrArg Prod.fst (fanonOnBackdoor_mapClients (fun _ => 0) .poll s₂)
    exact ⟨by rw [← h1, anonClientEqExcept_mapClients_zero hR, h2], hR⟩
  | deliverReq k =>
    exact anonClientEqExcept_updateEntry hR k AnonBackR.ack (fun e => !e.reqDelivered)
      (fun e => { e with reqDelivered := true }) (fun _ _ _ hrd _ _ => by rw [hrd])
      (fun _ _ hc1 hc2 hreq _ hrep hrepd _ => ⟨hc1, hc2, hreq, rfl, hrep, hrepd⟩)
  | deliverReply k =>
    exact anonClientEqExcept_updateEntry hR k AnonBackR.ack
      (fun e => e.reply.isSome && !e.replyDelivered) (fun e => { e with replyDelivered := true })
      (fun _ _ _ _ hrep hrepd => by rw [hrep, hrepd])
      (fun _ _ hc1 hc2 hreq hrd hrep _ _ => ⟨hc1, hc2, hreq, hrd, hrep, rfl⟩)

private theorem anonClientEqExcept_onInput {reqDom repDom : ℕ → List Bool → Bool}
    {C : Finset (Fin (n + 1))} {h : ℕ} {s₁ s₂ : AnonState n}
    (hR : AnonClientEqExcept C h s₁ s₂) (hLt : h < s₁.entries.length)
    (i : Fin (n + 1)) (x : AnonInput) (hx : i ∈ C ∨ x ≠ .pollReply h) :
    (fanonOnInput reqDom repDom i x s₁).1 = (fanonOnInput reqDom repDom i x s₂).1 ∧
      AnonClientEqExcept C h (fanonOnInput reqDom repDom i x s₁).2
        (fanonOnInput reqDom repDom i x s₂).2 := by
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | pollReq =>
      have h1 := congrArg Prod.fst
        (fanonOnInput_zero_mapClients reqDom repDom (fun _ => 0) .pollReq s₁)
      have h2 := congrArg Prod.fst
        (fanonOnInput_zero_mapClients reqDom repDom (fun _ => 0) .pollReq s₂)
      exact ⟨by rw [← h1, anonClientEqExcept_mapClients_zero hR, h2], hR⟩
    | sendReply k rep =>
      have hdom : repDom s₁.secParam rep = repDom s₂.secParam rep := congrArg (repDom · rep) hR.1
      simp only [fanonOnInput, ↓reduceIte, hdom]
      split_ifs
      · exact anonClientEqExcept_updateEntry hR k (none : Option AnonOutput)
          (fun e => e.reqDelivered && !e.reply.isSome)
          (fun e => { e with reply := some rep })
          (fun _ _ _ hrd hrep _ => by rw [hrd, hrep])
          (fun _ _ hc1 hc2 hreq hrd _ hrepd _ => ⟨hc1, hc2, hreq, hrd, rfl, hrepd⟩)
      · exact ⟨rfl, hR⟩
    | sendReq _ | pollReply _ => exact ⟨rfl, hR⟩
  · cases x with
    | sendReq payload =>
      simp only [fanonOnInput, hi0, ↓reduceIte, hR.1, hR.2.1]
      split_ifs
      · refine ⟨rfl, rfl, by simp [hR.2.1], fun k hk => ?_, fun e₁ he₁ => ?_⟩
        · by_cases hlt : k < s₁.entries.length
          · rw [List.getElem?_append_left hlt, List.getElem?_append_left (hR.2.1 ▸ hlt)]
            exact hR.2.2.1 k hk
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt),
              List.getElem?_append_right (hR.2.1 ▸ Nat.le_of_not_lt hlt), hR.2.1]
        · rw [List.getElem?_append_left hLt] at he₁
          obtain ⟨e₂, h2, hr⟩ := hR.2.2.2 e₁ he₁
          exact ⟨e₂, by rw [List.getElem?_append_left (hR.2.1 ▸ hLt), h2], hr⟩
      · exact ⟨rfl, hR⟩
    | pollReply k =>
      simp only [fanonOnInput, hi0, ↓reduceIte]
      by_cases hkh : k = h
      · subst hkh
        have hiC : i ∈ C := hx.resolve_right (fun hn => hn rfl)
        cases h1 : s₁.entries[k]? with
        | none =>
          rw [List.getElem?_eq_none (hR.2.1 ▸ List.getElem?_eq_none_iff.mp h1)]; exact ⟨rfl, hR⟩
        | some e₁ =>
          obtain ⟨e₂, h2, hc1, hc2, _⟩ := hR.2.2.2 e₁ h1
          have hne1 : (e₁.client == i) = false := beq_false_of_ne fun heq => hc1 (heq ▸ hiC)
          have hne2 : (e₂.client == i) = false := beq_false_of_ne fun heq => hc2 (heq ▸ hiC)
          simp [h2, hne1, hne2, hR]
      · rw [← hR.2.2.1 k hkh]
        cases s₁.entries[k]? with
        | none => exact ⟨rfl, hR⟩
        | some _ => dsimp only; split_ifs <;> exact ⟨rfl, hR⟩
    | pollReq | sendReply _ _ => simp [fanonOnInput, hi0, hR]

private theorem fanonOnInput_entries_len_le {reqDom repDom : ℕ → List Bool → Bool}
    (i : Fin (n + 1)) (x : AnonInput) (s : AnonState n) :
    s.entries.length ≤ (fanonOnInput reqDom repDom i x s).2.entries.length := by
  by_cases hi0 : i = 0
  · cases x with
    | sendReply k _ =>
      simp only [fanonOnInput, hi0, ↓reduceIte]
      split_ifs
      · cases s.entries[k]? <;> dsimp only <;> (try split_ifs) <;> simp
      · exact le_rfl
    | pollReq | sendReq _ | pollReply _ => simp [fanonOnInput, hi0]
  · cases x with
    | sendReq _ => simp only [fanonOnInput, hi0, ↓reduceIte]; split_ifs <;> simp
    | pollReply k =>
      simp only [fanonOnInput, hi0, ↓reduceIte]
      cases s.entries[k]? <;> dsimp only <;> (try split_ifs) <;> simp
    | pollReq | sendReply _ _ => simp [fanonOnInput, hi0]

private theorem fanonOnBackdoor_entries_len_le (bq : AnonBackQ) (s : AnonState n) :
    s.entries.length ≤ (fanonOnBackdoor bq s).2.entries.length := by
  cases bq with
  | poll => exact le_rfl
  | deliverReq k | deliverReply k =>
    dsimp only [fanonOnBackdoor]
    cases s.entries[k]? <;> dsimp only <;> (try split_ifs) <;> simp

private theorem runFrom_fanon_crossReq_intertwine {reqDom repDom : ℕ → List Bool → Bool}
    {C : Finset (Fin (n + 1))} {h : ℕ} {κ : ℕ}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) Bool)
    (hno : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonNoPollHandle h)) prog)
    {a b : (execMachine (fanon n reqDom repDom).toProtocol A κ C).State}
    (ha : a.1 = b.1) (hlt : h < a.2.entries.length) (hEq : AnonClientEqExcept C h a.2 b.2) :
    (Prod.fst <$> (execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom prog a) =
      (Prod.fst <$> (execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom prog b) := by
  let F := fanon n reqDom repDom
  have hmap := Machine.runFrom_intertwine (execMachine F.toProtocol A κ C)
    (execMachine F.toProtocol A κ C) (AnonNoPollHandle h)
    (fun x y => x.1 = y.1 ∧ h < x.2.entries.length ∧ AnonClientEqExcept C h x.2 y.2)
    prog hno a b ⟨ha, hlt, hEq⟩ (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q x y k₁ k₂ hq ⟨hxy, hlt', hEq'⟩ hk => by
      rcases q with ⟨i, inp⟩ | aq
      · by_cases hi : i ∈ C
        · uc_norm [execMachine_handle_inl_of_mem F.toProtocol A κ C hi]
          exact hk none x y ⟨hxy, hlt', hEq'⟩
        · have hst (z : (execMachine F.toProtocol A κ C).State) :=
            execMachine_ideal_handle_inl_of_pure F A κ C hi inp z
              (r := (fanonOnInput reqDom repDom i inp z.2).1)
              (s' := (fanonOnInput reqDom repDom i inp z.2).2) rfl
          rw [hst x, hst y]
          obtain ⟨hout, hEq''⟩ := anonClientEqExcept_onInput (reqDom := reqDom) (repDom := repDom)
            hEq' hlt' i inp (.inr fun hEqx => by subst hEqx; exact hq rfl)
          uc_norm [hout]
          exact hk _ _ _ ⟨hxy, hlt'.trans_le (fanonOnInput_entries_len_le i inp x.2), hEq''⟩
      · rw [execMachine_handle_inr, execMachine_handle_inr, ← hxy]
        uc_norm
        exact corruptRouter_ideal_runFrom_intertwine_of_pure F F κ C
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => False) (fun _ => True)
          (fun s₁ s₂ => h < s₁.entries.length ∧ AnonClientEqExcept C h s₁ s₂)
          (fun _ _ _ _ _ hF => hF.elim)
          (fun i inp s₁ s₂ hi _ ⟨hl, he⟩ =>
            let ⟨ho, he'⟩ := anonClientEqExcept_onInput he hl i inp (.inl hi)
            ⟨ho, Nat.lt_of_lt_of_le hl (fanonOnInput_entries_len_le i inp s₁), he'⟩)
          (fun bq s₁ s₂ _ ⟨hl, he⟩ =>
            let ⟨ho, he'⟩ := anonClientEqExcept_onBackdoor he bq
            ⟨ho, Nat.lt_of_lt_of_le hl (fanonOnBackdoor_entries_len_le bq s₁), he'⟩)
          (liftNet (((A κ C).handle aq).run x.1))
          (queriesSatisfy_liftNet (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _))
          x.2 y.2 ⟨hlt', hEq'⟩ _ _ fun ⟨r, sA⟩ s₁' s₂' ⟨hl', he'⟩ =>
            hk r (sA, s₁') (sA, s₂') ⟨rfl, hl', he'⟩
  simpa [bind_pure_comp] using hmap

/-- Executing `fanon` in `anonCrossReqProgram` with honest challenge client `c₁` vs `c₂` yields the
exact same output distribution whenever `cfg.distinguish` does not call `.pollReply h` on the
challenge handle `h`. -/
theorem exec_fanon_crossReq_eq (reqDom repDom : ℕ → List Bool → Bool)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (cfg : AnonCrossReqAdv n AdvQ AdvR) (κ : ℕ)
    (hno : ∀ h, OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonNoPollHandle h))
      (cfg.distinguish κ cfg.aux (some (.handle h)))) :
    exec (fanon n reqDom repDom).toProtocol cfg.adv C (anonCrossReqProgram c₁ cfg) κ cfg.aux =
      exec (fanon n reqDom repDom).toProtocol cfg.adv C (anonCrossReqProgram c₂ cfg) κ cfg.aux := by
  let F := fanon n reqDom repDom
  simp only [exec, Machine.run, Machine.link, anonCrossReqProgram, Machine.runFrom_bind, map_bind]
  refine congrArg Machine.closeProgram (bind_congr fun st₀ => bind_congr fun ⟨req, st₁⟩ => ?_)
  have hstep (c : Fin (n + 1)) (hcC : c ∉ C) :=
    (Machine.runFrom_query (execMachine F.toProtocol cfg.adv κ C)
      (.inl (c, .sendReq req)) st₁).trans (execMachine_ideal_handle_inl_of_pure F cfg.adv κ C hcC
        (.sendReq req) st₁ (r := (fanonOnInput reqDom repDom c (.sendReq req) st₁.2).1)
        (s' := (fanonOnInput reqDom repDom c (.sendReq req) st₁.2).2) rfl)
  rw [queryParty, hstep c₁ hc₁C, hstep c₂ hc₂C]
  by_cases hdom : reqDom st₁.2.secParam req = true
  · simp only [fanonOnInput, hc₁0, hc₂0, hdom, ↓reduceIte]
    uc_norm
    refine runFrom_fanon_crossReq_intertwine cfg.adv
      (cfg.distinguish κ cfg.aux (some (.handle st₁.2.entries.length))) (hno _) rfl (by simp)
      ⟨rfl, by simp, fun k hk => ?_, fun e₁ he₁ => ?_⟩
    · rcases lt_or_ge k st₁.2.entries.length with hlt | hge
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_append_right hge, List.getElem?_append_right hge,
          List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at he₁
      cases Option.some.inj he₁
      exact ⟨{ client := c₂, req := req }, by simp, hc₁C, hc₂C, rfl, rfl, rfl, rfl⟩
  · simp [fanonOnInput, hc₁0, hc₂0, hdom]

/-- Concrete cross-request sender-unlinkability bound for `fanon`: for any two honest clients
`c₁ ≠ 0` and `c₂ ≠ 0` (`c₁ ∉ C`, `c₂ ∉ C`), switching the challenge request sender between `c₁`
and `c₂` after arbitrary prior interactions has exact distinguishing advantage `0`, for every
`Within` whose instances avoid calling `.pollReply h` on the challenge handle `h`. -/
theorem fanon_crossReqUnlink_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1)))
    {c₁ c₂ : Fin (n + 1)} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonCrossReqAdv n AdvQ AdvR → Prop)
    (hno : ∀ κ r cfg, Within κ r cfg → ∀ h,
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonNoPollHandle h))
        (cfg.distinguish κ cfg.aux (some (.handle h)))) :
    IndistinguishableWithin
      (anonCrossReqGame (fanon n reqDom repDom) C c₁)
      (anonCrossReqGame (fanon n reqDom repDom) C c₂)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ r cfg hw =>
    congrArg ProbComp.eval
      (exec_fanon_crossReq_eq reqDom repDom C hc₁0 hc₂0 hc₁C hc₂C cfg κ (hno κ r cfg hw))

end CrossRequestUnlinkability

/-! ### Invariant engine, unauthorized-reply impossibility, and reply integrity -/

section Integrity

variable {n : ℕ} {AdvQ AdvR : Type}

private def AnonRepliesSatisfy {n : ℕ} (Allowed : ℕ → List Bool → Prop) (s : AnonState n) :
    Prop :=
  ∀ h e, s.entries[h]? = some e → ∀ rep, e.reply = some rep → Allowed h rep

private theorem anonRepliesSatisfy_set_at {Allowed : ℕ → List Bool → Prop}
    {s : AnonState n} {h : ℕ} {e₀ upd : AnonEntry n}
    (hget : s.entries[h]? = some e₀) (hupd : ∀ rep, upd.reply = some rep → Allowed h rep)
    (hs : AnonRepliesSatisfy Allowed s) :
    AnonRepliesSatisfy Allowed { s with entries := s.entries.set h upd } := by
  intro h' e he rep hrep
  by_cases hh : h = h'
  · subst hh
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at he
    exact hupd rep ((Option.some.inj he) ▸ hrep)
  · rw [List.getElem?_set_ne (by omega)] at he
    exact hs h' e he rep hrep

private theorem anonRepliesSatisfy_of_onBackdoor {Allowed : ℕ → List Bool → Prop}
    {bq : AnonBackQ} {s : AnonState n} (hs : AnonRepliesSatisfy Allowed s) :
    AnonRepliesSatisfy Allowed (fanonOnBackdoor bq s).2 := by
  cases bq with
  | poll => exact hs
  | deliverReq h | deliverReply h =>
    dsimp only [fanonOnBackdoor]
    cases hget : s.entries[h]? with
    | none => exact hs
    | some e₀ =>
      dsimp only
      split_ifs
      · exact anonRepliesSatisfy_set_at hget (hs h e₀ hget) hs
      · exact hs

private theorem anonRepliesSatisfy_of_onInput {Allowed : ℕ → List Bool → Prop}
    {reqDom repDom : ℕ → List Bool → Bool} {i : Fin (n + 1)} {x : AnonInput} {s : AnonState n}
    (hallow : i = 0 → ∀ h rep, x = .sendReply h rep → Allowed h rep)
    (hs : AnonRepliesSatisfy Allowed s) :
    AnonRepliesSatisfy Allowed (fanonOnInput reqDom repDom i x s).2 := by
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | sendReq _ | pollReply _ => exact hs
    | pollReq =>
      dsimp only [fanonOnInput]
      cases s.nextDeliveredReq <;> exact hs
    | sendReply h rep' =>
      dsimp only [fanonOnInput]
      simp only [↓reduceIte]
      split_ifs
      · cases hget : s.entries[h]? with
        | none => exact hs
        | some e₀ =>
          dsimp only
          split_ifs
          · exact anonRepliesSatisfy_set_at hget
              (fun _ hrep => (Option.some.inj hrep).symm ▸ hallow rfl h rep' rfl) hs
          · exact hs
      · exact hs
  · cases x with
    | sendReq payload =>
      dsimp only [fanonOnInput]
      simp only [hi0, ↓reduceIte]
      split_ifs
      · intro h' e he rep hrep
        rcases Nat.lt_trichotomy h' s.entries.length with hlt | rfl | hgt
        · rw [List.getElem?_append_left hlt] at he
          exact hs h' e he rep hrep
        · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at he
          cases he
          simp at hrep
        · rw [List.getElem?_append_right (Nat.le_of_lt hgt),
            List.getElem?_eq_none (by simp; omega)] at he
          cases he
      · exact hs
    | pollReply h'' =>
      dsimp only [fanonOnInput]
      simp only [hi0, ↓reduceIte]
      cases s.entries[h'']? <;> dsimp only <;> try split_ifs
      all_goals exact hs
    | pollReq | sendReply _ _ => simpa [fanonOnInput, hi0] using hs

private theorem fanonOnInput_pollReply_eq_reply
    {reqDom repDom : ℕ → List Bool → Bool} {i : Fin (n + 1)} {h : ℕ}
    {s : AnonState n} {rep : List Bool}
    (hrep : (fanonOnInput reqDom repDom i (.pollReply h) s).1 = some (.reply rep)) :
    ∃ e, s.entries[h]? = some e ∧ e.reply = some rep := by
  by_cases hi0 : i = 0
  · simp [fanonOnInput, hi0] at hrep
  · simp only [fanonOnInput, hi0, ↓reduceIte] at hrep
    cases hget : s.entries[h]? with
    | none => simp [hget] at hrep
    | some e =>
      simp only [hget] at hrep
      split_ifs at hrep
      cases hre : e.reply with
      | none => simp [hre] at hrep
      | some r =>
        simp only [hre, Option.map_some, Option.some.injEq, AnonOutput.reply.injEq] at hrep
        exact ⟨e, rfl, hrep ▸ hre⟩

private theorem fanon_pollReply_succWithin_of_allowed {α : Type} {Resource : Type*}
    {reqDom repDom : ℕ → List Bool → Bool} {C : Finset (Fin (n + 1))} (h0C : 0 ∉ C)
    (Inv : (Fin (n + 1) × AnonInput) ⊕ AdvQ → Prop) (Allowed : ℕ → List Bool → Prop)
    (target : α → Fin (n + 1) × ℕ) (pred : Option AnonOutput → Bool)
    (hpred_none : pred none = false)
    (hpred_nonreply : ∀ o, (∀ rep, o ≠ .reply rep) → pred (some o) = false)
    (hpred_allowed : ∀ a rep, Allowed (target a).2 rep → pred (some (.reply rep)) = false)
    (hallow : ∀ x h rep, Inv (.inl (0, x)) → x = .sendReply h rep → Allowed h rep)
    {Within : ℕ → Resource → AnonExecInstance n AdvQ AdvR α → Prop}
    (hinvW : ∀ κ r cfg, Within κ r cfg →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) (cfg.env κ cfg.aux)) :
    SuccWithin (fun cfg κ =>
      (exec (fanon n reqDom repDom).toProtocol cfg.adv C (fun κ' z' => do
        let a ← cfg.env κ' z'
        let out ← queryParty (target a).1 (.pollReply (target a).2)
        pure (pred out)) κ cfg.aux).eval) Within (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_support_false fun κ r cfg hw b hb => ?_
  obtain ⟨st₀, stFin, hst₀, _, hrun⟩ := mem_support_execMachine_run_ideal_of_init_pure rfl hb
  supp_cases hrun [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_pure,
    Machine.closeEval_pure] with ⟨⟨a, st₁⟩, h₁, ⟨out, st₂⟩, hout, rfl, rfl⟩
  have hrepInv : AnonRepliesSatisfy Allowed st₁.2 :=
    execMachine_ideal_invariant_of_mem_support_runFrom (fanon n reqDom repDom) cfg.adv κ C Inv
      (AnonRepliesSatisfy Allowed)
      (fun i x _ hq _ hs _ hr => by
        supp_cases hr [fanon, StateT.run]
        exact anonRepliesSatisfy_of_onInput
          (fun hi h rep hx => hallow x h rep (hi ▸ hq) hx) hs)
      (fun i x _ hi hs _ hr => by
        supp_cases hr [fanon, StateT.run]
        exact anonRepliesSatisfy_of_onInput (fun h0 _ _ _ => absurd (h0 ▸ hi) h0C) hs)
      (fun _ _ hs _ hr => by
        supp_cases hr [fanon, StateT.run]
        exact anonRepliesSatisfy_of_onBackdoor hs)
      (cfg.env κ cfg.aux) (hinvW κ r cfg hw)
      (fun _ _ he => absurd (hst₀ ▸ he) (by simp)) h₁
  by_cases hcC : (target a).1 ∈ C
  · obtain ⟨rfl, _⟩ := mem_support_execMachine_queryParty_of_mem hcC hout
    exact hpred_none
  · obtain ⟨rfl, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure hcC
      (r := (fanonOnInput reqDom repDom (target a).1 (.pollReply (target a).2) st₁.2).1)
      (s' := (fanonOnInput reqDom repDom (target a).1 (.pollReply (target a).2) st₁.2).2)
      rfl hout
    change pred (fanonOnInput reqDom repDom (target a).1 (.pollReply (target a).2) st₁.2).1 = false
    cases hres : (fanonOnInput reqDom repDom (target a).1 (.pollReply (target a).2) st₁.2).1 with
    | none => exact hpred_none
    | some o =>
      cases o with
      | handle _ => exact hpred_nonreply _ (by simp)
      | req _ _ => exact hpred_nonreply _ (by simp)
      | reply rep =>
        obtain ⟨e, hget, hre⟩ := fanonOnInput_pollReply_eq_reply hres
        exact hpred_allowed a rep (hrepInv _ e hget rep hre)

/-- Query predicate prohibiting issuer `0` from sending any reply via `.sendReply`. -/
@[expose] def AnonNoSendReply {n : ℕ} {AdvQ : Type} :
    ((Fin (n + 1) × AnonInput) ⊕ AdvQ) → Prop
  | .inl (i, .sendReply _ _) => i ≠ 0
  | _ => True

/-- Concrete unauthorized-reply game for `fanon` with honest issuer: the instance `cfg` interacts
with `fanon` and outputs a client-handle pair `(c, h)`, succeeding iff polling `(c, h)` delivers a
reply. -/
@[expose] noncomputable def anonUnauthReplyGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1)))
    (cfg : AnonExecInstance n AdvQ AdvR (Fin (n + 1) × ℕ)) (κ : ℕ) : Game :=
  (exec F.toProtocol cfg.adv C (fun κ' z' => do
    let (c, h) ← cfg.env κ' z'
    let out ← queryParty c (.pollReply h)
    pure (match out with | some (.reply _) => true | _ => false)) κ cfg.aux).eval

/-- With an honest issuer (`0 ∉ C`), no adversary interacting with environments satisfying
`AnonNoSendReply` can ever cause `fanon` to deliver a reply (`SuccWithin` error `0`). -/
theorem fanon_unauthReply_succWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) (h0C : 0 ∉ C)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance n AdvQ AdvR (Fin (n + 1) × ℕ) → Prop)
    (hnoSend : ∀ κ r cfg, Within κ r cfg →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) AnonNoSendReply) (cfg.env κ cfg.aux)) :
    SuccWithin (anonUnauthReplyGame (fanon n reqDom repDom) C) Within (fun _ _ => 0) :=
  fanon_pollReply_succWithin_of_allowed h0C AnonNoSendReply (fun _ _ => False) _root_.id
    (fun out => match out with | some (.reply _) => true | _ => false)
    rfl (fun o ho => by cases o <;> [rfl; rfl; exact (ho _ rfl).elim])
    (fun _ _ h => h.elim) (fun _ _ _ hq hx => absurd rfl (hx ▸ hq)) hnoSend

/-- Query predicate allowing arbitrary anonymous-channel interactions except that any issuer `0`
reply at handle `h₀` must equal `rep₀`. -/
@[expose] def AnonOnlyReplyAt {n : ℕ} {AdvQ : Type} (h₀ : ℕ) (rep₀ : List Bool) :
    ((Fin (n + 1) × AnonInput) ⊕ AdvQ) → Prop
  | .inl (0, .sendReply h rep) => h = h₀ → rep = rep₀
  | _ => True

/-- Concrete reply-integrity game for `fanon` at handle `h₀` and expected issuer reply `rep₀`:
the instance `cfg` outputs a client index `c`, succeeding iff polling `(c, h₀)` yields a reply
`rep ≠ rep₀`. -/
@[expose] noncomputable def anonReplyIntegrityGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1))) (h₀ : ℕ) (rep₀ : List Bool)
    (cfg : AnonExecInstance n AdvQ AdvR (Fin (n + 1))) (κ : ℕ) : Game :=
  (exec F.toProtocol cfg.adv C (fun κ' z' => do
    let c ← cfg.env κ' z'
    let out ← queryParty c (.pollReply h₀)
    pure (match out with | some (.reply rep) => decide (rep ≠ rep₀) | _ => false)) κ cfg.aux).eval

/-- With an honest issuer (`0 ∉ C`), whenever all environment issuer calls at handle `h₀` supply
only `rep₀` (`AnonOnlyReplyAt h₀ rep₀`), polling `h₀` never returns a reply different from `rep₀`
(`SuccWithin` error `0`). -/
theorem fanon_replyIntegrity_succWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) (h0C : 0 ∉ C)
    (h₀ : ℕ) (rep₀ : List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance n AdvQ AdvR (Fin (n + 1)) → Prop)
    (honly : ∀ κ r cfg, Within κ r cfg →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonOnlyReplyAt h₀ rep₀))
        (cfg.env κ cfg.aux)) :
    SuccWithin (anonReplyIntegrityGame (fanon n reqDom repDom) C h₀ rep₀) Within
      (fun _ _ => 0) :=
  fanon_pollReply_succWithin_of_allowed h0C (AnonOnlyReplyAt h₀ rep₀)
    (fun h rep => h = h₀ → rep = rep₀) (fun c => (c, h₀))
    (fun out => match out with | some (.reply rep) => decide (rep ≠ rep₀) | _ => false)
    rfl (fun o ho => by cases o <;> [rfl; rfl; exact (ho _ rfl).elim])
    (fun _ _ hall => by simp [hall rfl]) (fun _ _ _ hq hx hh => (hx ▸ hq) hh) honly

end Integrity

/-! ### Persistent-pseudonym separation (`pseudoAnon`) and deanonymization break (`leakyAnon`) -/

section PseudonymSeparation

/-- Two-client persistent-pseudonym channel identical to `fanon 2` except that `.poll` tags each
pending request with the first entry index submitted by the same client. This satisfies exact global
client-permutation invariance (`anonPermutedExecGame`) yet links requests by the same sender. -/
@[expose] def pseudoAnon (reqDom repDom : ℕ → List Bool → Bool) :
    IdealFunctionality 3 AnonInput AnonOutput AnonBackQ AnonBackR where
  State := AnonState 2
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fanonOnInput reqDom repDom i x s)
  onBackdoor q s := pure <| match q with
    | .poll =>
      let pendingReqs := s.entries.filterMap fun e =>
        if e.reqDelivered then none
        else some (s.entries.findIdx (fun e' => e'.client == e.client), e.req)
      (.snapshot pendingReqs s.pendingReplies, s)
    | .deliverReq _ => fanonOnBackdoor q s
    | .deliverReply _ => fanonOnBackdoor q s

/-- `pseudoAnon` still achieves exact `0` distinguishing advantage under `anonPermutedExecGame`,
proving global client-permutation invariance alone does not exclude persistent-pseudonym linking. -/
theorem pseudoAnon_clientPerm_indistinguishableWithin {AdvQ AdvR : Type}
    (reqDom repDom : ℕ → List Bool → Bool)
    (C : Finset (Fin 3)) (σ : Equiv.Perm (Fin 3))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance 2 AdvQ AdvR Bool → Prop) :
    IndistinguishableWithin
      (anonPermutedExecGame (pseudoAnon reqDom repDom) σ C)
      (anonExecGame (pseudoAnon reqDom repDom) C)
      Within (fun _ _ => 0) := by
  refine Game.indistinguishableWithin_zero_of_eq fun κ _ cfg _ => congrArg ProbComp.eval ?_
  refine exec_ideal_permuteEnv_eq (pseudoAnon reqDom repDom) cfg.adv C σ hfix
    (AnonState.mapClients σ) κ (by simp [pseudoAnon, AnonState.mapClients])
    (fun i x s => by
      dsimp only [pseudoAnon, StateT.run]
      rw [fanonOnInput_client_mapClients reqDom repDom σ h0 i x s, map_pure])
    (fun q s => ?_) cfg.env cfg.aux
  cases q with
  | poll =>
    have hpend : ((s.mapClients σ).entries.filterMap fun e =>
        if e.reqDelivered then none
        else some ((s.mapClients σ).entries.findIdx (fun e' => e'.client == e.client), e.req)) =
        (s.entries.filterMap fun e =>
          if e.reqDelivered then none
          else some (s.entries.findIdx (fun e' => e'.client == e.client), e.req)) := by
      simp only [AnonState.mapClients, List.filterMap_map]
      refine congrArg (fun f => s.entries.filterMap f) (funext fun e => ?_)
      have hidx : (s.entries.map fun e' => { e' with client := σ e'.client }).findIdx
          (fun e' => e'.client == σ e.client) =
          s.entries.findIdx (fun e' => e'.client == e.client) := by
        rw [List.findIdx_map]
        congr 1
        funext a
        by_cases he : a.client = e.client <;> simp [he]
      dsimp only [Function.comp_def]
      rw [hidx]
    have hrep : (s.mapClients σ).pendingReplies = s.pendingReplies := by
      have := congrArg Prod.fst (fanonOnBackdoor_mapClients σ .poll s)
      simpa [fanonOnBackdoor] using (AnonBackR.snapshot.inj this).2
    simp [pseudoAnon, StateT.run, hpend, hrep]
  | deliverReq _ | deliverReply _ =>
    dsimp only [pseudoAnon, StateT.run]
    rw [fanonOnBackdoor_mapClients σ _ s, map_pure]

/-- Explicit 1-query UC adversary checking whether `.poll` returns two pending requests with equal
pseudonym tags. -/
@[expose] def pseudoAnonAdv :
    ExecAdversary 3 AnonInput AnonOutput AnonBackQ AnonBackR Unit Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun () => StateT.lift do
        match ← queryNet (.inr .poll) with
        | .inr (.snapshot [(t₁, _), (t₂, _)] _) => pure (t₁ == t₂)
        | _ => pure false }

/-- Explicit cross-request linking instance against `pseudoAnon`: client `1` sends `[true]` in
`prep`, the challenge submits `[false]`, and `distinguish` polls `pseudoAnonAdv` (making zero
`.pollReply` queries). -/
@[expose] def pseudoAnonCrossReqAdv (z : List Bool) : AnonCrossReqAdv 2 Unit Bool where
  adv := pseudoAnonAdv
  prep := fun _ _ => do
    let _ ← queryParty (1 : Fin 3) (.sendReq [true])
    return [false]
  distinguish := fun _ _ _ => queryAdv ()
  aux := z

private theorem eval_pseudoAnon_crossReq (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (z : List Bool) (hdom₁ : reqDom κ [true] = true) (hdom₂ : reqDom κ [false] = true)
    (c : Fin 3) (hc0 : c ≠ 0) :
    anonCrossReqGame (pseudoAnon reqDom repDom) ∅ c (pseudoAnonCrossReqAdv z) κ =
      PMF.pure (c == 1) := by
  let F := pseudoAnon reqDom repDom
  let M := execMachine F.toProtocol pseudoAnonAdv κ ∅
  let s₁ : AnonState 2 := { secParam := κ, entries := [{ client := 1, req := [true] }] }
  let s₂ : AnonState 2 :=
    { secParam := κ, entries := [{ client := 1, req := [true] }, { client := c, req := [false] }] }
  have h1 : (M.handle (.inl (1, .sendReq [true]))).run ((PUnit.unit, { secParam := κ }) : M.State) =
      pure (some (.handle 0), ((PUnit.unit, s₁) : M.State)) :=
    execMachine_ideal_handle_inl_of_pure F pseudoAnonAdv κ ∅ (Finset.notMem_empty 1) _ _ (by
      simp [F, pseudoAnon, fanonOnInput, hdom₁, s₁, StateT.run])
  have h2 : (M.handle (.inl (c, .sendReq [false]))).run ((PUnit.unit, s₁) : M.State) =
      pure (some (.handle 1), ((PUnit.unit, s₂) : M.State)) :=
    execMachine_ideal_handle_inl_of_pure F pseudoAnonAdv κ ∅ (Finset.notMem_empty c) _ _ (by
      simp [F, pseudoAnon, fanonOnInput, hc0, hdom₂, s₁, s₂, StateT.run])
  have h3 : (M.handle (.inr ())).run ((PUnit.unit, s₂) : M.State) =
      pure (c == 1, ((PUnit.unit, s₂) : M.State)) := by
    refine (execMachine_handle_inr F.toProtocol pseudoAnonAdv κ ∅ () (PUnit.unit, s₂)).trans ?_
    have hpoll : (F.onBackdoor .poll).run s₂ =
        pure (.snapshot [(0, [true]), (if c = 1 then 0 else 1, [false])] [], s₂) := by
      fin_cases c <;> rfl
    uc_norm [pseudoAnonAdv, liftNet, queryNet, corruptRouter_handle_inr_inr,
      IdealFunctionality.toProtocol, StateT.run, hpoll, bind_pure_comp]
    fin_cases c <;> rfl
  have hinit : M.init = pure ((PUnit.unit, { secParam := κ }) : M.State) :=
    execMachine_ideal_init_of_pure_pair F pseudoAnonAdv κ ∅ rfl rfl
  dsimp only [M, F] at hinit h1 h2 h3
  uc_norm [anonCrossReqGame, exec, Machine.run, Machine.link, anonCrossReqProgram,
    pseudoAnonCrossReqAdv, queryParty, queryAdv, hinit, h1, h2, h3]

/-- Exact distinguishing advantage `1` on `anonCrossReqGame` for `pseudoAnon` between honest
clients `1` and `2`, separating cross-request sender unlinkability from global permutation
invariance. -/
theorem advantage_pseudoAnon_crossReq_eq_one (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (z : List Bool) (hdom₁ : reqDom κ [true] = true) (hdom₂ : reqDom κ [false] = true) :
    Game.advantage
        (anonCrossReqGame (pseudoAnon reqDom repDom) ∅ 1 (pseudoAnonCrossReqAdv z) κ)
        (anonCrossReqGame (pseudoAnon reqDom repDom) ∅ 2 (pseudoAnonCrossReqAdv z) κ) = 1 := by
  rw [eval_pseudoAnon_crossReq reqDom repDom κ z hdom₁ hdom₂ 1 (by decide),
    eval_pseudoAnon_crossReq reqDom repDom κ z hdom₁ hdom₂ 2 (by decide),
    Game.advantage_pure_of_ne (by decide)]

/-- Cross-request sender-unlinkability `Game.IndistinguishableWithin` fails for `pseudoAnon`
against any resource class `Within` admitting `pseudoAnonCrossReqAdv z` whenever `ε κ r < 1`. -/
theorem not_pseudoAnon_crossReqUnlink_indistinguishableWithin_lt
    (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (hdom₁ : reqDom κ [true] = true) (hdom₂ : reqDom κ [false] = true)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonCrossReqAdv 2 Unit Bool → Prop)
    (ε : ℕ → Resource → ℝ≥0) (r : Resource)
    (hw : Within κ r (pseudoAnonCrossReqAdv z))
    (hε : ε κ r < 1) :
    ¬ IndistinguishableWithin
        (anonCrossReqGame (pseudoAnon reqDom repDom) ∅ 1)
        (anonCrossReqGame (pseudoAnon reqDom repDom) ∅ 2)
        Within ε :=
  IndistinguishableWithin.not_of_lt κ r (pseudoAnonCrossReqAdv z) hw <| by
    rwa [advantage_pseudoAnon_crossReq_eq_one reqDom repDom κ z hdom₁ hdom₂]

/-- Witness showing `pseudoAnonCrossReqAdv []` satisfies `AnonNoPollHandle` and separating
`fanon` (`0`-error cross-request unlinkability) from `pseudoAnon` (failing at `ε = 0`) on the
same concrete `Within` class. -/
private example :
    let Within : ℕ → Unit → AnonCrossReqAdv 2 Unit Bool → Prop :=
      fun κ _ cfg => ∀ h, OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonNoPollHandle h))
        (cfg.distinguish κ cfg.aux (some (.handle h)))
    let dom : ℕ → List Bool → Bool := fun _ _ => true
    Within 0 () (pseudoAnonCrossReqAdv []) ∧
    IndistinguishableWithin
      (anonCrossReqGame (fanon 2 dom dom) ∅ 1)
      (anonCrossReqGame (fanon 2 dom dom) ∅ 2)
      Within (fun _ _ => 0) ∧
    ¬ IndistinguishableWithin
      (anonCrossReqGame (pseudoAnon dom dom) ∅ 1)
      (anonCrossReqGame (pseudoAnon dom dom) ∅ 2)
      Within (fun _ _ => 0) := by
  intro Within dom
  have hw : Within 0 () (pseudoAnonCrossReqAdv []) := fun h => by
    classical
    simpa [pseudoAnonCrossReqAdv, queryAdv, OracleComp.QueriesSatisfy, ProbOracleComp.query,
      AnonNoPollHandle] using
      OracleComp.IsCostBounded.query
        (cost := fun x => if Sum.elim (fun _ => True) (AnonNoPollHandle h) x then 0 else 1)
        (Sum.inr (Sum.inr ()))
  refine ⟨hw,
    fanon_crossReqUnlink_indistinguishableWithin dom dom ∅ (by decide) (by decide)
      (by decide) (by decide) Within (fun _ _ _ h => h),
    not_pseudoAnon_crossReqUnlink_indistinguishableWithin_lt dom dom 0 [] rfl rfl
      Within (fun _ _ => 0) () hw zero_lt_one⟩

end PseudonymSeparation

section DeanonymizationBreak

/-- Client-index-leaking anonymous-channel functionality identical to `fanon` except that `.poll`
exposes `e.client.val`. -/
@[expose] def leakyAnon (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool) :
    IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR where
  State := AnonState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fanonOnInput reqDom repDom i x s)
  onBackdoor q s := pure <| match q with
    | .poll =>
      let pendingReqs := s.entries.filterMap fun e =>
        if e.reqDelivered then none else some (e.client.val, e.req)
      (.snapshot pendingReqs s.pendingReplies, s)
    | .deliverReq _ => fanonOnBackdoor q s
    | .deliverReply _ => fanonOnBackdoor q s

/-- Explicit 1-query UC adversary against `leakyAnon`: polls `.inr .poll` and returns `true` iff
the head pending request carries client index `1`. -/
@[expose] def leakyAnonAdv :
    ExecAdversary 3 AnonInput AnonOutput AnonBackQ AnonBackR Unit Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun () => StateT.lift do
        match ← queryNet (.inr .poll) with
        | .inr (.snapshot reqs _) => pure (reqs.head?.map (·.1) == some 1)
        | _ => pure false }

/-- Explicit 2-query UC environment against `leakyAnon`: client `1` submits an empty request and
then queries `leakyAnonAdv` for its sender guess. -/
@[expose] def leakyAnonEnv : Environment 3 AnonInput AnonOutput Unit Bool :=
  fun _ _ => do
    let _ ← queryParty (1 : Fin 3) (.sendReq [])
    queryAdv ()

private theorem eval_leakyAnon_exec
    (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (hdom : reqDom κ [] = true) (c : Fin 3) (hc0 : c ≠ 0) :
    (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅
        (fun _ _ => do
          let _ ← queryParty c (.sendReq [])
          queryAdv ()) κ z).eval =
      PMF.pure (c == 1) := by
  let F := leakyAnon 2 reqDom repDom
  let M := execMachine F.toProtocol leakyAnonAdv κ ∅
  let s₁ : AnonState 2 := { secParam := κ, entries := [{ client := c, req := [] }] }
  have h1 : (M.handle (.inl (c, .sendReq []))).run ((PUnit.unit, { secParam := κ }) : M.State) =
      pure (some (.handle 0), ((PUnit.unit, s₁) : M.State)) := by
    refine execMachine_ideal_handle_inl_of_pure F leakyAnonAdv κ ∅ (Finset.notMem_empty c)
      (.sendReq []) (PUnit.unit, { secParam := κ }) ?_
    simp [F, leakyAnon, fanonOnInput, hc0, hdom, s₁, StateT.run]
  have h2 : (M.handle (.inr ())).run ((PUnit.unit, s₁) : M.State) =
      pure (c == 1, ((PUnit.unit, s₁) : M.State)) := by
    refine (execMachine_handle_inr F.toProtocol leakyAnonAdv κ ∅ () (PUnit.unit, s₁)).trans ?_
    uc_norm [leakyAnonAdv, liftNet, queryNet, corruptRouter_handle_inr_inr,
      IdealFunctionality.toProtocol, F, leakyAnon, s₁, StateT.run, List.head?_cons,
      Option.map_some, Option.some_beq_some, bind_pure_comp]
  have hinit : M.init = pure ((PUnit.unit, { secParam := κ }) : M.State) :=
    execMachine_ideal_init_of_pure_pair F leakyAnonAdv κ ∅ rfl rfl
  dsimp only [M, F] at hinit h1 h2
  uc_norm [exec, Machine.run, Machine.link, queryParty, queryAdv, hinit, h1, h2]

private theorem eval_leakyAnon_swapped (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (z : List Bool) (hdom : reqDom κ [] = true) :
    (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅
        (permuteEnv (Equiv.swap 1 2) leakyAnonEnv) κ z).eval =
      PMF.pure false := by
  have hswap : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hperm : permuteEnv (Equiv.swap 1 2) leakyAnonEnv κ z =
      (do
        let _ ← queryParty (2 : Fin 3) (.sendReq [])
        queryAdv ()) := by
    simp only [permuteEnv, leakyAnonEnv, queryParty, queryAdv,
      ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query, sumHandler]
    rw [hswap]
  change (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅
      (fun _ _ => permuteEnv (Equiv.swap 1 2) leakyAnonEnv κ z) κ z).eval = PMF.pure false
  rw [hperm]
  simpa using eval_leakyAnon_exec reqDom repDom κ z hdom 2 (by decide)

/-- Exact distinguishing advantage `1` between `anonPermutedExecGame` and `anonExecGame` for
`leakyAnon` at `⟨leakyAnonAdv, leakyAnonEnv, z⟩`. -/
theorem advantage_leakyAnon_senderSwap_eq_one (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (z : List Bool) (hdom : reqDom κ [] = true) :
    Game.advantage
        (anonPermutedExecGame (leakyAnon 2 reqDom repDom) (Equiv.swap 1 2) ∅
          (AdvQ := Unit) (AdvR := Bool) ⟨leakyAnonAdv, leakyAnonEnv, z⟩ κ)
        (anonExecGame (leakyAnon 2 reqDom repDom) ∅
          (AdvQ := Unit) (AdvR := Bool) ⟨leakyAnonAdv, leakyAnonEnv, z⟩ κ) = 1 := by
  rw [anonPermutedExecGame, anonExecGame, eval_leakyAnon_swapped reqDom repDom κ z hdom,
    show (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅ leakyAnonEnv κ z).eval =
      PMF.pure true from eval_leakyAnon_exec reqDom repDom κ z hdom 1 (by decide),
    Game.advantage_pure_of_ne Bool.false_ne_true]

/-- Sender-swap `Game.IndistinguishableWithin` fails for `leakyAnon` against any resource class
`Within` admitting `⟨leakyAnonAdv, leakyAnonEnv, z⟩` whenever `ε κ r < 1`. -/
theorem not_leakyAnon_senderSwap_indistinguishableWithin_lt
    (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool) (hdom : reqDom κ [] = true)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance 2 Unit Bool Bool → Prop)
    (ε : ℕ → Resource → ℝ≥0) (r : Resource)
    (hw : Within κ r ⟨leakyAnonAdv, leakyAnonEnv, z⟩)
    (hε : ε κ r < 1) :
    ¬ IndistinguishableWithin
        (anonPermutedExecGame (leakyAnon 2 reqDom repDom) (Equiv.swap 1 2) ∅
          (AdvQ := Unit) (AdvR := Bool))
        (anonExecGame (leakyAnon 2 reqDom repDom) ∅)
        Within ε :=
  IndistinguishableWithin.not_of_lt κ r ⟨leakyAnonAdv, leakyAnonEnv, z⟩ hw <| by
    rwa [advantage_leakyAnon_senderSwap_eq_one reqDom repDom κ z hdom]

end DeanonymizationBreak

end Cslib.Crypto.Protocols.UC
