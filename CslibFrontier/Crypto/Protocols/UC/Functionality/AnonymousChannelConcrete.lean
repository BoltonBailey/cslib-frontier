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
library characterizations of `fanon` and `leakyAnon`, not cited theorems from [Canetti2020]:

* **Sender anonymity / client-identity unlinkability
  (`fanon_senderAnonymity_indistinguishableWithin`,
  `fanon_honestClientSwap_indistinguishableWithin`):** for any static corruption set `C` and any
  client permutation `σ` fixing the issuer (`σ 0 = 0`) and corrupted parties (`∀ i ∈ C, σ i = i`),
  permuting client queries in the environment leaves the joint execution distribution of `fanon`
  identical, yielding concrete `0` distinguishing advantage across arbitrary concrete resource
  predicates `Within`.
* **Unauthorized-reply impossibility (`fanon_unauthReply_succWithin`) and reply integrity
  (`fanon_replyIntegrity_succWithin`):** when the issuer `0` is honest (`0 ∉ C`), no adversary can
  induce `fanon` to deliver a reply without an issuer `.sendReply` call, nor forge a different reply
  at an entry whose issuer calls at handle `h₀` only ever supply `rep₀`.
* **Sharp deanonymization separation (`advantage_leakyAnon_senderSwap_eq_one`,
  `not_leakyAnon_senderSwap_indistinguishableWithin_lt`):** modifying only the `.poll` backdoor of
  `fanon` to expose raw client indices (`leakyAnon`) yields an explicit adversary `leakyAnonAdv` and
  environment `leakyAnonEnv` with exact advantage `1`, refuting sender-swap
  `Game.IndistinguishableWithin` below error `1` for any `Within` admitting `⟨leakyAnonAdv,
  leakyAnonEnv, z⟩`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AnonExecInstance`: named record bundling an adversary `adv`,
  environment `env`, and auxiliary input `aux`.
* `Cslib.Crypto.Protocols.UC.anonExecGame`,
  `Cslib.Crypto.Protocols.UC.anonPermutedExecGame`: concrete UC execution games under client
  permutations via `Cslib.Crypto.Protocols.UC.permuteEnv`.
* `Cslib.Crypto.Protocols.UC.AnonNoSendReply`, `Cslib.Crypto.Protocols.UC.anonUnauthReplyGame`:
  unauthorized-reply game for honest issuers.
* `Cslib.Crypto.Protocols.UC.AnonOnlyReplyAt`, `Cslib.Crypto.Protocols.UC.anonReplyIntegrityGame`:
  reply-integrity game for honest issuers.
* `Cslib.Crypto.Protocols.UC.leakyAnon`, `Cslib.Crypto.Protocols.UC.leakyAnonAdv`,
  `Cslib.Crypto.Protocols.UC.leakyAnonEnv`: client-index-leaking channel variant and explicit
  deanonymizing attack.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fanon_anonPermuteEnv_eq`
* `Cslib.Crypto.Protocols.UC.fanon_senderAnonymity_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fanon_honestClientSwap_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fanon_unauthReply_succWithin`
* `Cslib.Crypto.Protocols.UC.fanon_replyIntegrity_succWithin`
* `Cslib.Crypto.Protocols.UC.advantage_leakyAnon_senderSwap_eq_one`
* `Cslib.Crypto.Protocols.UC.not_leakyAnon_senderSwap_indistinguishableWithin_lt`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: background for the
  execution and UC emulation model adapted in `CslibFrontier.Crypto.Protocols.UC.Execution`. (The
  concrete bounds and separations below are original characterizations of `fanon` and `leakyAnon`.)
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

/-! ### Client-permutation games and sender anonymity for `fanon` -/

section SenderAnonymity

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

/-- Concrete UC sender-anonymity bound for `fanon`: for any client permutation `σ` fixing the
issuer `0` and all corrupted parties `C`, permuting client queries has distinguishing advantage `0`
under arbitrary concrete resource predicates `Within`. -/
theorem fanon_senderAnonymity_indistinguishableWithin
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

/-- Concrete UC sender-unlinkability specialization for any two honest clients `c₁ ≠ 0` and
`c₂ ≠ 0` (`c₁ ∉ C`, `c₂ ∉ C`): swapping `c₁` and `c₂` yields exact distinguishing advantage `0`. -/
theorem fanon_honestClientSwap_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1)))
    {c₁ c₂ : Fin (n + 1)} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    {Resource : Type*}
    (Within : ℕ → Resource → AnonExecInstance n AdvQ AdvR Bool → Prop) :
    IndistinguishableWithin
      (anonPermutedExecGame (fanon n reqDom repDom) (Equiv.swap c₁ c₂) C)
      (anonExecGame (fanon n reqDom repDom) C)
      Within (fun _ _ => 0) :=
  fanon_senderAnonymity_indistinguishableWithin reqDom repDom C (Equiv.swap c₁ c₂)
    (Equiv.swap_apply_of_ne_of_ne hc₁0.symm hc₂0.symm)
    (fun _ hi => Equiv.swap_apply_of_ne_of_ne (fun h => hc₁C (h ▸ hi)) (fun h => hc₂C (h ▸ hi)))
    Within

end SenderAnonymity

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

/-! ### Sharp deanonymization separation (`leakyAnon`) -/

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
