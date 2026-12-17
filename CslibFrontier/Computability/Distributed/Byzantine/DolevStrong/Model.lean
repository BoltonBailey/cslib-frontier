/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup

/-!
# Authenticated Synchronous Broadcast Model and Dolev–Strong Protocol

This module defines the provenance-based authenticated synchronous broadcast model (`SignedChain`,
`AuthProtocol`, `AuthProtocol.WellSigned`, `AuthProtocol.Unforgeable`,
`AuthProtocol.SolvesAuthenticatedBroadcast`, and `AuthProtocol.correctMessagesSent`), proves
trace-provenance unforgeability (`AuthProtocol.Unforgeable.exists_send_of_mem_signers`) and fault
monotonicity (`AuthProtocol.SolvesAuthenticatedBroadcast.mono`), and specifies the
`(t + 1)`-round **Dolev–Strong** protocol (`DolevStrongState`, `decideExtracted`,
`dolevStrongEligible`, `dolevStrongStepOnce`, `dolevStrongRound`, and `dolevStrong`) after
[Dolev and Strong][DolevStrong1983] (§4, Theorem 3, pp. 662–663).

## Main definitions

* `Cslib.Distributed.Byzantine.SignedChain`: broadcast value paired with a list of attached
  signers.
* `Cslib.Distributed.Byzantine.AuthProtocol`: synchronous signed-message broadcast protocol with
  `AuthProtocol.selectMsg`, `AuthProtocol.state`, `AuthProtocol.receivedAt`,
  `AuthProtocol.decision`, `AuthProtocol.WellSigned`, `AuthProtocol.Unforgeable`,
  `AuthProtocol.SolvesAuthenticatedBroadcast`, and `AuthProtocol.correctMessagesSent`.
* `Cslib.Distributed.Byzantine.DolevStrongState`, `Cslib.Distributed.Byzantine.decideExtracted`,
  `Cslib.Distributed.Byzantine.dolevStrongEligible`,
  `Cslib.Distributed.Byzantine.dolevStrongStepOnce`,
  `Cslib.Distributed.Byzantine.dolevStrongRound`, `Cslib.Distributed.Byzantine.dolevStrong`:
  state and transitions of the `(t + 1)`-round Dolev–Strong protocol.

## Main results

* `Cslib.Distributed.Byzantine.AuthProtocol.Unforgeable.exists_send_of_mem_signers`: any received
  chain carrying a correct process's signature traces back to an authentic emission by that process.

## References

* [D. Dolev, H. R. Strong, *Authenticated algorithms for Byzantine agreement*][DolevStrong1983]
-/

public section

namespace Cslib.Distributed.Byzantine

/-- A signed broadcast message carrying a root `value` and a list `signers` of processes whose
signatures are attached to it. -/
@[ext]
structure SignedChain (P V : Type*) where
  /-- Broadcast value at the root of the signature chain. -/
  value : V
  /-- Processes whose signatures are attached to this chain (outermost-first in `dolevStrong`). -/
  signers : List P
  deriving @[expose] DecidableEq

/-- A deterministic synchronous signed-message broadcast protocol on `P` over value domain `V` with
distinguished broadcaster `dealer`.

Only `dealer` receives the broadcast input (`initDealer`); all other processes start in
`initOther i`, independent of the input. In round `r + 1` (step `r`), process `j` in state `s` sends
`send r j s i` to `i`, and `i` moves to `update r i s m`, where `m j` is the list of chains received
from `j`. Process `i`'s decision in state `s` is `output i s`. -/
structure AuthProtocol (P V State : Type*) (dealer : P) where
  /-- Initial state of `dealer` given its input value. -/
  initDealer : V → State
  /-- Initial state of a non-dealer process `i`. -/
  initOther : P → State
  /-- `send r j s i`: signed chains sent by `j` in state `s` to `i` in round `r + 1`. -/
  send : ℕ → P → State → P → List (SignedChain P V)
  /-- `update r i s m`: state of `i` after round `r + 1` upon receiving `m j` from each `j`. -/
  update : ℕ → P → State → (P → List (SignedChain P V)) → State
  /-- Decision value read from process `i`'s local state. -/
  output : P → State → V

namespace AuthProtocol

section Model

variable {P V S : Type*} {dealer : P} [DecidableEq P] (π : AuthProtocol P V S dealer)

/-- Faulty-versus-honest message selector at step `r` under global state `σ`: faulty processes in
`F` inject `adv r src i`, while correct processes send `π.send r src (σ src) i`. -/
@[expose] def selectMsg (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V))
    (r : ℕ) (σ : P → S) (src i : P) : List (SignedChain P V) :=
  if src ∈ F then adv r src i else π.send r src (σ src) i

/-- Local state of process `i` after `r` rounds on `dealer` input `input` when processes in `F` are
faulty and send `adv r j i` in round `r + 1`. -/
@[expose] def state (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V) :
    ℕ → P → S
  | 0, i => if i = dealer then π.initDealer input else π.initOther i
  | r + 1, i => π.update r i (state F adv input r i)
      (fun src => π.selectMsg F adv r (state F adv input r) src i)

/-- Chains delivered from `src` to `i` in round `r + 1` (step `r`). -/
@[expose] def receivedAt (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V)
    (r : ℕ) (src i : P) : List (SignedChain P V) :=
  π.selectMsg F adv r (π.state F adv input r) src i

/-- Decision of process `i` after `R` rounds. -/
@[expose] def decision (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V)
    (R : ℕ) (i : P) : V :=
  π.output i (π.state F adv input R i)

/-- Honest signature discipline: whenever `π.send` for process `j` at step `r` emits a chain `c`,
every signer `k ∈ c.signers` with `k ≠ j` appeared on a chain for `c.value` that `j` received in
some earlier step `r' < r`. Each witness authenticates a value and signer independently.
Neither the order of signers nor the inner chain is authenticated. -/
@[expose] def WellSigned : Prop :=
  ∀ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (r : ℕ) (j dst : P)
    (c : SignedChain P V), c ∈ π.send r j (π.state F adv input r j) dst →
    ∀ k ∈ c.signers, k ≠ j →
      ∃ r' < r, ∃ src : P, ∃ c₀ ∈ π.receivedAt F adv input r' src j,
        c₀.value = c.value ∧ k ∈ c₀.signers

/-- Adversarial unforgeability: in round `r + 1` (step `r`), a faulty process `j ∈ F` can only
include a correct process `k ∉ F` in `c.signers` if `k` genuinely emitted a chain for `c.value`
carrying `k`'s signature in some earlier step `r' < r`. In particular, a faulty sender may recombine
signatures on the same value, even reversing the order in which the signers appeared. -/
@[expose] def Unforgeable (F : Finset P) (input : V) (adv : ℕ → P → P → List (SignedChain P V)) :
    Prop :=
  ∀ (r : ℕ), ∀ j ∈ F, ∀ (i : P), ∀ c ∈ adv r j i, ∀ k ∈ c.signers, k ∉ F →
    ∃ r' < r, ∃ dst : P, ∃ c' ∈ π.send r' k (π.state F adv input r' k) dst,
      c'.value = c.value ∧ k ∈ c'.signers

/-- **Signature provenance.** In a well-signed protocol against an unforgeable adversary, whenever
process `i` receives a chain `c` from `src` at step `r` containing a correct signer `k ∉ F`,
process `k` genuinely emitted a chain for `c.value` carrying `k`'s signature either at an earlier
step `r' < r`, or at step `r` itself with `src = k`. -/
theorem Unforgeable.exists_send_of_mem_signers {π : AuthProtocol P V S dealer}
    (hws : π.WellSigned) {F : Finset P} {input : V} {adv : ℕ → P → P → List (SignedChain P V)}
    (hunf : π.Unforgeable F input adv) :
    ∀ (r : ℕ) (src i : P) (c : SignedChain P V),
      c ∈ π.receivedAt F adv input r src i → ∀ k ∈ c.signers, k ∉ F →
        ∃ r', (r' < r ∨ (r' = r ∧ src = k)) ∧
          ∃ dst : P, ∃ c' ∈ π.send r' k (π.state F adv input r' k) dst,
            c'.value = c.value ∧ k ∈ c'.signers := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro src i c hrec k hkC hkF
    unfold receivedAt selectMsg at hrec
    split_ifs at hrec with hsrc
    · exact (hunf r src hsrc i c hrec k hkC hkF).imp fun _ ⟨hr', h⟩ => ⟨Or.inl hr', h⟩
    · rcases eq_or_ne k src with rfl | hksrc
      · exact ⟨r, Or.inr ⟨rfl, rfl⟩, i, c, hrec, rfl, hkC⟩
      · obtain ⟨r₁, hr₁, src₁, c₀, hc₀, hval₀, hk₀⟩ := hws F adv input r src i c hrec k hkC hksrc
        obtain ⟨r', hr', dst, c', hc', hval', hk'⟩ := ih r₁ hr₁ src₁ src c₀ hc₀ k hk₀ hkF
        exact ⟨r', Or.inl (by omega), dst, c', hc', hval'.trans hval₀, hk'⟩

/-- `π` solves synchronous authenticated broadcast against up to `t` Byzantine faults in `R`
rounds: `π` is well-signed, all correct processes agree after `R` rounds against any unforgeable
adversary of size at most `t`, and when `dealer` is correct they decide `dealer`'s `input`. -/
structure SolvesAuthenticatedBroadcast (t R : ℕ) : Prop where
  /-- Honest transitions never forge signatures of other processes. -/
  wellSigned : π.WellSigned
  /-- Agreement: all correct processes decide the same value after `R` rounds. -/
  agreement : ∀ F : Finset P, F.card ≤ t →
    ∀ (adv : ℕ → P → P → List (SignedChain P V)) (input : V),
      π.Unforgeable F input adv → ∀ i ∉ F, ∀ j ∉ F,
        π.decision F adv input R i = π.decision F adv input R j
  /-- Validity: if `dealer` is correct, all correct processes decide `input` after `R` rounds. -/
  validity : ∀ F : Finset P, F.card ≤ t → dealer ∉ F →
    ∀ (adv : ℕ → P → P → List (SignedChain P V)) (input : V),
      π.Unforgeable F input adv → ∀ i ∉ F, π.decision F adv input R i = input

/-- Tolerating `t` faults implies tolerating `t' ≤ t` faults. -/
theorem SolvesAuthenticatedBroadcast.mono {π : AuthProtocol P V S dealer} {t t' R : ℕ}
    (h : π.SolvesAuthenticatedBroadcast t R) (ht : t' ≤ t) :
    π.SolvesAuthenticatedBroadcast t' R where
  wellSigned := h.wellSigned
  agreement F hF := h.agreement F (hF.trans ht)
  validity F hF := h.validity F (hF.trans ht)

/-- Total point-to-point signed chains emitted by correct processes (`∉ F`) across all recipients
over the first `R` rounds. -/
@[expose] def correctMessagesSent [Fintype P] (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ,
    (π.send r j (π.state F adv input r j) i).length

end Model

end AuthProtocol

/-! ### The Dolev–Strong protocol -/

/-- Local process state in the Dolev–Strong protocol: at most two extracted candidate values and the
newly cosigned chains queued to forward in the next round. -/
@[ext]
structure DolevStrongState (P V : Type*) where
  /-- Distinct values extracted from valid chains so far (capped at length `≤ 2`). -/
  extracted : List V
  /-- Chains cosigned in the most recent round to be forwarded in the next round. -/
  toRelay : List (SignedChain P V)
  deriving @[expose] DecidableEq

/-- Decision rule for `dolevStrong`: output `v` when `extracted` is the unique singleton `[v]`, and
fall back to `v₀` when zero or at least two values were extracted. -/
@[expose] def decideExtracted {V : Type*} : List V → V → V
  | [v], _ => v
  | _, v₀ => v₀

/-- Step-eligibility predicate for `dolevStrong` ([Dolev and Strong][DolevStrong1983], §4,
Theorem 3, pp. 662–663): at step `r` (phase `r + 1`), process `i` in state `s` accepts an incoming
chain `c` iff `c` is rooted at `dealer` (`c.signers.getLast? = some dealer`), has exact phase length
`c.signers.length = r + 1` with `Nodup` signers excluding `i`, carries a fresh value
`c.value ∉ s.extracted`, and `s.extracted` has not yet reached its two-value cap. -/
abbrev dolevStrongEligible {P V : Type*}
    (dealer i : P) (r : ℕ) (s : DolevStrongState P V) (c : SignedChain P V) : Prop :=
  c.signers.getLast? = some dealer ∧ i ∉ c.signers ∧ c.signers.Nodup ∧
    c.signers.length = r + 1 ∧ c.value ∉ s.extracted ∧ s.extracted.length < 2

/-- Extract at most one new eligible value (from the minimum sender `j` offering one) and prepend
its cosigned chain to `s.toRelay`. Running this twice per round suffices because `s.extracted` is
capped at length `2`. -/
@[expose] def dolevStrongStepOnce {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
    (dealer i : P) (r : ℕ) (m : P → List (SignedChain P V))
    (s : DolevStrongState P V) : DolevStrongState P V :=
  let elig (c : SignedChain P V) : Bool := decide (dolevStrongEligible dealer i r s c)
  let senders := (Finset.univ : Finset P).filter fun j => (m j).any elig
  if h : senders.Nonempty then
    let j₀ := senders.min' h
    match (m j₀).find? elig with
    | some c => ⟨c.value :: s.extracted, ⟨c.value, i :: c.signers⟩ :: s.toRelay⟩
    | none => s
  else
    s

/-- One round of local state update for `dolevStrong` at step `r ≤ t`. -/
@[expose] def dolevStrongRound {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
    (dealer : P) (t : ℕ) (i : P) (r : ℕ) (s : DolevStrongState P V)
    (m : P → List (SignedChain P V)) : DolevStrongState P V :=
  let step1 := dolevStrongStepOnce dealer i r m ⟨s.extracted, []⟩
  let step2 := dolevStrongStepOnce dealer i r m step1
  ⟨step2.extracted, if r < t then step2.toRelay else []⟩

/-- **The Dolev–Strong `(t + 1)`-round authenticated broadcast protocol**
([Dolev and Strong][DolevStrong1983], §4, Theorem 3, pp. 662–663), with broadcaster `dealer`,
default fallback value `v₀`, and fault bound `t`.

This formalization enforces dealer-rooted exact-phase-length chains (`dolevStrongEligible`:
`c.signers.getLast? = some dealer`, `c.signers.length = r + 1`, `c.signers.Nodup`, `i ∉ c.signers`),
forwards queued chains only to recipients `dst ∉ c.signers` (so every emitted chain has
`c.signers.length = r + 1 ≤ t + 1`), incorporates Theorem 3's two-value relay cap
(`extracted.length ≤ 2`) over arbitrary `[DecidableEq V]` with deterministic sender tie-breaking via
`[LinearOrder P]`, and models signatures via trace provenance (`AuthProtocol.WellSigned` and
`AuthProtocol.Unforgeable`) rather than nested cryptographic primitives. -/
@[expose] def dolevStrong (P V : Type*) [Fintype P] [LinearOrder P] [DecidableEq V]
    (dealer : P) (v₀ : V) (t : ℕ) : AuthProtocol P V (DolevStrongState P V) dealer where
  initDealer v := ⟨[v], [⟨v, [dealer]⟩]⟩
  initOther _ := ⟨[], []⟩
  send r _ s dst := if r ≤ t then s.toRelay.filter (fun c => decide (dst ∉ c.signers)) else []
  update r i s m := if r ≤ t then dolevStrongRound dealer t i r s m else s
  output _ s := decideExtracted s.extracted v₀

end Cslib.Distributed.Byzantine
