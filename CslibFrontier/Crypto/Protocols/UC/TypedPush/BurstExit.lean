/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Core
public import Mathlib.Data.Fintype.BigOperators

/-!
# Subsystem Boundary Routing and Automatic Reactive Burst-Exit Bounds for `UC.TypedPush`

This module defines the closed-subsystem boundary routing vocabulary (`SubWiring`, `SubCompState`,
`SubToken`, `SubExitsWithin`) on top of `TypedPush.Core`'s `PortSig.dual`, `WireDest`, and
`ActiveToken`, together with local reactive-time cascade budgets (`CascadeSpec`,
`PushComponent.CascadeBounded`, `SubReactiveWiring`) for `Cslib.Crypto.Protocols.UC.TypedPush`,
**without** Canetti's cumulative import tokens ([Canetti2020], §3.2):

* `SubWiring` routes each internal node output through `WireDest extSig.dual subSig`: `.toEnv`
  exits the subsystem on an output port of `extSig`, while `.toNode` routes internally within
  `Sub`.
* `SubCompState` pairs internal component states with `halted : Finset Sub`, intentionally omitting
  `SchedulerState`'s `env`, `token`, `trace`, `wireLog`, and `output` fields because an
  encapsulated subsystem has no outer `EnvComponent` state and records no scheduler transcript log
  or decision bit across a single burst; `SubToken` packages the `ActiveToken.node` payload and
  connects directly to `ActiveToken` via `SubToken.toActiveToken` and `SubToken.ofActiveToken?`.
* Each `PushComponent` classifies its local ports into trigger/reply inputs and sub-call/return
  outputs via `CascadeSpec` (`isReplyIn`, `isCallOut`) and tracks per-component reply-round
  budgets via `PushComponent.CascadeBounded`.
* Any finite static subsystem `(sub, Wsub)` whose internal `.toNode` edges respect a strict rank
  hierarchy (`SubReactiveWiring`) exits every internal activation cascade within
  `reactiveBurstFuel rank t R` steps (`reactiveBurstFuel rank t R - 1` internal `.toNode` hops
  plus exit) while preserving its componentwise invariant (`subExitsWithin_of_subReactiveWiring`).

**Scope:** this module lands the self-contained rank-budget burst-exit definitions and theorem
over `SubWiring`/`SubCompState`/`SubExitsWithin`; `SubExitsWithin` is not yet bridged to
`TypedPush.Link`'s `runFrom` / `step` here. Downstream global reactive-time termination, `PushRole`
specialization, and subsystem encapsulation consumers are tracked in `#8377`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.SubWiring`, `SubCompState`, `SubToken`,
  `SubToken.toActiveToken`, `SubToken.ofActiveToken?`, `SubExitsWithin`: closed subsystem boundary
  wiring (`WireDest extSig.dual subSig`), encapsulated node/halted state, `ActiveToken.node`
  token adapters, and finite-step internal exit predicate.
* `Cslib.Crypto.Protocols.UC.TypedPush.CascadeSpec`, `leafCascadeSpec`,
  `PushComponent.CascadeBounded`: local port cascade classifications and per-component budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubReactiveWiring`, `rankBudget`, `reactiveBurstFuel`:
  rank-respecting internal subsystem wiring predicate and explicit burst step budget.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.SubToken.ofActiveToken?_toActiveToken`,
  `SubToken.ofActiveToken?_ofDest`: `ActiveToken` and `ActiveToken.ofDest` bridge lemmas for
  `SubToken` and `WireDest`.
* `Cslib.Crypto.Protocols.UC.TypedPush.subExitsWithin_zero`,
  `subExitsWithin_succ_of_mem_halted`, `subExitsWithin_succ_of_not_mem_halted`: zero-fuel
  refutation and halted/live single-step `_iff` characterizations for opaque `SubExitsWithin`.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushComponent.cascadeBounded_leaf`: zero-budget
  `CascadeBounded` witness for leaf components making no sub-calls.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.subExitsWithin_of_subReactiveWiring`: automatic internal
  subsystem exit bound within `reactiveBurstFuel rank t R` steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation)
  and §3.2 (import-bounded runtime motivation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

/-! ### Section 1: Minimal subsystem boundary routing and exit predicate -/

section SubsystemBoundary

/-- Internal output wiring of a subsystem `Sub` exiting to external boundary `extSig` via
`WireDest extSig.dual subSig`: `.toEnv` exits on `extSig.OutPort`, while `.toNode` routes
internally within `Sub`. -/
structure SubWiring {Sub : Type} (extSig : PortSig) (subSig : Sub → PortSig) : Type where
  /-- Output routing from each internal node either out to `extSig.OutPort` (`toEnv`) or
  internally within `Sub` (`toNode`). -/
  fromSub : (i : Sub) → (p : (subSig i).OutPort) →
    WireDest extSig.dual subSig ((subSig i).outMsg p)

/-- Private encapsulated state of a subsystem: internal node states together with the set of
halted internal components (omitting `SchedulerState`'s `env`, `token`, `trace`, `wireLog`, and
`output` fields since an encapsulated subsystem has no outer environment state or log). -/
structure SubCompState {Sub : Type} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) : Type where
  /-- Local states of all internal components. -/
  node : (i : Sub) → (sub i).State
  /-- Internal components that have halted. -/
  halted : Finset Sub

/-- An in-flight internal activation token within subsystem `Sub` (the `ActiveToken.node` payload
of `Core.lean`). -/
structure SubToken {Sub : Type} (subSig : Sub → PortSig) : Type where
  /-- Active internal component holding the token. -/
  node : Sub
  /-- Typed local input delivered to `node`. -/
  input : PortInput (subSig node)

/-- Embed a subsystem token directly as `ActiveToken.node tok.node tok.input`. -/
@[expose] def SubToken.toActiveToken {Sub : Type} {subSig : Sub → PortSig}
    (envSig : PortSig) (tok : SubToken subSig) : ActiveToken envSig subSig :=
  .node tok.node tok.input

/-- Recover a `SubToken` when an `ActiveToken` targets an internal node (`none` on `.env`). -/
@[expose] def SubToken.ofActiveToken? {Sub : Type} {envSig : PortSig} {subSig : Sub → PortSig} :
    ActiveToken envSig subSig → Option (SubToken subSig)
  | .env _ => none
  | .node target input => some ⟨target, input⟩

@[simp, scoped grind =, typed_push_simps]
theorem SubToken.ofActiveToken?_toActiveToken {Sub : Type} {subSig : Sub → PortSig}
    (envSig : PortSig) (tok : SubToken subSig) :
    SubToken.ofActiveToken? (tok.toActiveToken envSig) = some tok := rfl

@[simp, scoped grind =, typed_push_simps]
theorem SubToken.ofActiveToken?_ofDest {Sub : Type} {envSig : PortSig}
    {subSig : Sub → PortSig} {M : Type} (dest : WireDest envSig subSig M) (msg : M) :
    SubToken.ofActiveToken? (ActiveToken.ofDest dest msg) =
      match dest with
      | .toEnv _ _ => none
      | .toNode dst q heq => some ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ := by
  cases dest <;> rfl

/-- Parameterized bounded-step subsystem exit predicate: every burst starting at `(tok, cs)`
either exits within `k` activations (satisfying `Post`) or hits an internal node `dst` with
`stop dst = true` (satisfying `Cont`). -/
private def SubExitsUntil {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (stop : Sub → Bool)
    (Post : SubCompState sub → Prop)
    (Cont : SubToken subSig → SubCompState sub → Prop) :
    ℕ → SubToken subSig → SubCompState sub → Prop
  | 0, _, _ => False
  | k + 1, tok, cs =>
    if tok.node ∈ cs.halted then Post cs
    else ∀ out s',
      (out, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
      let cs' : SubCompState sub := { cs with node := Function.update cs.node tok.node s' }
      match out with
      | .yield => Post cs'
      | .halt => Post { cs' with halted := insert tok.node cs'.halted }
      | .emit p msg =>
        match Wsub.fromSub tok.node p with
        | .toEnv _ _ => Post cs'
        | .toNode dst q heq =>
          if stop dst then Cont ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs'
          else SubExitsUntil sub Wsub stop Post Cont k ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs'

/-- Internal termination predicate: every burst inside `Sub` starting at `(tok, cs)` exits within
`k` activations (`k - 1` internal `.toNode` hops plus exit) and preserves `Inv` upon exit. -/
def SubExitsWithin {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (Inv : SubCompState sub → Prop) : ℕ → SubToken subSig → SubCompState sub → Prop :=
  SubExitsUntil sub Wsub (fun _ => false) Inv (fun _ _ => False)

/-- Zero activation fuel never suffices for `SubExitsWithin`. -/
@[simp, scoped grind =, typed_push_simps]
theorem subExitsWithin_zero {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (Inv : SubCompState sub → Prop) (tok : SubToken subSig) (cs : SubCompState sub) :
    SubExitsWithin sub Wsub Inv 0 tok cs ↔ False :=
  Iff.rfl

/-- A halted internal node exits immediately at fuel `k + 1` iff `Inv cs` holds. -/
@[scoped grind =, typed_push_simps]
theorem subExitsWithin_succ_of_mem_halted {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {Inv : SubCompState sub → Prop} {k : ℕ} {tok : SubToken subSig} {cs : SubCompState sub}
    (h : tok.node ∈ cs.halted) :
    SubExitsWithin sub Wsub Inv (k + 1) tok cs ↔ Inv cs := by
  simp only [SubExitsWithin, SubExitsUntil, h, ↓reduceIte]

/-- A live internal node exits within `k + 1` activations iff every supported output exits
preserving `Inv` or routes `.toNode` into `SubExitsWithin` with remaining budget `k`. -/
theorem subExitsWithin_succ_of_not_mem_halted {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {Inv : SubCompState sub → Prop} {k : ℕ} {tok : SubToken subSig} {cs : SubCompState sub}
    (hh : tok.node ∉ cs.halted) :
    SubExitsWithin sub Wsub Inv (k + 1) tok cs ↔
      ∀ out s',
        (out, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
        let cs' : SubCompState sub := { cs with node := Function.update cs.node tok.node s' }
        match out with
        | .yield => Inv cs'
        | .halt => Inv { cs' with halted := insert tok.node cs'.halted }
        | .emit p msg =>
          match Wsub.fromSub tok.node p with
          | .toEnv _ _ => Inv cs'
          | .toNode dst q heq =>
            SubExitsWithin sub Wsub Inv k ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs' := by
  simp only [SubExitsWithin, SubExitsUntil, hh, Bool.false_eq_true, ↓reduceIte]
  rfl

end SubsystemBoundary

/-! ### Section 2: Cascade specifications, reactive subsystem wiring, and exit bounds -/

section ReactiveCascade

/-- Classification of a `PushComponent`'s local ports into trigger/reply inputs and sub-call/return
outputs, preventing mutual ping-pong without runtime import tokens. -/
structure CascadeSpec (sig : PortSig) : Type where
  /-- `true` on input ports receiving replies to an outstanding sub-call; `false` on fresh
  trigger/call input ports. -/
  isReplyIn : sig.InPort → Bool
  /-- `true` on output ports issuing a sub-call downward; `false` on return/exit output ports. -/
  isCallOut : sig.OutPort → Bool

/-- Trivial leaf `CascadeSpec` for protocols or stateless forwarders making no sub-calls. -/
@[expose] def leafCascadeSpec (sig : PortSig) : CascadeSpec sig where
  isReplyIn _ := false
  isCallOut _ := false

/-- Single-step invariant preservation condition for `PushComponent.CascadeBounded`. -/
private def CascadeStep {sig : PortSig} (C : PushComponent sig) (spec : CascadeSpec sig) (t : ℕ)
    (Inv : ℕ → C.State → Prop) : Prop :=
  ∀ {k s inp out s'}, Inv k s → (out, s') ∈ (C.handle inp s).eval.support →
    if spec.isReplyIn inp.1 then
      match out with
      | .emit q _ => if spec.isCallOut q then 1 ≤ k ∧ Inv (k - 1) s' else Inv t s'
      | _ => Inv t s'
    else Inv t s'

/-- **Reactive-time cascade budget `t` for a `PushComponent`**: starting from `Inv t s₀`, fresh
trigger inputs (`isReplyIn = false`) restore `Inv t s'`, while reply inputs (`isReplyIn = true`)
either consume `1` round budget (`1 ≤ k ∧ Inv (k - 1) s'`) when issuing a sub-call
(`isCallOut = true`) or restore `Inv t s'` when returning, yielding, or halting. -/
@[expose] def PushComponent.CascadeBounded {sig : PortSig} (C : PushComponent sig)
    (spec : CascadeSpec sig) (t : ℕ) : Prop :=
  ∃ Inv : ℕ → C.State → Prop,
    (∀ s₀ ∈ C.init.eval.support, Inv t s₀) ∧
    (∀ {k s inp out s'}, Inv k s → (out, s') ∈ (C.handle inp s).eval.support →
      if spec.isReplyIn inp.1 then
        match out with
        | .emit q _ => if spec.isCallOut q then 1 ≤ k ∧ Inv (k - 1) s' else Inv t s'
        | _ => Inv t s'
      else Inv t s')

/-- Every `PushComponent` is trivially `CascadeBounded (leafCascadeSpec sig) 0`. -/
theorem PushComponent.cascadeBounded_leaf {sig : PortSig} (C : PushComponent sig) :
    C.CascadeBounded (leafCascadeSpec sig) 0 :=
  ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

/-- Internal subsystem wiring respects `rank` and `specs`: every `.toNode` edge from a sub-call
port targets a strictly lower-ranked node, and every `.toNode` edge from a return port targets a
strictly higher-ranked reply port. `.toEnv` exits are unrestricted. -/
@[expose] def SubReactiveWiring {Sub : Type} {extSig : PortSig} {subSig : Sub → PortSig}
    (Wsub : SubWiring extSig subSig) (specs : (i : Sub) → CascadeSpec (subSig i))
    (rank : Sub → ℕ) : Prop :=
  ∀ (i : Sub) (p : (subSig i).OutPort),
    match Wsub.fromSub i p with
    | .toEnv _ _ => True
    | .toNode dst r _ =>
      if (specs i).isCallOut p then
        rank dst < rank i
      else
        rank i < rank dst ∧ (specs dst).isReplyIn r = true

/-- Sum of budgets `k i` across all nodes of rank `r`. -/
@[expose] def rankBudget {Node : Type} [Fintype Node] (rank k : Node → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Node, if rank i = r then k i else 0

/-- Worst-case step budget for one non-environment cascade starting at rank `≤ r`. -/
@[expose] def reactiveBurstFuel {Node : Type} [Fintype Node] (rank t : Node → ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (1 + reactiveBurstFuel rank t r) * (rankBudget rank t (r + 1) + 1) + 1

private theorem rankBudget_le_of_le {Node : Type} [Fintype Node] (rank k t : Node → ℕ) (r : ℕ)
    (hle : ∀ i, rank i = r → k i ≤ t i) : rankBudget rank k r ≤ rankBudget rank t r :=
  Finset.sum_le_sum fun i _ => by split_ifs with h <;> first | exact hle i h | exact le_rfl

private theorem rankBudget_update_sub_one {Node : Type} [DecidableEq Node] [Fintype Node]
    (rank k : Node → ℕ) {i : Node} {r : ℕ} (hri : rank i = r) (hpos : 1 ≤ k i) :
    rankBudget rank (Function.update k i (k i - 1)) r + 1 = rankBudget rank k r := by
  unfold rankBudget
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => if rank j = r then k j else 0) (Finset.mem_univ i),
    Finset.sum_congr (g := fun x => if rank x = r then k x else 0) rfl fun x hx => by
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
  simp only [hri, ↓reduceIte, Function.update_self]
  omega

private theorem rankBudget_pos_of_mem {Node : Type} [Fintype Node] (rank k : Node → ℕ)
    {i : Node} {r : ℕ} (hri : rank i = r) (hpos : 1 ≤ k i) : 1 ≤ rankBudget rank k r := by
  have hle := Finset.single_le_sum (f := fun j : Node => if rank j = r then k j else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [hri, ↓reduceIte] at hle
  exact Nat.le_trans hpos hle

section SubBurstProof

variable {Sub : Type} [DecidableEq Sub] {extSig : PortSig} {subSig : Sub → PortSig}
  {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
  {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}

private structure SubCascadeWitness (sub : (i : Sub) → PushComponent (subSig i))
    (Wsub : SubWiring extSig subSig) (specs : (i : Sub) → CascadeSpec (subSig i))
    (rank t : Sub → ℕ) : Type where
  Inv : (i : Sub) → ℕ → (sub i).State → Prop
  step : ∀ i, CascadeStep (sub i) (specs i) (t i) (Inv i)
  wiring : SubReactiveWiring Wsub specs rank

private def SubRankInv (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (cs : SubCompState sub) : Prop :=
  ∀ j, rank j ≤ r → ∃ kj ≤ t j, cw.Inv j kj (cs.node j)

private abbrev SubStageExits (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (pAbove : SubCompState sub → Prop) (m : ℕ) (tok : SubToken subSig)
    (cs : SubCompState sub) : Prop :=
  SubExitsUntil sub Wsub (fun j => decide (r < rank j))
    (fun cs' => pAbove cs' ∧ SubRankInv cw r cs')
    (fun tok' cs' => pAbove cs' ∧ SubRankInv cw r cs' ∧
      r < rank tok'.node ∧ (specs tok'.node).isReplyIn tok'.input.1 = true)
    m tok cs

/-- Unified monotonicity, rank-stage composition, and conversion to `SubExitsWithin` for
`SubExitsUntil`. -/
private theorem subExitsUntil_compose {stop₁ stop₂ : Sub → Bool}
    {Post₁ Post₂ : SubCompState sub → Prop}
    {Cont₁ Cont₂ : SubToken subSig → SubCompState sub → Prop}
    {k₁ k₂ k : ℕ} {tok : SubToken subSig} {cs : SubCompState sub}
    (hstop : ∀ j, stop₂ j = true → stop₁ j = true) (hk : k₁ + k₂ ≤ k)
    (h₁ : SubExitsUntil sub Wsub stop₁ Post₁ Cont₁ k₁ tok cs)
    (hPost : ∀ cs', Post₁ cs' → Post₂ cs')
    (hCont₂ : ∀ tok' cs', Cont₁ tok' cs' → stop₂ tok'.node = true → Cont₂ tok' cs')
    (hCont₁ : ∀ tok' cs', Cont₁ tok' cs' → stop₁ tok'.node = true → stop₂ tok'.node = false →
      SubExitsUntil sub Wsub stop₂ Post₂ Cont₂ k₂ tok' cs') :
    SubExitsUntil sub Wsub stop₂ Post₂ Cont₂ k tok cs := by
  cases k₁ with
  | zero => exact h₁.elim
  | succ k₁ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hh : tok.node ∈ cs.halted <;> simp only [SubExitsUntil, hh, ↓reduceIte] at h₁ ⊢
    · exact hPost _ h₁
    · intro out s' hmem
      have hst := h₁ out s' hmem
      cases out with
      | yield | halt => exact hPost _ hst
      | emit p msg =>
        cases hw : Wsub.fromSub tok.node p with
        | toEnv q heq =>
          simp only [hw] at hst ⊢
          exact hPost _ hst
        | toNode dst q heq =>
          simp only [hw] at hst ⊢
          cases hs₁ : stop₁ dst <;> cases hs₂ : stop₂ dst <;>
            simp only [hs₁, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          · exact subExitsUntil_compose hstop (by omega) hst hPost hCont₂ hCont₁
          · exact absurd (hstop dst hs₂) (by simp [hs₁])
          · exact subExitsUntil_compose (k₁ := k₂) (k₂ := 0) (fun _ h => h) (by omega)
              (hCont₁ _ _ hst hs₁ hs₂) (fun _ h => h) (fun _ _ h _ => h)
              (fun _ _ _ h₁' h₂' => absurd h₁' (by simp [h₂']))
          · exact hCont₂ _ _ hst hs₂
termination_by k

private theorem subExitsUntil_mono {stop : Sub → Bool} {Post : SubCompState sub → Prop}
    {Cont : SubToken subSig → SubCompState sub → Prop} {k₁ k₂ : ℕ}
    {tok : SubToken subSig} {cs : SubCompState sub}
    (hle : k₁ ≤ k₂) (h : SubExitsUntil sub Wsub stop Post Cont k₁ tok cs) :
    SubExitsUntil sub Wsub stop Post Cont k₂ tok cs :=
  subExitsUntil_compose (k₂ := 0) (fun _ h => h) (by omega) h (fun _ h => h) (fun _ _ h _ => h)
    (fun _ _ _ h₁ h₂ => absurd h₁ (by simp [h₂]))

private theorem sub_update_rankInv (cw : SubCascadeWitness sub Wsub specs rank t) {r : ℕ}
    {cs : SubCompState sub} {i : Sub} {inp : PortInput (subSig i)}
    {out : PushOutcome (subSig i)} {s' : (sub i).State} (hi : rank i ≤ r)
    (hInv : SubRankInv cw r cs)
    (hmem : (out, s') ∈ ((sub i).handle inp (cs.node i)).eval.support) :
    SubRankInv cw r { cs with node := Function.update cs.node i s' } := by
  intro j hj
  by_cases hij : j = i
  · subst hij
    obtain ⟨kj, hkj, hIj⟩ := hInv j hj
    have hstep := cw.step j hIj hmem
    simp only [Function.update_self]
    split_ifs at hstep
    · cases out with
      | yield | halt => exact ⟨t j, le_rfl, hstep⟩
      | emit q _ =>
        dsimp only at hstep
        split_ifs at hstep
        · exact ⟨kj - 1, Nat.le_trans (Nat.sub_le _ _) hkj, hstep.2⟩
        · exact ⟨t j, le_rfl, hstep⟩
    · exact ⟨t j, le_rfl, hstep⟩
  · simpa only [Function.update_of_ne hij] using hInv j hj

omit [DecidableEq Sub] in
private theorem sub_rankInv_split {cw : SubCascadeWitness sub Wsub specs rank t} {r : ℕ}
    {k : Sub → ℕ} {cs : SubCompState sub}
    (hK : ∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j))
    (hLow : SubRankInv cw r cs) : SubRankInv cw (r + 1) cs := fun j hj => by
  by_cases hje : rank j = r + 1
  · exact ⟨k j, (hK j hje).1, (hK j hje).2⟩
  · exact hLow j (by omega)

private theorem sub_update_rankK {cw : SubCascadeWitness sub Wsub specs rank t} {r : ℕ}
    {k : Sub → ℕ} {cs : SubCompState sub} {i : Sub} {ki' : ℕ} {s' : (sub i).State}
    (hK : ∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j))
    (hki' : ki' ≤ t i) (hInv' : cw.Inv i ki' s') :
    ∀ j, rank j = r + 1 →
      Function.update k i ki' j ≤ t j ∧
        cw.Inv j (Function.update k i ki' j)
          (({ cs with node := Function.update cs.node i s' }).node j) := fun j hj => by
  by_cases hij : j = i
  · subst hij
    simpa only [Function.update_self] using ⟨hki', hInv'⟩
  · simpa only [Function.update_of_ne hij] using hK j hj

/-- Shared single-step dispatch for `SubStageExits`: handles halted nodes, `.yield`, `.halt`,
`.emit/.toEnv`, and return edges (`isCallOut = false`), leaving only `.emit/.toNode` sub-call
edges (`isCallOut = true`, `rank dst < rank tok.node`) to the caller. -/
private theorem sub_exit_one_step (cw : SubCascadeWitness sub Wsub specs rank t) {r m : ℕ}
    {pAbove : SubCompState sub → Prop} {tok : SubToken subSig} {cs : SubCompState sub}
    (hPUpd : ∀ cs j s', rank j ≤ r → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (hri : rank tok.node = r) (hPA : pAbove cs) (hInv : SubRankInv cw r cs)
    (hCall : ∀ q msg s' dst dstPort hEq,
      (.emit q msg, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
      Wsub.fromSub tok.node q = .toNode dst dstPort hEq →
      (specs tok.node).isCallOut q = true → rank dst < r →
      SubStageExits cw r pAbove m ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩
        { cs with node := Function.update cs.node tok.node s' }) :
    SubStageExits cw r pAbove (m + 1) tok cs := by
  by_cases hh : tok.node ∈ cs.halted <;> simp only [SubStageExits, SubExitsUntil, hh, ↓reduceIte]
  · exact ⟨hPA, hInv⟩
  · intro out s' hmem
    have hInv' := sub_update_rankInv cw (le_of_eq hri) hInv hmem
    have hPA' := hPUpd cs tok.node s' (le_of_eq hri) hPA
    cases out with
    | yield => exact ⟨hPA', hInv'⟩
    | halt => exact ⟨hPHalt _ tok.node hPA', hInv'⟩
    | emit q msg =>
      cases hd : Wsub.fromSub tok.node q with
      | toEnv _ _ =>
        simp only [hd]
        exact ⟨hPA', hInv'⟩
      | toNode dst dstPort hEq =>
        simp only [hd]
        have hw := cw.wiring tok.node q
        rw [hd] at hw
        cases hco : (specs tok.node).isCallOut q with
        | false =>
          simp only [hco, Bool.false_eq_true, ↓reduceIte] at hw
          have hgt : r < rank dst := by omega
          simp only [decide_eq_true hgt, ↓reduceIte]
          exact ⟨hPA', hInv', hgt, hw.2⟩
        | true =>
          simp only [hco, ↓reduceIte] at hw
          have hlt : rank dst < r := by omega
          simp only [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hlt)), Bool.false_eq_true,
            ↓reduceIte]
          exact hCall q msg s' dst dstPort hEq hmem hd hco hlt

variable [Fintype Sub]

private def SubLowerIH (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ) : Prop :=
  ∀ (pAbove : SubCompState sub → Prop),
    (∀ cs j s', rank j ≤ r → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' }) →
    (∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted }) →
    ∀ (tok : SubToken subSig) (cs : SubCompState sub),
      rank tok.node ≤ r → pAbove cs → SubRankInv cw r cs →
      SubStageExits cw r pAbove (reactiveBurstFuel rank t r) tok cs

private theorem sub_exit_call_compose (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r) {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (k' : Sub → ℕ) (tok' : SubToken subSig) (cs' : SubCompState sub)
    {m : ℕ} (hrk : rank tok'.node ≤ r) (hPA' : pAbove cs')
    (hK' : ∀ u, rank u = r + 1 → k' u ≤ t u ∧ cw.Inv u (k' u) (cs'.node u))
    (hLow' : SubRankInv cw r cs')
    (hReply : ∀ tok'' cs'', pAbove cs'' →
      (∀ u, rank u = r + 1 → k' u ≤ t u ∧ cw.Inv u (k' u) (cs''.node u)) →
      SubRankInv cw r cs'' → rank tok''.node = r + 1 →
      (specs tok''.node).isReplyIn tok''.input.1 = true →
      SubStageExits cw (r + 1) pAbove m tok'' cs'') :
    SubStageExits cw (r + 1) pAbove (reactiveBurstFuel rank t r + m) tok' cs' := by
  let pSub : SubCompState sub → Prop := fun cs₁ =>
    pAbove cs₁ ∧ ∀ u, rank u = r + 1 → k' u ≤ t u ∧ cw.Inv u (k' u) (cs₁.node u)
  exact subExitsUntil_compose (fun _ h => decide_eq_true (Nat.lt_of_succ_lt (of_decide_eq_true h)))
    le_rfl
    (ihLower pSub
      (fun cs j s' hj h => ⟨hPUpd cs j s' (by omega) h.1, fun u hu => by
        simpa only [Function.update_of_ne (show u ≠ j from fun heq => by
          rw [heq] at hu
          omega)] using h.2 u hu⟩)
      (fun _ j h => ⟨hPHalt _ j h.1, h.2⟩) tok' cs' hrk ⟨hPA', hK'⟩ hLow')
    (fun _ ⟨⟨hPA₁, hK₁⟩, hLow₁⟩ => ⟨hPA₁, sub_rankInv_split hK₁ hLow₁⟩)
    (fun _ _ ⟨⟨hPA₁, hK₁⟩, hLow₁, _, hrep₁⟩ hrgt =>
      ⟨hPA₁, sub_rankInv_split hK₁ hLow₁, of_decide_eq_true hrgt, hrep₁⟩)
    (fun tok'' cs'' ⟨⟨hPA₁, hK₁⟩, hLow₁, hgt, hrep₁⟩ _ hnot =>
      hReply tok'' cs'' hPA₁ hK₁ hLow₁
        (Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false hnot)) hgt) hrep₁)

private theorem sub_exit_reply_step (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r) (pAbove : SubCompState sub → Prop)
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (Ssum : ℕ) :
    ∀ k tok cs, rankBudget rank k (r + 1) = Ssum → rank tok.node = r + 1 →
      (specs tok.node).isReplyIn tok.input.1 = true → pAbove cs →
      (∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j)) →
      SubRankInv cw r cs →
      SubStageExits cw (r + 1) pAbove ((1 + reactiveBurstFuel rank t r) * Ssum + 1) tok cs := by
  induction Ssum with
  | zero =>
    intro k tok cs hSsum hri hrp hPA hK hLow
    rw [Nat.mul_zero, Nat.zero_add]
    refine sub_exit_one_step cw hPUpd hPHalt hri hPA (sub_rankInv_split hK hLow)
      fun q _ _ _ _ _ hmem _ hco _ => ?_
    have hst := cw.step tok.node (hK tok.node hri).2 hmem
    simp only [hrp, hco, ↓reduceIte] at hst
    have hpos := rankBudget_pos_of_mem rank k hri hst.1
    omega
  | succ S' ihS =>
    intro k tok cs hSsum hri hrp hPA hK hLow
    have hAll := sub_rankInv_split hK hLow
    rw [show (1 + reactiveBurstFuel rank t r) * (S' + 1) + 1 =
        (reactiveBurstFuel rank t r + ((1 + reactiveBurstFuel rank t r) * S' + 1)) + 1 from by
      rw [Nat.mul_succ]
      omega]
    refine sub_exit_one_step cw hPUpd hPHalt hri hPA hAll
      fun q msg s' dst dstPort hEq hmem _ hco hlt => ?_
    have hst := cw.step tok.node (hK tok.node hri).2 hmem
    simp only [hrp, hco, ↓reduceIte] at hst
    have hu := rankBudget_update_sub_one rank k hri hst.1
    have hAll' := sub_update_rankInv cw (le_of_eq hri) hAll hmem
    exact sub_exit_call_compose cw r ihLower hPUpd hPHalt
      (Function.update k tok.node (k tok.node - 1)) ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩
      { cs with node := Function.update cs.node tok.node s' } (Nat.le_of_lt_succ hlt)
      (hPUpd cs tok.node s' (le_of_eq hri) hPA)
      (sub_update_rankK hK (Nat.le_trans (Nat.sub_le _ _) (hK tok.node hri).1) hst.2)
      (fun j hj => hAll' j (by omega))
      fun tok'' cs'' hPA₁ hK₁ hLow₁ hr'' hrep₁ =>
        ihS _ tok'' cs'' (by omega) hr'' hrep₁ hPA₁ hK₁ hLow₁

private theorem sub_exit_rank_succ (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r) : SubLowerIH cw (r + 1) := by
  intro pAbove hPUpd hPHalt tok cs hrk hPA hInv
  let extractK : Sub → ℕ := fun j =>
    if h : rank j ≤ r + 1 then Classical.choose (hInv j h) else t j
  have hK : ∀ j, rank j = r + 1 → extractK j ≤ t j ∧ cw.Inv j (extractK j) (cs.node j) := by
    intro j hj
    simpa only [extractK, show rank j ≤ r + 1 by omega, ↓reduceDIte] using
      Classical.choose_spec (hInv j (by omega))
  have hCallReply : ∀ k' tok' cs', rank tok'.node ≤ r → pAbove cs' →
      (∀ u, rank u = r + 1 → k' u ≤ t u ∧ cw.Inv u (k' u) (cs'.node u)) → SubRankInv cw r cs' →
      SubStageExits cw (r + 1) pAbove
        (reactiveBurstFuel rank t r +
          ((1 + reactiveBurstFuel rank t r) * rankBudget rank k' (r + 1) + 1)) tok' cs' :=
    fun k' tok' cs' hrk' hPA' hK' hLow' =>
      sub_exit_call_compose cw r ihLower hPUpd hPHalt k' tok' cs' hrk' hPA' hK' hLow'
        fun tok'' cs'' hPA₁ hK₁ hLow₁ hr'' hrep₁ =>
          sub_exit_reply_step cw r ihLower pAbove hPUpd hPHalt _ k' tok'' cs'' rfl hr'' hrep₁
            hPA₁ hK₁ hLow₁
  have hBound : ∀ k', (∀ u, rank u = r + 1 → k' u ≤ t u) →
      reactiveBurstFuel rank t r +
        ((1 + reactiveBurstFuel rank t r) * rankBudget rank k' (r + 1) + 1) ≤
        (1 + reactiveBurstFuel rank t r) * (rankBudget rank t (r + 1) + 1) := fun k' hle => by
    have := Nat.mul_le_mul_left (1 + reactiveBurstFuel rank t r)
      (rankBudget_le_of_le rank k' t (r + 1) hle)
    rw [Nat.mul_succ]
    omega
  by_cases hri : rank tok.node = r + 1
  · by_cases hrp : (specs tok.node).isReplyIn tok.input.1 = true
    · exact subExitsUntil_mono
        (le_trans (Nat.le_add_left _ _)
          (Nat.le_succ_of_le (hBound extractK fun j hj => (hK j hj).1)))
        (sub_exit_reply_step cw r ihLower pAbove hPUpd hPHalt _ extractK tok cs rfl hri hrp hPA
          hK (fun j hj => hInv j (by omega)))
    · simp only [reactiveBurstFuel]
      refine sub_exit_one_step cw hPUpd hPHalt hri hPA hInv
        fun q msg s' dst dstPort hEq hmem _ _ hlt => ?_
      have hst := cw.step tok.node (hK tok.node hri).2 hmem
      simp only [hrp] at hst
      let k' := Function.update extractK tok.node (t tok.node)
      have hK' := sub_update_rankK hK le_rfl hst
      have hInv' := sub_update_rankInv cw hrk hInv hmem
      exact subExitsUntil_mono (hBound k' fun j hj => (hK' j hj).1)
        (hCallReply k' ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩
          { cs with node := Function.update cs.node tok.node s' } (Nat.le_of_lt_succ hlt)
          (hPUpd cs tok.node s' hrk hPA) hK' (fun j hj => hInv' j (by omega)))
  · exact subExitsUntil_mono (Nat.le_succ_of_le (hBound extractK fun j hj => (hK j hj).1))
      (hCallReply extractK tok cs (by omega) hPA hK (fun j hj => hInv j (by omega)))

private theorem sub_exit_rank (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ) :
    SubLowerIH cw r := by
  induction r with
  | zero =>
    intro pAbove hPUpd hPHalt tok cs hrk hPA hInv
    exact sub_exit_one_step cw hPUpd hPHalt (Nat.eq_zero_of_le_zero hrk) hPA hInv
      fun _ _ _ _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)
  | succ r ih => exact sub_exit_rank_succ cw r ih

end SubBurstProof

/-- **Automatic subsystem exit bound**: any finite subsystem `(sub, Wsub)` whose components satisfy
`CascadeBounded` and whose internal `.toNode` edges satisfy `SubReactiveWiring` exits every internal
burst within `reactiveBurstFuel rank t R` steps (`SubExitsWithin`), preserving the componentwise
invariant. -/
theorem subExitsWithin_of_subReactiveWiring {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (specs : (i : Sub) → CascadeSpec (subSig i)) (rank t : Sub → ℕ) (R : ℕ)
    (hRank : ∀ i, rank i ≤ R)
    (hComp : ∀ i, (sub i).CascadeBounded (specs i) (t i))
    (hW : SubReactiveWiring Wsub specs rank) :
    ∃ Inv : SubCompState sub → Prop,
      (∀ nSub, (∀ i, nSub i ∈ (sub i).init.eval.support) → Inv ⟨nSub, ∅⟩) ∧
      (∀ tok cs, Inv cs → SubExitsWithin sub Wsub Inv (reactiveBurstFuel rank t R) tok cs) := by
  choose Inv h0 hStep using hComp
  let cw : SubCascadeWitness sub Wsub specs rank t := ⟨Inv, fun i => hStep i, hW⟩
  refine ⟨SubRankInv cw R,
    fun nSub hn i _ => ⟨t i, le_rfl, h0 i _ (hn i)⟩,
    fun tok cs hcs => ?_⟩
  have hRes := sub_exit_rank cw R (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) tok cs (hRank tok.node) trivial hcs
  exact subExitsUntil_compose (k₂ := 0) (fun _ h => by cases h) (by omega) hRes (fun _ h => h.2)
    (fun _ _ _ h => by cases h)
    (fun tok' _ _ h₁ _ => absurd (of_decide_eq_true h₁) (Nat.not_lt.mpr (hRank tok'.node)))

end ReactiveCascade

end Cslib.Crypto.Protocols.UC.TypedPush
