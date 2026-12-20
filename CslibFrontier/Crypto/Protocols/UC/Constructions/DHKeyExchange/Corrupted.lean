/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Defs
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Handler reductions and exact simulation under corruption for UC Diffie–Hellman

This module provides two things for the sampled-setup Diffie–Hellman key exchange of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Defs.lean`:

1. Shared one-step handler equations and helper lemmas for the dummy-adversary real execution
   machine `dhRealMachine` and ideal execution machine `dhIdealMachine`, reused in
   `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Reduction.lean`.
2. Exact simulation whenever at least one party is corrupted (`eval_exec_dh_eq_of_nonempty`): for
   every nonempty `C : Finset (Fin 2)` (`{0}`, `{1}`, or `{0, 1}`), every adversary `A`, every
   environment `Z`, and every `(κ, aux)`, the output distributions of `dhReal F gen` with `A` and
   `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A` coincide identically.

The proof uses `Machine.eval_run_eq_of_kernel` (`KernelIntertwine.lean`) with a state kernel from
the ideal machine to the real machine that resolves the simulator's lazy exponent draw via
`dhResolveExps` when `sim.exps = none` and becomes a Dirac distribution once sampled.

This is an original lemma of this library for its own static-corruption pull-based execution model
and supports the DDH reduction (`Reduction.lean`) and computational emulation theorem
(`Realize.lean`, tracked under #8377 and #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhRealMachine`, `Cslib.Crypto.Protocols.UC.dhIdealMachine`: the
  closed real and ideal execution machines for the dummy adversary.
* `Cslib.Crypto.Protocols.UC.dhRealKeyStep`, `Cslib.Crypto.Protocols.UC.dhIdealDuplexStep`:
  deterministic one-step transitions for honest-party key polling and simulator duplex queries.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_dh_eq_of_nonempty`: exact `PMF` equality of real and ideal
  executions whenever `C.Nonempty`.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Shared execution machines and one-step handlers -/

/-- Closed real execution machine seen by the environment with the dummy adversary. -/
noncomputable abbrev dhRealMachine (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) :=
  corruptRouter C (dhReal F gen κ C)

/-- Closed ideal execution machine seen by the environment with `dhSim F`. -/
noncomputable abbrev dhIdealMachine (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) :=
  execMachine (fkeGroup F gen).toProtocol (dhSim F) κ C

/-- Deterministic transition of `dhRealMachine` when honest party `i` receives
`KeGroupInput.key`. -/
@[expose] def dhRealKeyStep (F : DecodablePrimeOrderGroupFamily) (i : Fin 2) (p : DhState F)
    (d : DuplexState) : Option (F.Desc ⊕ List Bool) × (DhState F × DuplexState) :=
  let e := p.exps.get i
  let d₁ :=
    if !p.started i then d.set i ((d.get i).submit (fun _ => true) (shareWord F p.desc e)) else d
  let p₁ := if !p.started i then p.setStarted i else p
  (Sum.inr <$> (d₁.get (1 - i)).read.bind (deriveKey F p.desc e), (p₁, d₁))

/-- Deterministic transition of `dhIdealMachine` on a duplex-channel query `a` once the simulator's
reduced exponents `e` have been fixed. -/
@[expose] def dhIdealDuplexStep (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (e : DhExps) (sim : DhSimState)
    (ke : KeGroupState F) :
    RoutedNetR (List Bool) (Option (List Bool)) × (DhSimState × KeGroupState F) :=
  let auth₁ := dhSyncAuth F C ke.toStatus e { sim.auth with secParam := κ }
  let step := DuplexState.routed (fun _ _ => true) C a auth₁
  let qs := dhFlushBackdoor F C ke.desc e step.2
  let ke' := qs.foldl (fun st b => (KeGroupState.backdoor F b st).2) ke
  (step.1, ({ exps := some e, auth := step.2 }, ke'))

private theorem duplexRouter_handle_inl {dom : ℕ → List Bool → Bool} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : AuthInput) (d : DuplexState) :
    ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).handle (.inl (i, x))).run d =
      pure (DuplexState.input dom i x d) := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

private theorem duplexRouter_handle_inr (dom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (d : DuplexState) :
    ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).handle (.inr a)).run d =
      pure (DuplexState.routed dom C a d) :=
  (fauthDuplex dom).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl) a d

private theorem fkeRouter_handle_backdoor (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (b : KeBackdoor)
    (ke : KeGroupState F) :
    ((corruptRouter C ((fkeGroup F gen).toProtocol κ C)).handle (.inr (.inr b))).run ke =
      let step := KeGroupState.backdoor F b ke
      pure (.inr step.1, step.2) := by
  rw [corruptRouter_handle_inr_inr]
  rfl

private theorem runFrom_dhCallBackdoors (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (qs : List KeBackdoor)
    (ke : KeGroupState F) :
    (corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 KeGroupInput (F.Desc ⊕ List Bool))
          (dhCallBackdoors F qs)) ke =
      pure ((), qs.foldl (fun st b => (KeGroupState.backdoor F b st).2) ke) := by
  refine (runFrom_liftNet_queryNetAll (corruptRouter C ((fkeGroup F gen).toProtocol κ C))
    (routedPure C (KeGroupState.input (F := F)) (KeGroupState.backdoor F))
    ((fkeGroup F gen).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl))
    (qs.map Sum.inr) ke).trans ?_
  exact congrArg (fun x => pure ((), x))
    (List.foldl_map (f := Sum.inr) (g := fun (s : KeGroupState F) (q : KeGroupNetQ) =>
      (routedPure C (KeGroupState.input (F := F)) (KeGroupState.backdoor F) q s).2)
      (init := ke) (l := qs))

attribute [local uc_norm] execMachine_handle_inr fkeRouter_handle_backdoor runFrom_dhCallBackdoors
  duplexRouter_handle_inr

/-- One activation of `dhRealMachine` on an honest party's `params` query returns `some (.inl d)`
without changing state. -/
theorem dhRealMachine_handle_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C)
    (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inl (i, .params))).run (p, d) =
      pure (some (Sum.inl p.desc), (p, d)) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ hi, dhReal, compose, Machine.comp, hybridWrap,
    dhProtocol, StateT.run, hi, ↓reduceIte]

/-- One activation of `dhRealMachine` on an honest party's `key` query computes `dhRealKeyStep`. -/
theorem dhRealMachine_handle_key (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inl (i, .key))).run (p, d) =
      pure (dhRealKeyStep F i p d) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ hi, dhReal, compose, Machine.comp, hybridWrap,
    dhProtocol, dhRealKeyStep, StateT.run, hi, ↓reduceIte]
  split_ifs <;> uc_norm [duplexRouter_handle_inl hi]

/-- An adversary-routed party input to `dhRealMachine` always returns `.inl none` without changing
state. -/
@[local uc_norm]
theorem dhRealMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : KeGroupInput)
    (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inr (.inl (i, x)))).run (p, d) =
      pure (.inl none, (p, d)) := by
  by_cases hi : i ∈ C
  · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi]
    uc_norm [dhReal, compose, Machine.comp, hybridWrap, dhProtocol, StateT.run, hi, ↓reduceIte]
  · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi]

/-- Querying the parameter network port of `dhRealMachine` returns `some p.desc` without changing
state. -/
@[local uc_norm]
theorem dhRealMachine_handle_net_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inr (.inr (.inl ())))).run (p, d) =
      pure (.inr (.inl (some p.desc)), (p, d)) := by
  rw [corruptRouter_handle_inr_inr]
  rfl

/-- Querying the duplex-channel network port of `dhRealMachine` executes `DuplexState.routed`. -/
@[local uc_norm]
theorem dhRealMachine_handle_net_duplex (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inr (.inr (.inr a)))).run (p, d) =
      let step := DuplexState.routed (fun _ _ => true) C a d
      pure (.inr (.inr step.1), (p, step.2)) := by
  rw [corruptRouter_handle_inr_inr]
  uc_norm [dhReal, compose, Machine.comp, hybridWrap, queryAdv]

/-- One activation of `dhIdealMachine` on an honest party's query computes `KeGroupState.input`. -/
theorem dhIdealMachine_handle_inl_of_notMem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C)
    (x : KeGroupInput) (sim : DhSimState) (ke : KeGroupState F) :
    ((dhIdealMachine F gen κ C).handle (.inl (i, x))).run (sim, ke) =
      let step := KeGroupState.input i x ke
      pure (step.1, (sim, step.2)) :=
  (execMachine_handle_inl_of_notMem (fkeGroup F gen).toProtocol (dhSim F) κ C hi x (sim, ke)).trans
    rfl

/-- Querying the parameter network port of `dhIdealMachine` returns `some ke.desc` without changing
state. -/
theorem dhIdealMachine_handle_net_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sim : DhSimState)
    (ke : KeGroupState F) :
    ((dhIdealMachine F gen κ C).handle (.inr (.inr (.inl ())))).run (sim, ke) =
      pure (.inr (.inl (some ke.desc)), (sim, ke)) := by
  uc_norm [execMachine_handle_inr, dhSim, StateT.run, liftNet, queryNet,
    fkeRouter_handle_backdoor]

/-- Querying the duplex-channel network port of `dhIdealMachine` resolves the simulator's exponents
via `dhResolveExps` and then executes `dhIdealDuplexStep`. -/
theorem dhIdealMachine_handle_net_duplex (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (sim : DhSimState) (ke : KeGroupState F) :
    Machine.closeEval
        (((dhIdealMachine F gen κ C).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
      (dhResolveExps F κ ke.desc sim.exps).eval.map fun e =>
        let step := dhIdealDuplexStep F κ C a e sim ke
        (.inr (.inr step.1), step.2) := by
  uc_norm
  uc_norm [dhSim, StateT.run, queryNet, KeGroupState.backdoor, KeState.backdoor,
    dhIdealDuplexStep, KeGroupState.toStatus]

private theorem dhIdealMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : KeGroupInput)
    (sim : DhSimState) (ke : KeGroupState F) :
    ((dhIdealMachine F gen κ C).handle (.inr (.inl (i, x)))).run (sim, ke) =
      pure (.inl none, (sim, ke)) := by
  uc_norm [dhSim, liftNet]

/-! ### Shared support and monotonicity helpers -/

/-- Every exponent pair in the support of `dhResolveExps` is reduced below `F.order d`. -/
theorem mem_support_dhResolveExps {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {ox : Option DhExps} {e : DhExps} (he : e ∈ (dhResolveExps F κ d ox).eval.support) :
    e.exp0 < F.order d ∧ e.exp1 < F.order d := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  cases ox <;>
    · supp_cases he [dhResolveExps]
      exact ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩

/-- On already-reduced exponents, `dhResolveExps` returns them unchanged without sampling. -/
theorem dhResolveExps_some_eq {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {e : DhExps} (h0 : e.exp0 < F.order d) (h1 : e.exp1 < F.order d) :
    dhResolveExps F κ d (some e) = pure e := by
  simp only [dhResolveExps, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]

/-- Once a reduced exponent pair `prev` is stored, every element in the support of
`dhResolveExps F κ d (some prev)` equals `prev`. -/
private theorem eq_of_mem_support_dhResolveExps_some {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {d : F.Desc} {prev e : DhExps} (hlt : prev.exp0 < F.order d ∧ prev.exp1 < F.order d)
    (he : e ∈ (dhResolveExps F κ d (some prev)).eval.support) : e = prev := by
  simpa only [dhResolveExps_some_eq hlt.1 hlt.2, supp_norm] using he

open scoped DuplexState
attribute [local grind =] AuthSlot.release_msg

/-- Monotonicity and write-once invariants of `DuplexState.routed` under the universal domain:
`released → msg.isSome` is preserved, honest-slot messages never change, recorded messages persist,
released flags persist, and `secParam` is unchanged. -/
theorem duplexRouted_props (C : Finset (Fin 2)) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    (d : DuplexState)
    (hrel : ∀ i : Fin 2, (d.get i).released = true → (d.get i).msg.isSome = true) :
    let d' := (DuplexState.routed (fun _ _ => true) C a d).2
    (∀ i : Fin 2, (d'.get i).released = true → (d'.get i).msg.isSome = true) ∧
      (∀ i : Fin 2, i ∉ C → (d'.get i).msg = (d.get i).msg) ∧
      (∀ i : Fin 2, ∀ w, (d.get i).msg = some w → (d'.get i).msg = some w) ∧
      (∀ i : Fin 2, (d.get i).released = true → (d'.get i).released = true) ∧
      d'.secParam = d.secParam := by
  dsimp only
  rcases a with ⟨k, w | ⟨⟩⟩ | ⟨k | k⟩
  case inl.send =>
    by_cases hk : k ∈ C
    · rw [show (DuplexState.routed (fun _ _ => true) C (.inl (k, .send w)) d).2 =
          d.set k ((d.get k).submit (fun _ => true) w) by
        simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
        rfl]
      have hsr : ((d.get k).submit (fun _ => true) w).released = (d.get k).released := by
        cases hm : (d.get k).msg <;> simp [AuthSlot.submit, hm]
      have hsm : ((d.get k).submit (fun _ => true) w).msg =
          if (d.get k).msg.isSome then (d.get k).msg else some w := by
        cases hm : (d.get k).msg <;> simp [AuthSlot.submit, hm]
      grind
    · simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
      exact ⟨hrel, fun _ _ => rfl, fun _ _ h => h, fun _ h => h, rfl⟩
  case inr.release =>
    have hrr : (d.get k).release.released = ((d.get k).released || (d.get k).msg.isSome) := by
      cases hm : (d.get k).msg <;> cases hr : (d.get k).released <;> simp [AuthSlot.release, hm, hr]
    change
      (∀ i : Fin 2, ((d.set k (d.get k).release).get i).released = true →
          ((d.set k (d.get k).release).get i).msg.isSome = true) ∧
        (∀ i : Fin 2, i ∉ C → ((d.set k (d.get k).release).get i).msg = (d.get i).msg) ∧
        (∀ i : Fin 2, ∀ w, (d.get i).msg = some w →
          ((d.set k (d.get k).release).get i).msg = some w) ∧
        (∀ i : Fin 2, (d.get i).released = true →
          ((d.set k (d.get k).release).get i).released = true) ∧
        (d.set k (d.get k).release).secParam = d.secParam
    grind
  all_goals
    simp only [DuplexState.routed, routedPure, routeNet]
    try split_ifs
    all_goals exact ⟨hrel, fun _ _ => rfl, fun _ _ h => h, fun _ h => h, rfl⟩

/-- Synchronizing slot `i` via `dhSyncAuth` leaves corrupted slots unchanged and matches
`if ke.req i then some (shareWord F ke.desc (e.get i)) else none` on honest slots, preserving
`released`. Shared by `syncAuth_eq_realAuth` and `Reduction.lean`. -/
theorem dhSyncAuth_get_eq {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {C : Finset (Fin 2)}
    {sim : DhSimState} {ke : KeGroupState F} {e : DhExps}
    (hempty : sim.exps = none → sim.auth.slot0 = {} ∧ sim.auth.slot1 = {})
    (hlt : ∀ prev, sim.exps = some prev →
      prev.exp0 < F.order ke.desc ∧ prev.exp1 < F.order ke.desc)
    (hhon : ∀ i : Fin 2, i ∉ C → (sim.auth.get i).msg.isSome = true →
      ke.req i = true ∧ ∀ prev, sim.exps = some prev →
        (sim.auth.get i).msg = some (shareWord F ke.desc (prev.get i)))
    (he : e ∈ (dhResolveExps F κ ke.desc sim.exps).eval.support) (i : Fin 2) :
    (dhSyncAuth F C ke.toStatus e { sim.auth with secParam := κ }).get i =
      if i ∈ C then sim.auth.get i
      else { msg := if ke.req i then some (shareWord F ke.desc (e.get i)) else none
             released := (sim.auth.get i).released } := by
  have hget : ({ sim.auth with secParam := κ } : DuplexState).get i = sim.auth.get i := by
    fin_cases i <;> rfl
  rw [dhSyncAuth_get]
  simp only [hget, dhke_simps]
  by_cases hi : i ∈ C
  · simp [hi]
  · simp only [hi, not_false_eq_true, true_and, ↓reduceIte]
    rcases hsi : sim.auth.get i with ⟨m, r⟩
    cases m with
    | none => cases ke.req i <;> rfl
    | some w =>
      obtain ⟨hreq, hval⟩ := hhon i hi (by simp [hsi])
      have hw : w = shareWord F ke.desc (e.get i) := by
        cases hox : sim.exps with
        | none =>
          obtain ⟨hs0, hs1⟩ := hempty hox
          fin_cases i <;> simp [DuplexState.get, hs0, hs1] at hsi
        | some prev =>
          obtain rfl := eq_of_mem_support_dhResolveExps_some (hlt prev hox) (hox ▸ he)
          exact Option.some.inj ((congrArg AuthSlot.msg hsi).symm.trans (hval e hox))
      simp [hreq, AuthSlot.submit, hw]

/-- Invariant-preservation eliminator for one step of `dhIdealMachine`: discharges corrupted party
queries, `.params`, adversary-routed party queries, and parameter-read network queries
automatically, leaving only honest `.key` inputs and duplex-channel queries. Shared by
`dhCorrupted_keep` and `Reduction.lean`. -/
theorem dhIdealMachine_keep_of_cases {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {κ : ℕ} {C : Finset (Fin 2)}
    {P : DhSimState → KeGroupState F → Prop}
    {q : (Fin 2 × KeGroupInput) ⊕ DhRealQ} {sim : DhSimState} {ke : KeGroupState F}
    (hinv : P sim ke)
    (hkey : ∀ i : Fin 2, i ∉ C → P sim (KeGroupState.input i .key ke).2)
    (hdup : ∀ (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (e : DhExps),
      e ∈ (dhResolveExps F κ ke.desc sim.exps).eval.support →
      let (_, sim', ke') := dhIdealDuplexStep F κ C a e sim ke
      P sim' ke')
    {out : execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) q}
    {sim' : DhSimState} {ke' : KeGroupState F}
    (hy : (out, sim', ke') ∈
      (Machine.closeEval (((dhIdealMachine F gen κ C).handle q).run (sim, ke))).support) :
    P sim' ke' := by
  have hpure : ∀ {α : Type} {a : α} {t : DhSimState × KeGroupState F}
      {z : α × (DhSimState × KeGroupState F)},
      z ∈ (Machine.closeEval (pure (a, t) : ProbOracleComp OracleSpec.empty _)).support →
      P t.1 t.2 → P z.2.1 z.2.2 := fun hz ht => by
    supp_cases hz [Machine.closeEval_pure]
    exact ht
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hi] at hy
      exact hpure hy hinv
    · rw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi] at hy
      cases x with
      | params => exact hpure hy hinv
      | key => exact hpure hy (hkey i hi)
  · exact hpure hy hinv
  · rw [dhIdealMachine_handle_net_params] at hy
    exact hpure hy hinv
  · rw [dhIdealMachine_handle_net_duplex] at hy
    supp_cases hy with ⟨e, he, -, rfl, rfl⟩
    exact hdup a e he

/-- Folding `KeGroupState.backdoor` over a list `bs` preserves `desc` and folds
`KeState.backdoor` over the inner `ke` state. -/
theorem foldl_keGroupState_backdoor_eq {F : DecodablePrimeOrderGroupFamily}
    (bs : List KeBackdoor) (ke : KeGroupState F) :
    let st := bs.foldl (fun st b => (KeGroupState.backdoor F b st).2) ke
    st.desc = ke.desc ∧
      st.ke = bs.foldl
        (fun kst b => (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) b kst).2) ke.ke := by
  induction bs generalizing ke with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    simpa [KeGroupState.backdoor] using ih (KeGroupState.backdoor F b ke).2

private theorem foldl_backdoor_preserves {F : DecodablePrimeOrderGroupFamily}
    (qs : List KeBackdoor) (ke : KeGroupState F) :
    let ke' := qs.foldl (fun st b => (KeGroupState.backdoor F b st).2) ke
    ke'.desc = ke.desc ∧ ke'.ke.external = ke.ke.external ∧
      ke'.ke.req0 = ke.ke.req0 ∧ ke'.ke.req1 = ke.ke.req1 := by
  induction qs generalizing ke with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    simpa only [List.foldl_cons, dhke_simps] using ih (KeGroupState.backdoor F b ke).2

/-! ### Exact simulation for nonempty corruption sets -/

/-- Peer index `1 - i` differs from `i` in `Fin 2`. -/
@[simp, dhke_simps]
theorem fin2_peer_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

/-- Complement `1 - j` belongs to any nonempty subset `C : Finset (Fin 2)` missing `j`. -/
theorem fin2_peer_mem {C : Finset (Fin 2)} (hC : C.Nonempty) {j : Fin 2} (hj : j ∉ C) :
    1 - j ∈ C := by
  rcases hC with ⟨k, hk⟩
  fin_cases k <;> fin_cases j <;> simp_all

/-- If slot messages and release flags evolve monotonically from `auth₁` to `auth₂`, then any
derived peer key present in `auth₁` remains identical in `auth₂`. -/
theorem deriveKey_read_mono {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {e : DhExps}
    {auth₁ auth₂ : DuplexState}
    (hmonoM : ∀ i w, (auth₁.get i).msg = some w → (auth₂.get i).msg = some w)
    (hmonoR : ∀ i, (auth₁.get i).released = true → (auth₂.get i).released = true)
    {j : Fin 2} {k : List Bool}
    (h : (auth₁.get (1 - j)).read.bind (deriveKey F d (e.get j)) = some k) :
    (auth₂.get (1 - j)).read.bind (deriveKey F d (e.get j)) = some k := by
  cases hr : (auth₁.get (1 - j)).released <;> cases hm : (auth₁.get (1 - j)).msg <;>
    simp [AuthSlot.read, hr, hm] at h
  simp [AuthSlot.read, hmonoR (1 - j) hr, hmonoM (1 - j) _ hm, h]

/-- Under nonempty corruption `C`, flushing `dhFlushBackdoor` against a `KeState` with
`external = true` preserves `secParam`, `external`, `req0`, and `req1`, and synchronizes `out j`
and `key` with the derived peer key for every honest party `j ∉ C`. -/
theorem foldl_keState_backdoor_dhFlush_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (hC : C.Nonempty) (d : F.Desc) (e : DhExps) {auth : DuplexState}
    {ke : KeState} (hext : ke.external = true)
    (hout : ∀ j : Fin 2, j ∉ C → ke.out j = true →
      ((auth.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome = true)
    (hkey : ∀ j : Fin 2, j ∉ C → ke.key = none ∨
      ke.key = (auth.get (1 - j)).read.bind (deriveKey F d (e.get j))) :
    let ke' := (dhFlushBackdoor F C d e auth).foldl
      (fun kst b => (KeState.backdoor (fun _ w => F.isElem (d, w)) b kst).2) ke
    ke'.secParam = ke.secParam ∧ ke'.external = true ∧
      ke'.req0 = ke.req0 ∧ ke'.req1 = ke.req1 ∧
      (∀ j : Fin 2, j ∉ C →
        ke'.out j = ((auth.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome) ∧
      (∀ j : Fin 2, j ∉ C →
        ke'.key = (auth.get (1 - j)).read.bind (deriveKey F d (e.get j))) := by
  by_cases hall : ∀ j : Fin 2, j ∈ C
  · have hfl : dhFlushBackdoor F C d e auth = [] := by
      simp [dhFlushBackdoor, hall 0, hall 1]
    simp [hfl, hext, hall]
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hpeer : 1 - j ∈ C := fin2_peer_mem hC hj
    have huniq : ∀ j' : Fin 2, j' ∉ C → j' = j := fun j' hj' => by
      fin_cases j <;> fin_cases j' <;> simp_all
    have hfl : dhFlushBackdoor F C d e auth =
        match (auth.get (1 - j)).read.bind (deriveKey F d (e.get j)) with
        | some k => [.setKey k, .deliver j]
        | none => [] := by
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue] at hj hpeer ⊢
        cases hr : auth.slot1.released <;> cases hm : auth.slot1.msg.bind (deriveKey F d e.exp0) <;>
          simp [dhFlushBackdoor, AuthSlot.read, DuplexState.get, DhExps.get, hj,
            show (1 : Fin 2) ∈ C from hpeer, hr, hm]
      · simp only [Fin.mk_one, Fin.isValue] at hj hpeer ⊢
        cases hr : auth.slot0.released <;> cases hm : auth.slot0.msg.bind (deriveKey F d e.exp1) <;>
          simp [dhFlushBackdoor, AuthSlot.read, DuplexState.get, DhExps.get, hj,
            show (0 : Fin 2) ∈ C from hpeer, hr, hm]
    dsimp only
    rw [hfl]
    cases hek : (auth.get (1 - j)).read.bind (deriveKey F d (e.get j)) with
    | none =>
      refine ⟨rfl, hext, rfl, rfl,
        fun j' hj' => by
          rw [huniq j' hj', hek]
          cases hko : ke.out j <;> [exact hko; simpa [hek] using hout j hj hko],
        fun j' hj' => by
          rw [huniq j' hj', hek]
          rcases hkey j hj with h | h <;> simp_all⟩
    | some k =>
      have hk_elem : F.isElem (d, k) = true := by
        cases hr : (auth.get (1 - j)).released <;> cases hm : (auth.get (1 - j)).msg <;>
          simp only [AuthSlot.read, hr, hm, Bool.false_eq_true, ↓reduceIte, Option.bind_none,
            Option.bind_some, reduceCtorEq] at hek
        exact isElem_of_deriveKey_eq_some F d (e.get j) hek
      obtain ⟨hsec', hext', hr0', hr1', ho', hk'⟩ :
          let ke' := ([KeBackdoor.setKey k, .deliver j]).foldl
            (fun kst b => (KeState.backdoor (fun _ w => F.isElem (d, w)) b kst).2) ke
          ke'.secParam = ke.secParam ∧ ke'.external = true ∧ ke'.req0 = ke.req0 ∧
            ke'.req1 = ke.req1 ∧ ke'.out j = true ∧ ke'.key = some k := by
        rcases (hkey j hj).imp_right (·.trans hek) with hk0 | hk0 <;> fin_cases j <;>
          simp [hk_elem, hk0, KeState.backdoor, KeState.out, KeState.setOut, hext]
      exact ⟨hsec', hext', hr0', hr1',
        fun j' hj' => by
          rw [huniq j' hj', hek]
          exact ho',
        fun j' hj' => by
          rw [huniq j' hj', hek]
          exact hk'⟩

private def expectedKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) (j : Fin 2) : Option (List Bool) :=
  (auth.get (1 - j)).read.bind (deriveKey F d (e.get j))

private def toRealSlot (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (e : DhExps)
    (sim : DhSimState) (ke : KeGroupState F) (i : Fin 2) : AuthSlot :=
  if i ∈ C then sim.auth.get i
  else {
    msg := if ke.req i then some (shareWord F ke.desc (e.get i)) else none
    released := (sim.auth.get i).released }

private def toRealState (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (e : DhExps) (sim : DhSimState) (ke : KeGroupState F) : DhState F × DuplexState :=
  ({ desc := ke.desc
     exps := e
     started0 := if (0 : Fin 2) ∈ C then false else ke.ke.req0
     started1 := if (1 : Fin 2) ∈ C then false else ke.ke.req1 },
   { secParam := κ
     slot0 := toRealSlot F C e sim ke 0
     slot1 := toRealSlot F C e sim ke 1 })

private theorem toRealState_get (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (e : DhExps) (sim : DhSimState) (ke : KeGroupState F) (i : Fin 2) :
    (toRealState F κ C e sim ke).2.get i = toRealSlot F C e sim ke i := by
  fin_cases i <;> rfl

private structure CorruptedInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (sim : DhSimState) (ke : KeGroupState F) : Prop where
  external : ke.ke.external = true
  emptyOfNone : sim.exps = none →
    sim.auth.slot0 = {} ∧ sim.auth.slot1 = {} ∧ ke.ke.key = none ∧
      ke.ke.out0 = false ∧ ke.ke.out1 = false
  expsLt : ∀ e, sim.exps = some e → e.exp0 < F.order ke.desc ∧ e.exp1 < F.order ke.desc
  relImpMsg : ∀ i : Fin 2, (sim.auth.get i).released = true → (sim.auth.get i).msg.isSome = true
  honestSlot : ∀ i : Fin 2, i ∉ C → (sim.auth.get i).msg.isSome = true →
    ke.req i = true ∧ ∀ e, sim.exps = some e →
      (sim.auth.get i).msg = some (shareWord F ke.desc (e.get i))
  keySync : ∀ e, sim.exps = some e → ∀ j : Fin 2, j ∉ C →
    ke.ke.key = expectedKey F ke.desc e sim.auth j ∧
      ke.ke.out j = (expectedKey F ke.desc e sim.auth j).isSome

private theorem syncAuth_eq_realAuth {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {C : Finset (Fin 2)} {sim : DhSimState} {ke : KeGroupState F} {e : DhExps}
    (hinv : CorruptedInv F C sim ke)
    (he : e ∈ (dhResolveExps F κ ke.desc sim.exps).eval.support) :
    dhSyncAuth F C ke.toStatus e { sim.auth with secParam := κ } =
      (toRealState F κ C e sim ke).2 := by
  have hslot := dhSyncAuth_get_eq
    (fun h => ⟨(hinv.emptyOfNone h).1, (hinv.emptyOfNone h).2.1⟩)
    hinv.expsLt hinv.honestSlot he
  exact DuplexState.ext (dhSyncAuth_secParam ..) (hslot 0) (hslot 1)

private noncomputable def dhCorruptedKernel (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (s : DhSimState × KeGroupState F) : PMF (DhState F × DuplexState) :=
  (dhResolveExps F κ s.2.desc s.1.exps).eval.map fun e => toRealState F κ C e s.1 s.2

private theorem real_relImp {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {C : Finset (Fin 2)}
    {sim : DhSimState} {ke : KeGroupState F} (hinv : CorruptedInv F C sim ke) (e : DhExps)
    (i : Fin 2) (hr : ((toRealState F κ C e sim ke).2.get i).released = true) :
    ((toRealState F κ C e sim ke).2.get i).msg.isSome = true := by
  rw [toRealState_get] at hr ⊢
  by_cases hi : i ∈ C <;> simp only [toRealSlot, hi, ↓reduceIte] at hr ⊢
  · exact hinv.relImpMsg i hr
  · simp [(hinv.honestSlot i hi (hinv.relImpMsg i hr)).1]

private theorem CorruptedInv.keySync_resolve {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {C : Finset (Fin 2)} {sim : DhSimState} {ke : KeGroupState F} {e : DhExps}
    (hinv : CorruptedInv F C sim ke)
    (he : e ∈ (dhResolveExps F κ ke.desc sim.exps).eval.support) {j : Fin 2} (hj : j ∉ C) :
    ke.ke.key = expectedKey F ke.desc e sim.auth j ∧
      ke.ke.out j = (expectedKey F ke.desc e sim.auth j).isSome := by
  cases hox : sim.exps with
  | none =>
    obtain ⟨hs0, hs1, hkn, ho0, ho1⟩ := hinv.emptyOfNone hox
    fin_cases j <;>
      simp [hkn, ho0, ho1, KeState.out, expectedKey, DuplexState.get, hs0, hs1, AuthSlot.read]
  | some prev =>
    obtain rfl := eq_of_mem_support_dhResolveExps_some (hinv.expsLt prev hox) (hox ▸ he)
    exact hinv.keySync e hox j hj

private theorem dhCorrupted_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (hC : C.Nonempty)
    (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ) (sim : DhSimState) (ke : KeGroupState F)
    (hinv : CorruptedInv F C sim ke) :
    (dhCorruptedKernel F κ C (sim, ke)).bind
        (fun s₁ => Machine.closeEval (((dhRealMachine F gen κ C).handle q).run s₁)) =
      (Machine.closeEval (((dhIdealMachine F gen κ C).handle q).run (sim, ke))).bind
        fun y => (dhCorruptedKernel F κ C y.2).map fun s₁ => (y.1, s₁) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨u | a⟩⟩
  · by_cases hi : i ∈ C
    · uc_norm [execMachine_handle_inl_of_mem _ _ _ _ hi, dhCorruptedKernel,
        corruptRouter_handle_inl_of_mem C _ hi]
    · cases x with
      | params =>
        uc_norm [dhIdealMachine_handle_inl_of_notMem F gen κ C hi, dhCorruptedKernel,
          KeGroupState.input]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ =>
          (congrArg Machine.closeEval (dhRealMachine_handle_params F gen κ C hi
            (toRealState F κ C e sim ke).1 (toRealState F κ C e sim ke).2)).trans
            (Machine.closeEval_pure _)
      | key =>
        uc_norm [dhIdealMachine_handle_inl_of_notMem F gen κ C hi, dhCorruptedKernel, dhke_simps]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
        dsimp only [Function.comp_apply]
        refine ((congrArg Machine.closeEval (dhRealMachine_handle_key F gen κ C hi
          (toRealState F κ C e sim ke).1 (toRealState F κ C e sim ke).2)).trans
          (Machine.closeEval_pure _)).trans (congrArg PMF.pure ?_)
        have hpeer : 1 - i ∈ C := fin2_peer_mem hC hi
        obtain ⟨hkey, ho⟩ := hinv.keySync_resolve he hi
        have hout :
            ((Sum.inr <$> (KeState.input i ke.ke).1) : Option (F.Desc ⊕ List Bool)) =
              Sum.inr <$> expectedKey F ke.desc e sim.auth i := by
          rw [show (KeState.input i ke.ke).1 = if ke.ke.out i then ke.ke.key else none by
            fin_cases i <;> rfl, hkey, ho]
          cases expectedKey F ke.desc e sim.auth i <;> rfl
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only [dhRealKeyStep, KeGroupState.input]
          rw [hout]
          have hsp (t : AuthSlot) :
              (if !(toRealState F κ C e sim ke).1.started i then
                (toRealState F κ C e sim ke).2.set i t
              else (toRealState F κ C e sim ke).2).get (1 - i) = sim.auth.get (1 - i) := by
            split_ifs <;> simp [fin2_peer_ne, toRealState_get, toRealSlot, hpeer]
          simpa only [toRealState, expectedKey] using congrArg (fun slot : AuthSlot =>
            Sum.inr <$> slot.read.bind (deriveKey F ke.desc (e.get i))) (hsp _)
        · cases hreq : ke.req i <;> fin_cases i <;>
            simp_all [dhRealKeyStep, toRealState, DhState.setStarted, KeGroupState.input,
              KeState.input, KeState.setReq]
        · cases hreq : ke.req i <;> fin_cases i <;>
            simp_all [dhRealKeyStep, toRealState, toRealSlot,
              AuthSlot.submit, KeGroupState.input, KeState.input, KeState.setReq]
  · rw [dhIdealMachine_handle_inr_inl]
    uc_norm [dhCorruptedKernel]
  · cases u
    rw [dhIdealMachine_handle_net_params]
    uc_norm [dhCorruptedKernel, toRealState]
  · rw [dhIdealMachine_handle_net_duplex]
    uc_norm [dhCorruptedKernel]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
    obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    set auth₁ := (toRealState F κ C e sim ke).2
    set d' := (DuplexState.routed (fun _ _ => true) C a auth₁).2
    set ke' := (dhFlushBackdoor F C ke.desc e d').foldl
      (fun st b => (KeGroupState.backdoor F b st).2) ke
    obtain ⟨hdesc', -, hreq0', hreq1'⟩ :=
      foldl_backdoor_preserves (dhFlushBackdoor F C ke.desc e d') ke
    uc_norm [dhIdealDuplexStep, syncAuth_eq_realAuth hinv he, dhCorruptedKernel]
    rw [hdesc', dhResolveExps_some_eq hl0 hl1]
    uc_norm
    apply congrArg PMF.pure
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only [toRealState, d', auth₁] at hdesc' hreq0' hreq1' ⊢
      rw [hdesc', hreq0', hreq1']
    · obtain ⟨-, hhon, -, -, hsp⟩ := duplexRouted_props C a auth₁ (real_relImp hinv e)
      have hslot (i : Fin 2) :
          d'.get i = toRealSlot F C e { exps := some e, auth := d' } ke' i := by
        by_cases hi : i ∈ C
        · simp [toRealSlot, hi]
        · have hreq : ke'.req i = ke.req i := by fin_cases i <;> assumption
          have hm : (d'.get i).msg =
              if ke.req i then some (shareWord F ke.desc (e.get i)) else none := by
            simpa only [auth₁, toRealState_get, toRealSlot, hi, ↓reduceIte] using hhon i hi
          cases hd : d'.get i
          rw [hd] at hm
          dsimp only [toRealSlot, ke'] at hreq hdesc' ⊢
          rw [ite_eq_right hi, hd, hdesc', hreq]
          exact congrArg (AuthSlot.mk · _) hm
      exact DuplexState.ext hsp (hslot 0) (hslot 1)

private theorem dhCorrupted_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (hC : C.Nonempty) (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ)
    (sim : DhSimState) (ke : KeGroupState F) (hinv : CorruptedInv F C sim ke)
    (y : execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) q ×
      (DhSimState × KeGroupState F))
    (hy : y ∈ (Machine.closeEval (((dhIdealMachine F gen κ C).handle q).run (sim, ke))).support) :
    CorruptedInv F C y.2.1 y.2.2 := by
  refine dhIdealMachine_keep_of_cases hinv (fun i _ => ?_) (fun a e he => ?_) hy
  · exact {
      external := by fin_cases i <;> exact hinv.external
      emptyOfNone := fun h => by
        obtain ⟨a, b, c, d, f⟩ := hinv.emptyOfNone h
        fin_cases i <;> exact ⟨a, b, c, d, f⟩
      expsLt := fun e he => by fin_cases i <;> exact hinv.expsLt e he
      relImpMsg := hinv.relImpMsg
      honestSlot := fun k hk hm =>
        ⟨ke.req_input_key_of_req i k (hinv.honestSlot k hk hm).1,
          fun e he => by fin_cases i <;> exact (hinv.honestSlot k hk hm).2 e he⟩
      keySync := fun e he j hj => by fin_cases i <;> exact hinv.keySync e he j hj }
  · obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    simp only [dhIdealDuplexStep, syncAuth_eq_realAuth hinv he]
    set auth₁ := (toRealState F κ C e sim ke).2
    set auth₂ := (DuplexState.routed (fun _ _ => true) C a auth₁).2
    obtain ⟨hdesc, hkeEq⟩ :=
      foldl_keGroupState_backdoor_eq (dhFlushBackdoor F C ke.desc e auth₂) ke
    obtain ⟨hrel2, hhon2, hmonoM, hmonoR, -⟩ := duplexRouted_props C a auth₁ (real_relImp hinv e)
    have hprev : ∀ j : Fin 2, j ∉ C →
        ke.ke.key = expectedKey F ke.desc e auth₁ j ∧
          ke.ke.out j = (expectedKey F ke.desc e auth₁ j).isSome := fun j hj => by
      have hslotE : auth₁.get (1 - j) = sim.auth.get (1 - j) := by
        simp [auth₁, toRealState_get, toRealSlot, fin2_peer_mem hC hj]
      simpa only [expectedKey, hslotE] using hinv.keySync_resolve he hj
    obtain ⟨-, hext', hreq0', hreq1', hout', hkey'⟩ :=
      foldl_keState_backdoor_dhFlush_of_nonempty F hC ke.desc e hinv.external
        (fun j hj ho => by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((hprev j hj).2.symm.trans ho)
          exact Option.isSome_iff_exists.mpr ⟨w, deriveKey_read_mono hmonoM hmonoR hw⟩)
        (fun j hj => by
          cases hw : expectedKey F ke.desc e auth₁ j with
          | none => exact .inl ((hprev j hj).1.trans hw)
          | some w =>
            exact .inr
              ((hprev j hj).1.trans (hw.trans (deriveKey_read_mono hmonoM hmonoR hw).symm)))
    refine {
      external := hkeEq ▸ hext'
      emptyOfNone := fun h => by simp at h
      expsLt := fun e' he' => Option.some.inj he' ▸ hdesc.symm ▸ ⟨hl0, hl1⟩
      relImpMsg := hrel2
      honestSlot := fun i hi hm => by
        have hm1 : (auth₂.get i).msg =
            if ke.req i then some (shareWord F ke.desc (e.get i)) else none := by
          simpa only [auth₁, toRealState_get, toRealSlot, hi, ↓reduceIte] using hhon2 i hi
        rw [hm1] at hm
        have hreq : ke.req i = true := by cases h : ke.req i <;> simp [h] at hm ⊢
        refine ⟨by
            dsimp only [KeGroupState.req]
            rw [hkeEq]
            fin_cases i <;> exact (by assumption : _ = ke.req _).trans hreq,
          fun e' he' => Option.some.inj he' ▸ hdesc.symm ▸ hm1.trans (by simp [hreq])⟩
      keySync := fun e' he' j hj =>
        Option.some.inj he' ▸ hdesc.symm ▸ hkeEq ▸ ⟨hkey' j hj, hout' j hj⟩ }

private theorem eval_exec_dh_dummy_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (κ : ℕ) (aux : List Bool) :
    (exec (dhReal F gen) (dummyAdversary 2 _ _) C Z κ aux).eval =
      (exec (fkeGroup F gen).toProtocol (dhSim F) C Z κ aux).eval := by
  rw [exec_dummyAdversary]
  have hne : C ≠ ∅ := hC.ne_empty
  refine Machine.eval_run_eq_of_kernel (dhRealMachine F gen κ C) (dhIdealMachine F gen κ C)
    (fun s : DhSimState × KeGroupState F => CorruptedInv F C s.1 s.2)
    (dhCorruptedKernel F κ C)
    (fun q (s : DhSimState × KeGroupState F) hs => dhCorrupted_step F gen κ hC q s.1 s.2 hs)
    (fun q (s : DhSimState × KeGroupState F) hs y hy =>
      dhCorrupted_keep F gen κ hC q s.1 s.2 hs y hy) ?_ ?_ (Z κ aux)
  · uc_norm [dhRealMachine, dhIdealMachine, corruptRouter, execMachine, dhReal, compose,
      Machine.comp, hybridWrap, liftAdversary, Machine.liftRight, fauthDuplex, dhProtocol,
      fkeGroup, dhSim, IdealFunctionality.toProtocol, hne, ↓reduceIte, dhCorruptedKernel,
      dhResolveExps]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x0 _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x1 _ => ?_
    apply congrArg PMF.pure
    simp [toRealState, toRealSlot, KeGroupState.req, DuplexState.get]
  · intro (s : DhSimState × KeGroupState F) hs
    change s ∈ ((fkeGroup F gen).init κ C >>= fun ke =>
      (dhSim F κ C).init >>= fun sim => pure (sim, ke)).eval.support at hs
    supp_cases hs [fkeGroup, dhSim, hne]
    exact {
      external := rfl
      emptyOfNone := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
      expsLt := fun _ h => by simp at h
      relImpMsg := fun i hr => by fin_cases i <;> simp [DuplexState.get] at hr
      honestSlot := fun i _ hm => by fin_cases i <;> simp [DuplexState.get] at hm
      keySync := fun _ h => by simp at h }

/-- **Exact simulation under corruption.** For every `DecodablePrimeOrderGroupFamily` `F`, every
parameter sampler `gen : ℕ → ProbComp F.Desc`, every nonempty corruption set `C : Finset (Fin 2)`
(`{0}`, `{1}`, or `{0, 1}`), every adversary `A`, every environment `Z`, and every `(κ, aux)`, the
real execution of `dhReal F gen` with `A` has the exact same output distribution as the ideal
execution of `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A`. -/
theorem eval_exec_dh_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (dhReal F gen) A C Z κ aux).eval =
      (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ aux).eval := by
  rw [exec_eq_exec_dummy (dhReal F gen) A C Z κ aux,
    exec_compSim (fkeGroup F gen).toProtocol (dhSim F) A C Z κ aux]
  exact eval_exec_dh_dummy_eq_of_nonempty F gen hC (absorbAdversary C A Z) κ aux

end Cslib.Crypto.Protocols.UC
