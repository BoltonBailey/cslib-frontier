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
import CslibFrontier.Probability.PMF.Bind

/-!
# Handler reductions and exact simulation under corruption for UC Diffie–Hellman

This module provides two things for the sampled-setup Diffie–Hellman key exchange of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Defs.lean`:

1. One-step handler equations and helper lemmas for the dummy-adversary real execution machine
   `dhRealMachine` and ideal execution machine `dhIdealMachine`.
2. Exact simulation whenever at least one party is corrupted (`eval_exec_dh_eq_of_nonempty`): for
   every nonempty `C : Finset (Fin 2)` (`{0}`, `{1}`, or `{0, 1}`), every adversary `A`, every
   environment `Z`, and every `(κ, aux)`, the output distributions of `dhReal F gen` with `A` and
   `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A` coincide identically.

The proof uses `Machine.eval_run_eq_of_kernel` (`KernelIntertwine.lean`) with a state kernel from
the ideal machine to the real machine that resolves the simulator's lazy exponent draw via
`dhResolveExps` when `sim.exps = none` and becomes a Dirac distribution once sampled.

This is an original lemma of this library for its own static-corruption pull-based execution model.
The all-honest DDH reduction together with its strict-PPT certificates and computational UC
emulation theorem is deferred to the stacked follow-up PR (`feat/uc-dh-ke-ppt`, tracked under #8377
and #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhRealMachine`, `Cslib.Crypto.Protocols.UC.dhIdealMachine`: the
  closed real and ideal execution machines for the dummy adversary.
* `Cslib.Crypto.Protocols.UC.dhRealKeyStep`, `Cslib.Crypto.Protocols.UC.dhIdealDuplexStep`:
  deterministic one-step transitions for honest-party key polling and simulator duplex queries.

## Main results

* `Cslib.Crypto.Protocols.UC.dhRealMachine_handle_params`,
  `Cslib.Crypto.Protocols.UC.dhRealMachine_handle_key`,
  `Cslib.Crypto.Protocols.UC.dhRealMachine_handle_net_duplex`: one-step handler equations for the
  closed real execution machine.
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
  rw [corruptRouter_handle_inl_of_notMem C _ hi]; rfl

private theorem duplexRouter_handle_inr (dom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (d : DuplexState) :
    ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).handle (.inr a)).run d =
      pure (DuplexState.routed dom C a d) := by
  rcases a with ⟨i, x⟩ | b
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      simp only [DuplexState.routed, routedPure, routeNet, hi, ↓reduceIte]; rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      simp only [DuplexState.routed, routedPure, routeNet, hi, ↓reduceIte]; rfl
  · rw [corruptRouter_handle_inr_inr]; rfl

private theorem fkeRouter_handle_backdoor (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (b : KeBackdoor)
    (ke : KeGroupState F) :
    ((corruptRouter C ((fkeGroup F gen).toProtocol κ C)).handle (.inr (.inr b))).run ke =
      let step := KeGroupState.backdoor F b ke
      pure (.inr step.1, step.2) := by
  rw [corruptRouter_handle_inr_inr]; rfl

private theorem runFrom_fke_status (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (ke : KeGroupState F) :
    (corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
        (liftNet (queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr .status))) ke =
      pure (.inr ke.toStatus, ke) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_query, Machine.runFrom_query, fkeRouter_handle_backdoor]
  rfl

private theorem runFrom_dhCallBackdoors (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (qs : List KeBackdoor)
    (ke : KeGroupState F) :
    (corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
        (liftNet (dhCallBackdoors F qs)) ke =
      pure ((), qs.foldl (fun st b => (KeGroupState.backdoor F b st).2) ke) := by
  induction qs generalizing ke with
  | nil => rfl
  | cons b rest ih =>
    change (corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
      (liftNet (((fun _ => ()) <$>
        queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b)) >>=
        fun _ => dhCallBackdoors F rest)) ke = _
    have hstep :
        (corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
          (liftNet ((fun _ => ()) <$>
            queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b))) ke =
          pure ((), (KeGroupState.backdoor F b ke).2) := by
      dsimp only [liftNet]
      erw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
        Machine.runFrom_query, fkeRouter_handle_backdoor]
      rfl
    exact (runFrom_liftNet_bind_of_pure _ _ hstep).trans (ih _)

/-- One activation of `dhRealMachine` on an honest party's `params` query returns `some (.inl d)`
without changing state. -/
theorem dhRealMachine_handle_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C)
    (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inl (i, .params))).run (p, d) =
      pure (some (Sum.inl p.desc), (p, d)) := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fauthDuplex fun _ _ => true).toProtocol κ C)).runFrom
      (liftParty (if i ∈ C then pure (none, p) else pure (some (Sum.inl p.desc), p))) d = _
  simp only [hi, ↓reduceIte]
  rfl

/-- One activation of `dhRealMachine` on an honest party's `key` query computes `dhRealKeyStep`. -/
theorem dhRealMachine_handle_key (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inl (i, .key))).run (p, d) =
      pure (dhRealKeyStep F i p d) := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fauthDuplex fun _ _ => true).toProtocol κ C)).runFrom
      (liftParty (((dhProtocol F gen κ C).handle (.inl (i, .key))).run p)) d = _
  have hprot : ((dhProtocol F gen κ C).handle (.inl (i, .key))).run p =
      if !p.started i then
        ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
          (i, .send (shareWord F p.desc (p.exps.get i))) >>= fun _ =>
        ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool)) (i, .recv) >>= fun r =>
          pure (Sum.inr <$> r.bind (deriveKey F p.desc (p.exps.get i)), p.setStarted i)
      else
        ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool)) (i, .recv) >>= fun r =>
          pure (Sum.inr <$> r.bind (deriveKey F p.desc (p.exps.get i)), p) := by
    change (if i ∈ C then _ else _) = _
    simp only [hi, ↓reduceIte]
    rfl
  rw [hprot]
  unfold dhRealKeyStep
  dsimp only [liftParty]
  split_ifs
  · erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
      Machine.runFrom_query, duplexRouter_handle_inl hi, pure_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, Machine.runFrom_bind, Machine.runFrom_query,
      duplexRouter_handle_inl hi, pure_bind]
    rfl
  · erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
      Machine.runFrom_query, duplexRouter_handle_inl hi, pure_bind]
    rfl

/-- An adversary-routed party input to `dhRealMachine` always returns `.inl none` without changing
state. -/
private theorem dhRealMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : KeGroupInput)
    (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inr (.inl (i, x)))).run (p, d) =
      pure (.inl none, (p, d)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    refine (StateT.run_map _ _ _).trans ?_
    change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((fauthDuplex fun _ _ => true).toProtocol κ C)).runFrom
        (liftParty (if i ∈ C then pure (none, p) else _)) d) = _
    simp only [hi, ↓reduceIte]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    rfl

/-- Querying the parameter network port of `dhRealMachine` returns `some p.desc` without changing
state. -/
private theorem dhRealMachine_handle_net_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inr (.inr (.inl ())))).run (p, d) =
      pure (.inr (.inl (some p.desc)), (p, d)) := by
  rw [corruptRouter_handle_inr_inr]
  rfl

/-- Querying the duplex-channel network port of `dhRealMachine` executes `DuplexState.routed`. -/
theorem dhRealMachine_handle_net_duplex (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ C).handle (.inr (.inr (.inr a)))).run (p, d) =
      let step := DuplexState.routed (fun _ _ => true) C a d
      pure (.inr (.inr step.1), (p, step.2)) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  change _ <$> (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fauthDuplex fun _ _ => true).toProtocol κ C)).runFrom
      ((StateT.lift (Sum.inr <$> queryAdv a)).run p) d) = _
  erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
    duplexRouter_handle_inr]
  rfl

/-- One activation of `dhIdealMachine` on an honest party's query computes `KeGroupState.input`. -/
private theorem dhIdealMachine_handle_inl_of_notMem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C)
    (x : KeGroupInput) (sim : DhSimState) (ke : KeGroupState F) :
    ((dhIdealMachine F gen κ C).handle (.inl (i, x))).run (sim, ke) =
      let step := KeGroupState.input i x ke
      pure (step.1, (sim, step.2)) :=
  (execMachine_handle_inl_of_notMem (fkeGroup F gen).toProtocol (dhSim F) κ C hi x (sim, ke)).trans
    rfl

/-- An adversary-routed party input to `dhIdealMachine` always returns `.inl none` without changing
state. -/
private theorem dhIdealMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : KeGroupInput)
    (sim : DhSimState) (ke : KeGroupState F) :
    ((dhIdealMachine F gen κ C).handle (.inr (.inl (i, x)))).run (sim, ke) =
      pure (.inl none, (sim, ke)) :=
  rfl

/-- Querying the parameter network port of `dhIdealMachine` returns `some ke.desc` without changing
state. -/
private theorem dhIdealMachine_handle_net_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sim : DhSimState)
    (ke : KeGroupState F) :
    ((dhIdealMachine F gen κ C).handle (.inr (.inr (.inl ())))).run (sim, ke) =
      pure (.inr (.inl (some ke.desc)), (sim, ke)) := by
  refine (execMachine_handle_inr (fkeGroup F gen).toProtocol (dhSim F) κ C
    (.inr (.inl ())) (sim, ke)).trans ?_
  change _ <$> (corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
    (liftNet (queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr .status) >>=
      fun _ => _)) ke = _
  erw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fke_status F gen κ C ke)]
  rfl

/-- Querying the duplex-channel network port of `dhIdealMachine` resolves the simulator's exponents
via `dhResolveExps` and then executes `dhIdealDuplexStep`. -/
private theorem dhIdealMachine_handle_net_duplex (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (sim : DhSimState) (ke : KeGroupState F) :
    Machine.closeEval
        (((dhIdealMachine F gen κ C).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
      (dhResolveExps F κ ke.desc sim.exps).eval.map fun e =>
        let step := dhIdealDuplexStep F κ C a e sim ke
        (.inr (.inr step.1), step.2) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inr (fkeGroup F gen).toProtocol (dhSim F)
    κ C (.inr (.inr a)) (sim, ke))).trans ?_
  erw [Machine.closeEval_map]
  change PMF.map _ (Machine.closeEval
    ((corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
      (liftNet (queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr .status) >>=
        fun _ => _)) ke)) = _
  erw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fke_status F gen κ C ke)]
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  change PMF.map _ (Machine.closeEval
    ((corruptRouter C ((fkeGroup F gen).toProtocol κ C)).runFrom
      (liftNet (dhCallBackdoors F _ >>= fun _ => _)) ke)) = _
  erw [runFrom_liftNet_bind_of_pure _ _ (runFrom_dhCallBackdoors F gen κ C _ ke)]
  exact PMF.pure_map _ _

/-! ### Shared support and monotonicity helpers -/

/-- Every exponent pair in the support of `dhResolveExps` is reduced below `F.order d`. -/
private theorem mem_support_dhResolveExps {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {ox : Option DhExps} {e : DhExps} (he : e ∈ (dhResolveExps F κ d ox).eval.support) :
    e.exp0 < F.order d ∧ e.exp1 < F.order d := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  cases ox with
  | some prev =>
    simp only [dhResolveExps, ProbComp.eval_pure, PMF.mem_support_pure_iff] at he
    subst he
    exact ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩
  | none =>
    simp only [dhResolveExps, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at he
    rcases he with ⟨x0, -, x1, -, rfl⟩
    exact ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩

/-- On already-reduced exponents, `dhResolveExps` returns them unchanged without sampling. -/
private theorem dhResolveExps_some_eq {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {e : DhExps} (h0 : e.exp0 < F.order d) (h1 : e.exp1 < F.order d) :
    dhResolveExps F κ d (some e) = pure e := by
  simp only [dhResolveExps, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]

/-- Once a reduced exponent pair `prev` is stored, every element in the support of
`dhResolveExps F κ d (some prev)` equals `prev`. -/
private theorem eq_of_mem_support_dhResolveExps_some {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {d : F.Desc} {prev e : DhExps} (hlt : prev.exp0 < F.order d ∧ prev.exp1 < F.order d)
    (he : e ∈ (dhResolveExps F κ d (some prev)).eval.support) : e = prev := by
  rw [dhResolveExps_some_eq hlt.1 hlt.2, ProbComp.eval_pure, PMF.mem_support_pure_iff] at he
  exact he

/-- Monotonicity and write-once invariants of `DuplexState.routed` under the universal domain:
`released → msg.isSome` is preserved, honest-slot messages never change, recorded messages persist,
released flags persist, and `secParam` is unchanged. -/
private theorem duplexRouted_props (C : Finset (Fin 2)) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    (d : DuplexState)
    (hrel : ∀ i : Fin 2, (d.get i).released = true → (d.get i).msg.isSome = true) :
    let d' := (DuplexState.routed (fun _ _ => true) C a d).2
    (∀ i : Fin 2, (d'.get i).released = true → (d'.get i).msg.isSome = true) ∧
      (∀ i : Fin 2, i ∉ C → (d'.get i).msg = (d.get i).msg) ∧
      (∀ i : Fin 2, ∀ w, (d.get i).msg = some w → (d'.get i).msg = some w) ∧
      (∀ i : Fin 2, (d.get i).released = true → (d'.get i).released = true) ∧
      d'.secParam = d.secParam := by
  have htriv :
      (∀ i : Fin 2, (d.get i).released = true → (d.get i).msg.isSome = true) ∧
        (∀ i : Fin 2, i ∉ C → (d.get i).msg = (d.get i).msg) ∧
        (∀ i : Fin 2, ∀ w, (d.get i).msg = some w → (d.get i).msg = some w) ∧
        (∀ i : Fin 2, (d.get i).released = true → (d.get i).released = true) ∧
        d.secParam = d.secParam :=
    ⟨hrel, fun _ _ => rfl, fun _ _ h => h, fun _ h => h, rfl⟩
  rcases a with ⟨k, x⟩ | b
  · by_cases hk : k ∈ C
    · cases x with
      | send w =>
        have hsd : (DuplexState.routed (fun _ _ => true) C (.inl (k, .send w)) d).2 =
            d.set k ((d.get k).submit (fun _ => true) w) := by
          simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
        dsimp only; rw [hsd]
        refine ⟨fun i => ?_, fun i hi => ?_, fun i w0 hw0 => ?_, fun i => ?_,
          DuplexState.secParam_set _ _ _⟩
        · by_cases hik : i = k
          · subst hik; rw [DuplexState.get_set_self]
            cases hm : (d.get i).msg <;> simp [AuthSlot.submit, hm]
          · rw [DuplexState.get_set_of_ne _ hik]; exact hrel i
        · exact congrArg AuthSlot.msg (DuplexState.get_set_of_ne d (fun h : i = k => hi (h ▸ hk)) _)
        · by_cases hik : i = k
          · subst hik; rw [DuplexState.get_set_self]; simp [AuthSlot.submit, hw0]
          · rw [DuplexState.get_set_of_ne _ hik]; exact hw0
        · by_cases hik : i = k
          · subst hik; rw [DuplexState.get_set_self]
            cases hm : (d.get i).msg <;> simp [AuthSlot.submit, hm]
          · rw [DuplexState.get_set_of_ne _ hik]; exact id
      | recv =>
        have hsd : (DuplexState.routed (fun _ _ => true) C (.inl (k, .recv)) d).2 = d := by
          simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
        dsimp only; rw [hsd]; exact htriv
    · have hsd : (DuplexState.routed (fun _ _ => true) C (.inl (k, x)) d).2 = d := by
        simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
      dsimp only; rw [hsd]; exact htriv
  · cases b with
    | leak k => exact htriv
    | release k =>
      have hsd : (DuplexState.routed (fun _ _ => true) C (.inr (.release k)) d).2 =
          d.set k (d.get k).release := rfl
      dsimp only; rw [hsd]
      refine ⟨fun i => ?_, fun i _ => ?_, fun i w0 hw0 => ?_, fun i => ?_,
        DuplexState.secParam_set _ _ _⟩
      · by_cases hik : i = k
        · subst hik; rw [DuplexState.get_set_self]
          cases hm : (d.get i).msg with
          | none =>
            intro hr
            have h0 := hrel i (by simpa [AuthSlot.release, hm] using hr)
            simp [hm] at h0
          | some w => simp [AuthSlot.release, hm]
        · rw [DuplexState.get_set_of_ne _ hik]; exact hrel i
      · by_cases hik : i = k
        · subst hik; rw [DuplexState.get_set_self]
          cases hm : (d.get i).msg <;> simp [AuthSlot.release, hm]
        · rw [DuplexState.get_set_of_ne _ hik]
      · by_cases hik : i = k
        · subst hik; rw [DuplexState.get_set_self]; simp [AuthSlot.release, hw0]
        · rw [DuplexState.get_set_of_ne _ hik]; exact hw0
      · by_cases hik : i = k
        · subst hik; rw [DuplexState.get_set_self]; intro hr
          simp [AuthSlot.release, hrel i hr]
        · rw [DuplexState.get_set_of_ne _ hik]; exact id

/-- Reading slot `i` after `dhSyncAuth`: corrupted slots are unchanged, while honest slots with
`ke.req i = true` submit `shareWord F ke.desc (e.get i)`. -/
private theorem dhSyncAuth_get (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (st : KeGroupStatus F) (e : DhExps) (auth : DuplexState) (i : Fin 2) :
    (dhSyncAuth F C st e auth).get i =
      if i ∉ C ∧ st.req i then
        (auth.get i).submit (fun _ => true) (shareWord F st.desc (e.get i))
      else auth.get i := by
  match i with
  | 0 => dsimp only [dhSyncAuth]; split_ifs <;> rfl
  | 1 => dsimp only [dhSyncAuth]; split_ifs <;> rfl

private theorem foldl_backdoor_preserves {F : DecodablePrimeOrderGroupFamily}
    (qs : List KeBackdoor) (ke : KeGroupState F) :
    let ke' := qs.foldl (fun st b => (KeGroupState.backdoor F b st).2) ke
    ke'.desc = ke.desc ∧ ke'.ke.external = ke.ke.external ∧
      ke'.ke.req0 = ke.ke.req0 ∧ ke'.ke.req1 = ke.ke.req1 := by
  induction qs generalizing ke with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    have h1 :
        let ke1 := (KeGroupState.backdoor F b ke).2
        ke1.desc = ke.desc ∧ ke1.ke.external = ke.ke.external ∧
          ke1.ke.req0 = ke.ke.req0 ∧ ke1.ke.req1 = ke.ke.req1 := by
      cases b with
      | status => exact ⟨rfl, rfl, rfl, rfl⟩
      | deliver i =>
        dsimp only [KeGroupState.backdoor, KeState.backdoor]
        split_ifs <;> fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩
      | setKey k =>
        dsimp only [KeGroupState.backdoor, KeState.backdoor]
        split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have h2 := ih (KeGroupState.backdoor F b ke).2
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-! ### Exact simulation for nonempty corruption sets -/

private theorem fin2_peer_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

private theorem fin2_peer_mem {C : Finset (Fin 2)} (hC : C.Nonempty) {j : Fin 2} (hj : j ∉ C) :
    1 - j ∈ C := by
  rcases hC with ⟨k, hk⟩
  fin_cases k <;> fin_cases j <;> simp_all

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
  have hslot : ∀ i : Fin 2,
      (dhSyncAuth F C ke.toStatus e { sim.auth with secParam := κ }).get i =
        toRealSlot F C e sim ke i := by
    intro i
    rw [dhSyncAuth_get]
    have hget : ({ sim.auth with secParam := κ } : DuplexState).get i = sim.auth.get i := by
      fin_cases i <;> rfl
    have hreqE : ke.toStatus.req i = ke.req i := by fin_cases i <;> rfl
    rw [hget, hreqE]
    unfold toRealSlot
    by_cases hi : i ∈ C
    · simp only [hi, not_true_eq_false, false_and, ↓reduceIte]
    · simp only [hi, not_false_eq_true, true_and, ↓reduceIte]
      rcases hsi : sim.auth.get i with ⟨m, r⟩
      cases m with
      | none => cases hreq : ke.req i <;> rfl
      | some w =>
        have hmsg : (sim.auth.get i).msg.isSome = true := by rw [hsi]; rfl
        obtain ⟨hreq, hval⟩ := hinv.honestSlot i hi hmsg
        have hw : w = shareWord F ke.desc (e.get i) := by
          cases hox : sim.exps with
          | none =>
            obtain ⟨hs0, hs1, -, -, -⟩ := hinv.emptyOfNone hox
            fin_cases i <;> simp [DuplexState.get, hs0, hs1] at hsi
          | some prev =>
            obtain rfl := eq_of_mem_support_dhResolveExps_some (hinv.expsLt prev hox) (hox ▸ he)
            exact Option.some.inj ((congrArg AuthSlot.msg hsi).symm.trans (hval e hox))
        simp only [hreq, ↓reduceIte, AuthSlot.submit, Option.isNone_some, Bool.false_and,
          Bool.false_eq_true, hw]
  rcases h1 : dhSyncAuth F C ke.toStatus e { sim.auth with secParam := κ } with ⟨sp, s0, s1⟩
  have hsp : sp = κ := by
    have := congrArg DuplexState.secParam h1
    dsimp only [dhSyncAuth] at this
    split_ifs at this <;> simpa using this.symm
  have hs0 : s0 = toRealSlot F C e sim ke 0 := by simpa [h1, DuplexState.get] using hslot 0
  have hs1 : s1 = toRealSlot F C e sim ke 1 := by simpa [h1, DuplexState.get] using hslot 1
  simp only [toRealState, hsp, hs0, hs1]

private theorem flush_keySync {F : DecodablePrimeOrderGroupFamily} {C : Finset (Fin 2)}
    (hC : C.Nonempty) {e : DhExps} {ke : KeGroupState F} {auth₁ auth₂ : DuplexState}
    (hext : ke.ke.external = true)
    (hmono_msg : ∀ i w, (auth₁.get i).msg = some w → (auth₂.get i).msg = some w)
    (hmono_rel : ∀ i, (auth₁.get i).released = true → (auth₂.get i).released = true)
    (hprev : ∀ j : Fin 2, j ∉ C →
      ke.ke.key = expectedKey F ke.desc e auth₁ j ∧
        ke.ke.out j = (expectedKey F ke.desc e auth₁ j).isSome)
    (j : Fin 2) (hj : j ∉ C) :
    let ke' := (dhFlushBackdoor F C ke.desc e auth₂).foldl
      (fun st b => (KeGroupState.backdoor F b st).2) ke
    ke'.ke.key = expectedKey F ke'.desc e auth₂ j ∧
      ke'.ke.out j = (expectedKey F ke'.desc e auth₂ j).isSome := by
  have hpeer : 1 - j ∈ C := fin2_peer_mem hC hj
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  have hflush : dhFlushBackdoor F C ke.desc e auth₂ =
      match expectedKey F ke.desc e auth₂ j with
      | some k => [.setKey k, .deliver j]
      | none => [] := by
    match j, hj, hpeer with
    | 0, hj, h1m =>
      have h1' : (1 : Fin 2) ∈ C := h1m
      cases hr : (auth₂.get 1).released <;>
        cases hm : (auth₂.get 1).msg.bind (deriveKey F ke.desc (e.get 0)) <;>
        simp [dhFlushBackdoor, expectedKey, AuthSlot.read, h10, hj, h1', hr, hm]
    | 1, hj, h0m =>
      have h0' : (0 : Fin 2) ∈ C := h0m
      cases hr : (auth₂.get 0).released <;>
        cases hm : (auth₂.get 0).msg.bind (deriveKey F ke.desc (e.get 1)) <;>
        simp [dhFlushBackdoor, expectedKey, AuthSlot.read, h10, hj, h0', hr, hm]
  have hdesc := (foldl_backdoor_preserves (dhFlushBackdoor F C ke.desc e auth₂) ke).1
  dsimp only
  rw [hdesc, hflush]
  obtain ⟨hk1, ho1⟩ := hprev j hj
  cases h2 : expectedKey F ke.desc e auth₂ j with
  | none =>
    have h1 : expectedKey F ke.desc e auth₁ j = none := by
      unfold expectedKey AuthSlot.read at h2 ⊢
      cases hr : (auth₁.get (1 - j)).released with
      | false => rfl
      | true =>
        cases hm : (auth₁.get (1 - j)).msg with
        | none => rfl
        | some w =>
          have hrel2 := hmono_rel (1 - j) hr
          have hmsg2 := hmono_msg (1 - j) w hm
          simp only [hrel2, ↓reduceIte, hmsg2, Option.bind_some] at h2
          simp only [↓reduceIte, Option.bind_some, h2]
    rw [h1] at hk1 ho1
    exact ⟨hk1, ho1⟩
  | some k =>
    have hk_elem : F.isElem (ke.desc, k) = true := by
      unfold expectedKey AuthSlot.read at h2
      cases hr : (auth₂.get (1 - j)).released with
      | false => simp [hr] at h2
      | true =>
        simp only [hr, ↓reduceIte, Option.bind_eq_some_iff] at h2
        rcases h2 with ⟨w, -, hdk⟩
        exact isElem_of_deriveKey_eq_some F ke.desc (e.get j) hdk
    cases h1 : expectedKey F ke.desc e auth₁ j with
    | none =>
      rw [h1] at hk1 ho1
      fin_cases j <;>
        simp [KeGroupState.backdoor, KeState.backdoor, KeState.setOut, KeState.out, hext, hk1,
          hk_elem]
    | some k0 =>
      have hk0 : k0 = k := by
        unfold expectedKey AuthSlot.read at h1 h2
        cases hr : (auth₁.get (1 - j)).released with
        | false => simp [hr] at h1
        | true =>
          simp only [hr, ↓reduceIte, Option.bind_eq_some_iff] at h1
          rcases h1 with ⟨w, hm, hdk⟩
          have hrel2 := hmono_rel (1 - j) hr
          have hmsg2 := hmono_msg (1 - j) w hm
          simp only [hrel2, ↓reduceIte, hmsg2, Option.bind_some, hdk, Option.some.injEq] at h2
          exact h2
      subst hk0
      rw [h1] at hk1 ho1
      fin_cases j <;>
        simp [KeGroupState.backdoor, KeState.backdoor, KeState.setOut, KeState.out, hk1]

private noncomputable def dhCorruptedKernel (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (s : DhSimState × KeGroupState F) : PMF (DhState F × DuplexState) :=
  (dhResolveExps F κ s.2.desc s.1.exps).eval.map fun e => toRealState F κ C e s.1 s.2

private theorem real_relImp {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {C : Finset (Fin 2)}
    {sim : DhSimState} {ke : KeGroupState F} (hinv : CorruptedInv F C sim ke) (e : DhExps)
    (i : Fin 2) (hr : ((toRealState F κ C e sim ke).2.get i).released = true) :
    ((toRealState F κ C e sim ke).2.get i).msg.isSome = true := by
  rw [toRealState_get] at hr ⊢
  by_cases hi : i ∈ C
  · simp only [toRealSlot, hi, ↓reduceIte] at hr ⊢; exact hinv.relImpMsg i hr
  · simp only [toRealSlot, hi, ↓reduceIte] at hr ⊢
    simp [(hinv.honestSlot i hi (hinv.relImpMsg i hr)).1]

private theorem dhCorrupted_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (hC : C.Nonempty)
    (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ) (sim : DhSimState) (ke : KeGroupState F)
    (hinv : CorruptedInv F C sim ke) :
    (dhCorruptedKernel F κ C (sim, ke)).bind
        (fun s₁ => Machine.closeEval (((dhRealMachine F gen κ C).handle q).run s₁)) =
      (Machine.closeEval (((dhIdealMachine F gen κ C).handle q).run (sim, ke))).bind
        fun y => (dhCorruptedKernel F κ C y.2).map fun s₁ => (y.1, s₁) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · by_cases hi : i ∈ C
    · have hR : ∀ s₁ : DhState F × DuplexState,
          Machine.closeEval (((dhRealMachine F gen κ C).handle (.inl (i, x))).run s₁) =
            PMF.pure (none, s₁) := fun s₁ => by
        rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl
      have hI :
          Machine.closeEval (((dhIdealMachine F gen κ C).handle (.inl (i, x))).run (sim, ke)) =
            PMF.pure (none, (sim, ke)) := by
        rw [execMachine_handle_inl_of_mem _ _ _ _ hi]; rfl
      erw [hI, PMF.pure_bind]
      simp only [dhCorruptedKernel, PMF.bind_map, PMF.map_comp]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => hR _
    · cases x with
      | params =>
        erw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_pure, PMF.pure_bind]
        simp only [dhCorruptedKernel, KeGroupState.input, PMF.bind_map, PMF.map_comp,
          Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
        erw [dhRealMachine_handle_params _ _ _ _ hi, Machine.closeEval_pure]
        rfl
      | key =>
        erw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_pure, PMF.pure_bind]
        have hdesc : (KeGroupState.input i .key ke).2.desc = ke.desc := rfl
        simp only [dhCorruptedKernel, PMF.bind_map, PMF.map_comp, Function.comp_def, hdesc]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
        erw [dhRealMachine_handle_key _ _ _ _ hi, Machine.closeEval_pure]
        apply congrArg PMF.pure
        have hpeer : 1 - i ∈ C := fin2_peer_mem hC hi
        have hout :
            ((Sum.inr <$> (KeState.input i ke.ke).1) : Option (F.Desc ⊕ List Bool)) =
              Sum.inr <$> expectedKey F ke.desc e sim.auth i := by
          dsimp only [KeState.input]
          have hke_out : (ke.ke.setReq i).out i = ke.ke.out i := by fin_cases i <;> rfl
          have hke_key : (ke.ke.setReq i).key = ke.ke.key := by fin_cases i <;> rfl
          rw [hke_out, hke_key]
          cases hox : sim.exps with
          | none =>
            obtain ⟨hs0, hs1, -, ho0, ho1⟩ := hinv.emptyOfNone hox
            fin_cases i <;>
              simp [KeState.out, expectedKey, AuthSlot.read, DuplexState.get, hs0, hs1, ho0, ho1]
          | some prev =>
            obtain rfl := eq_of_mem_support_dhResolveExps_some (hinv.expsLt prev hox) (hox ▸ he)
            obtain ⟨hkey, ho⟩ := hinv.keySync e hox i hi
            rw [hkey, ho]
            cases expectedKey F ke.desc e sim.auth i <;> rfl
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only [dhRealKeyStep, KeGroupState.input]
          rw [hout]
          have hsp : ∀ t : AuthSlot,
              (if !(toRealState F κ C e sim ke).1.started i then
                (toRealState F κ C e sim ke).2.set i t
              else (toRealState F κ C e sim ke).2).get (1 - i) = sim.auth.get (1 - i) := fun t => by
            split_ifs
            · rw [DuplexState.get_set_of_ne _ (fin2_peer_ne i), toRealState_get]
              simp [toRealSlot, hpeer]
            · rw [toRealState_get]; simp [toRealSlot, hpeer]
          erw [hsp]; rfl
        · match i, hi with
          | 0, hi => cases hreq : ke.ke.req0 <;> simp [dhRealKeyStep, toRealState, DhState.started,
              DhState.setStarted, KeGroupState.input, KeState.input, KeState.setReq, hi]
          | 1, hi => cases hreq : ke.ke.req1 <;> simp [dhRealKeyStep, toRealState, DhState.started,
              DhState.setStarted, KeGroupState.input, KeState.input, KeState.setReq, hi]
        · match i, hi with
          | 0, hi => cases hreq : ke.ke.req0 <;> simp [dhRealKeyStep, toRealState, toRealSlot,
              DhState.started, DuplexState.get, DuplexState.set, AuthSlot.submit,
              KeGroupState.input, KeState.input, KeState.setReq, KeGroupState.req, hi, hreq]
          | 1, hi => cases hreq : ke.ke.req1 <;> simp [dhRealKeyStep, toRealState, toRealSlot,
              DhState.started, DuplexState.get, DuplexState.set, AuthSlot.submit,
              KeGroupState.input, KeState.input, KeState.setReq, KeGroupState.req, hi, hreq]
  · erw [dhIdealMachine_handle_inr_inl, Machine.closeEval_pure, PMF.pure_bind]
    simp only [dhCorruptedKernel, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
    erw [dhRealMachine_handle_inr_inl, Machine.closeEval_pure]; rfl
  · erw [dhIdealMachine_handle_net_params, Machine.closeEval_pure, PMF.pure_bind]
    simp only [dhCorruptedKernel, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
    erw [dhRealMachine_handle_net_params, Machine.closeEval_pure]; rfl
  · erw [dhIdealMachine_handle_net_duplex, dhCorruptedKernel, PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
    obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    erw [dhRealMachine_handle_net_duplex, Machine.closeEval_pure]
    change
      (let step := DuplexState.routed (fun _ _ => true) C a (toRealState F κ C e sim ke).2
       PMF.pure ((Sum.inr (Sum.inr step.1) : DhRealR F),
         ((toRealState F κ C e sim ke).1, step.2))) =
      (let step := dhIdealDuplexStep F κ C a e sim ke
       (dhCorruptedKernel F κ C step.2).map fun s₁ =>
         ((Sum.inr (Sum.inr step.1) : DhRealR F), s₁))
    dsimp only [dhIdealDuplexStep]
    rw [syncAuth_eq_realAuth hinv he]
    set auth₁ := (toRealState F κ C e sim ke).2
    set d' := (DuplexState.routed (fun _ _ => true) C a auth₁).2
    set ke' := (dhFlushBackdoor F C ke.desc e d').foldl
      (fun st b => (KeGroupState.backdoor F b st).2) ke
    obtain ⟨hdesc', -, hreq0', hreq1'⟩ :
        ke'.desc = ke.desc ∧ ke'.ke.external = ke.ke.external ∧
          ke'.ke.req0 = ke.ke.req0 ∧ ke'.ke.req1 = ke.ke.req1 :=
      foldl_backdoor_preserves (dhFlushBackdoor F C ke.desc e d') ke
    have hres : dhResolveExps F κ ke'.desc (some e) = pure e := by
      rw [hdesc']; exact dhResolveExps_some_eq hl0 hl1
    erw [dhCorruptedKernel, hres, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
    apply congrArg PMF.pure
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [toRealState, hdesc', hreq0', hreq1']
    · obtain ⟨-, hhon, -, -, hsp⟩ := duplexRouted_props C a auth₁ (real_relImp hinv e)
      have hslot : ∀ i : Fin 2,
          d'.get i = toRealSlot F C e { exps := some e, auth := d' } ke' i := by
        intro i
        unfold toRealSlot
        by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte]
        · simp only [hi, ↓reduceIte, hdesc']
          have hreqE : ke'.req i = ke.req i := by fin_cases i <;> [exact hreq0'; exact hreq1']
          rw [hreqE]
          have hm : (d'.get i).msg =
              if ke.req i then some (shareWord F ke.desc (e.get i)) else none := by
            simpa only [auth₁, toRealState_get, toRealSlot, hi, ↓reduceIte] using hhon i hi
          cases hd : d'.get i with
          | mk m r => rw [hd] at hm; exact congrArg (AuthSlot.mk · r) hm
      have hext : ∀ {x y : DuplexState}, x.secParam = y.secParam → x.slot0 = y.slot0 →
          x.slot1 = y.slot1 → x = y := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
      exact hext hsp (hslot 0) (hslot 1)

private theorem dhCorrupted_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (hC : C.Nonempty) (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ)
    (sim : DhSimState) (ke : KeGroupState F) (hinv : CorruptedInv F C sim ke)
    (y : execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) q ×
      (DhSimState × KeGroupState F))
    (hy : y ∈ (Machine.closeEval (((dhIdealMachine F gen κ C).handle q).run (sim, ke))).support) :
    CorruptedInv F C y.2.1 y.2.2 := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, Machine.closeEval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hinv
    · rw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi] at hy
      erw [Machine.closeEval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      cases x with
      | params => exact hinv
      | key =>
        refine {
          external := by fin_cases i <;> exact hinv.external
          emptyOfNone := fun h => by
            obtain ⟨a, b, c, d, f⟩ := hinv.emptyOfNone h
            fin_cases i <;> exact ⟨a, b, c, d, f⟩
          expsLt := fun e he => by fin_cases i <;> exact hinv.expsLt e he
          relImpMsg := hinv.relImpMsg
          honestSlot := fun k hk hm => by
            obtain ⟨hreq, hval⟩ := hinv.honestSlot k hk hm
            refine ⟨ke.req_input_key_of_req i k hreq, fun e he => ?_⟩
            fin_cases i <;> exact hval e he
          keySync := fun e he j hj => by fin_cases i <;> exact hinv.keySync e he j hj }
  · erw [dhIdealMachine_handle_inr_inl, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hinv
  · erw [dhIdealMachine_handle_net_params, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hinv
  · rw [dhIdealMachine_handle_net_duplex] at hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, he, rfl⟩
    obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    dsimp only [dhIdealDuplexStep]
    erw [syncAuth_eq_realAuth hinv he]
    set auth₁ := (toRealState F κ C e sim ke).2
    set auth₂ := (DuplexState.routed (fun _ _ => true) C a auth₁).2
    have hpres := foldl_backdoor_preserves (dhFlushBackdoor F C ke.desc e auth₂) ke
    obtain ⟨hrel2, hhon2, hmono_m, hmono_r, -⟩ := duplexRouted_props C a auth₁ (real_relImp hinv e)
    have hprev : ∀ j : Fin 2, j ∉ C →
        ke.ke.key = expectedKey F ke.desc e auth₁ j ∧
          ke.ke.out j = (expectedKey F ke.desc e auth₁ j).isSome := by
      intro j hj
      have hpeer : 1 - j ∈ C := fin2_peer_mem hC hj
      have hslotE : auth₁.get (1 - j) = sim.auth.get (1 - j) := by
        rw [toRealState_get]; simp [toRealSlot, hpeer]
      simp only [expectedKey, hslotE]
      cases hox : sim.exps with
      | none =>
        obtain ⟨hs0, hs1, hkn, ho0, ho1⟩ := hinv.emptyOfNone hox
        fin_cases j <;>
          simp [hkn, ho0, ho1, KeState.out, DuplexState.get, hs0, hs1, AuthSlot.read]
      | some prev =>
        obtain rfl := eq_of_mem_support_dhResolveExps_some (hinv.expsLt prev hox) (hox ▸ he)
        exact hinv.keySync e hox j hj
    refine {
      external := hpres.2.1.trans hinv.external
      emptyOfNone := fun h => by simp at h
      expsLt := fun e' he' => by
        obtain rfl := Option.some.inj he'
        rw [hpres.1]; exact ⟨hl0, hl1⟩
      relImpMsg := hrel2
      honestSlot := fun i hi hm => by
        have hm1 := hhon2 i hi
        rw [toRealState_get] at hm1
        simp only [toRealSlot, hi, ↓reduceIte] at hm1
        rw [hm1] at hm
        have hreq : ke.req i = true := by
          cases hri : ke.req i <;> simp [hri] at hm; rfl
        refine ⟨?_, fun e' he' => ?_⟩
        · fin_cases i <;>
            simpa only [KeGroupState.req, hpres.2.2.1, hpres.2.2.2] using hreq
        · obtain rfl := Option.some.inj he'
          rw [hpres.1]
          exact hm1.trans (by simp [hreq])
      keySync := fun e' he' j hj => by
        obtain rfl := Option.some.inj he'
        exact flush_keySync hC hinv.external hmono_m hmono_r hprev j hj }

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
  · change ((fauthDuplex fun _ _ => true).init κ C >>= fun d =>
      (dhProtocol F gen κ C).init >>= fun p => pure (p, d)).eval =
      (((fkeGroup F gen).init κ C >>= fun ke =>
        (dhSim F κ C).init >>= fun sim => pure (sim, ke)).eval).bind (dhCorruptedKernel F κ C)
    simp only [fauthDuplex, dhProtocol, fkeGroup, dhSim, hne, ↓reduceIte, dhCorruptedKernel,
      dhResolveExps, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
      PMF.map_bind, PMF.pure_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x0 _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x1 _ => ?_
    apply congrArg PMF.pure
    simp [toRealState, toRealSlot, KeGroupState.req, DuplexState.get]
  · intro (s : DhSimState × KeGroupState F) hs
    change s ∈ ((fkeGroup F gen).init κ C >>= fun ke =>
      (dhSim F κ C).init >>= fun sim => pure (sim, ke)).eval.support at hs
    simp only [fkeGroup, dhSim, hne, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind] at hs
    rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨d, -, hd⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hd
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
