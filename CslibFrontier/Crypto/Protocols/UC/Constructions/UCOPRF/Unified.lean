/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Flagged Execution Model & Ideal Coupling for Hashed-DH (`2HashDH`) UC OPRF

This module defines the shared flagged transition kernel
`OracleComp.withBadFlag (unifiedStep F outBits κ C d k isReal)` over `UnifiedState F d` for all
static corruption sets `C : Finset (Fin 2)` and couples the function-table ideal execution
`idealFnHandler` (`IdealModel.lean`) to its ideal (`isReal = false`) branch:

* `UnifiedState`, `unifiedROStep`, `unifiedStep`, `unifiedUnflagged`: unified state and flagged
  transition kernel parameterizing both real (`isReal = true`) and ideal (`isReal = false`)
  executions. In `unifiedROStep`, `stepBad` triggers exclusively on a fresh honest-server (`0 ∉ C`)
  query `H₂(x, u)` matching `k • H₁(d, x)` when either client `1` is honest (`1 ∉ C`) or all
  server tickets are exhausted (`s.allowed ≤ s.used`).
* `unifiedStep_eq_of_serverCorrupt`: whenever the server is corrupted (`0 ∈ C`), the real and
  ideal unified kernels coincide identically.
* `unified_identicalUntilBad`: for every `C`, `withBadFlag (unifiedStep ... true)` and
  `withBadFlag (unifiedStep ... false)` satisfy `ProbOracleComp.IdenticalUntilBad` up to
  `OracleComp.FlagBad`.
* `eval_idealFn_eq_unified`: for every `C`, `d`, and `k`, `idealFnHandler` has the exact same
  output distribution as `withBadFlag (unifiedStep F outBits κ C d k false)`.

The unified flagged kernel (`unifiedStep`) and ideal coupling (`eval_idealFn_eq_unified`) are
original proof-engineering constructions in the local typed pull model (adapted to the
[BonehShoup2023] Theorem 4.7 game-hopping framework, not results lifted verbatim from a paper).
The real-side coupling (`eval_realFn_eq_unified`), exact corrupted-server equality (`0 ∈ C`,
`eval_exec_oprf_of_serverCorrupt`), and universal until-bad advantage bound
(`advantage_oprf_le_bad`) are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/RealUnified.lean`, while downstream
honest-server Gap-CDH / one-more Gap-DH reductions (`C = ∅`, `C = {1}`) and strict
machine PPT remain tracked in `#8377`, `#5293`, and `#11047`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.UnifiedState`,
  `Cslib.Crypto.Protocols.UC.OPRF.preH1`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedROStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedUnflagged`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep_eq_of_serverCorrupt`
* `Cslib.Crypto.Protocols.UC.OPRF.unified_identicalUntilBad`
* `Cslib.Crypto.Protocols.UC.OPRF.eval_idealFn_eq_unified`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (difference lemma, `IdenticalUntilBad`) and Section 11.6.3, pp. 454–456 (`OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Unified flagged state and transition kernel (`UnifiedState`, `unifiedStep`) -/

/-- Shared function-table state for real (`isReal = true`) and ideal (`isReal = false`) executions
of the Hashed-DH OPRF protocol across all four static corruption sets `C : Finset (Fin 2)`. -/
structure UnifiedState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Ideal OPRF ticket counter (tracks consumed client evaluations when `C = {1}`). -/
  used : ℕ := 0
  /-- Number of blinded requests answered by the honest server (`deliverToServer`). -/
  serverUsed : ℕ := 0
  /-- Pending honest-client session `(input, r_sim)`. -/
  pending : Option (List Bool × (ZMod (F.order d))ˣ) := none
  /-- Pending honest-server outgoing response. -/
  resp : Option (List Bool) := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Trapdoor `H₁(d, x)` unit table (`H₁(d, x) = t • g`). -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₁(d', x)` table for `d' ≠ d`. -/
  h1Other : OPRFROQuery F → Option (List Bool) := fun _ => none
  /-- Direct adversary / corrupted-party `H₂(x, u)` cache. -/
  h2 : List Bool × List Bool → Option ℕ := fun _ => none
  /-- Lazy `foprf` random-function table `(keyTag?, x) ↦ digest`. -/
  table : Option (List Bool) × List Bool → Option ℕ := fun _ => none

/-- Componentwise extensionality for `UnifiedState F d`. -/
theorem UnifiedState.ext {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {s₁ s₂ : UnifiedState F d} (h₁ : s₁.allowed = s₂.allowed) (h₂ : s₁.used = s₂.used)
    (h₃ : s₁.serverUsed = s₂.serverUsed) (h₄ : s₁.pending = s₂.pending)
    (h₅ : s₁.resp = s₂.resp) (h₆ : s₁.ready = s₂.ready) (h₇ : s₁.h1 = s₂.h1)
    (h₈ : s₁.h1Other = s₂.h1Other) (h₉ : s₁.h2 = s₂.h2) (h₁₀ : s₁.table = s₂.table) :
    s₁ = s₂ := by
  cases s₁
  cases s₂
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rfl

/-- Decompose `allowDeliverToClient ... = true` into its three checked guards. -/
theorem allowDeliverToClient_parts {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {resp : Option (List Bool)} {b : List Bool}
    (h : allowDeliverToClient F C d resp b = true) :
    (1 : Fin 2) ∉ C ∧ ((0 : Fin 2) ∉ C → resp = some b) ∧ F.isElem (d, b) = true := by
  simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, fun h0 => by simpa [h0, beq_iff_eq] using h.1.2, h.2⟩

open Classical in
/-- Unified random-oracle transition kernel returning `(reply, (nextState, stepBad))`.
On `isReal = true` vs `isReal = false`, both branches sample identical distributions when `C` has
corrupted server (`0 ∈ C`), and diverge only with `stepBad = true` on a fresh honest-server
(`0 ∉ C`) query `H₂(x, u)` where `u = (k * t) • g` and either `1 ∉ C` or `s.allowed ≤ s.used`. -/
@[expose] noncomputable def unifiedROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool)
    (roQ : OPRFROQuery F) (s : UnifiedState F d) :
    PMF (OPRFROValue × (UnifiedState F d × Bool)) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), ({ s with h1 := h1' }, false))
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, ({ s with h1Other := ho' }, false))
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, (s, false))
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, ({ s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, false))
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          if u == F.encode d ((k * t) • F.generator d) then
            if (1 : Fin 2) ∈ C ∧ s.used < s.allowed then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  used := s.used + 1, h1 := h1', table := tab',
                  h2 := Function.update s.h2 (x, u) (some y) }, false))
            else if isReal then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, true))
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, ({ s with
                  h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, true))
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, ({ s with
                h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, false))
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))

/-- Unified execution transition kernel for `withBadFlag` across all corruption sets `C`. -/
@[expose] noncomputable def unifiedStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      UnifiedState F d → PMF (OPRFExecSpec F q × (UnifiedState F d × Bool))
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, (s, false))
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .allow => PMF.pure (none, ({ s with allowed := s.allowed + 1 }, false))
      | .serverEval inp =>
        (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
          (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
            (some (.value y), ({ s with h1 := h1', table := tab' }, false))
      | .eval _ | .poll => PMF.pure (none, (s, false))
    else match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .eval inp => match s.pending with
        | none =>
          (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
            (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
              (none, ({ s with h1 := h1', pending := some (inp, rSim), ready := none }, false))
        | some _ => PMF.pure (none, (s, false))
      | .poll => PMF.pure (s.ready.map .value, (s, false))
      | .serverEval _ | .allow => PMF.pure (none, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl netQ)), s => match netQ with
    | .readParams => PMF.pure (.inr (.inl (.params d)), (s, false))
    | .readBlinded =>
      PMF.pure (.inr (.inl (.msg (s.pending.map fun p => F.encode d (p.2 • F.generator d)))),
        (s, false))
    | .readResponse => PMF.pure (.inr (.inl (.msg s.resp)), (s, false))
    | .deliverToServer a =>
      if allowDeliverToServer F C d s.serverUsed s.allowed s.resp
          (s.pending.map fun p => F.encode d (p.2 • F.generator d)) a then
        PMF.pure (.inr (.inl .ack), ({ s with
          resp := some (F.smul (d, k.val, a)), serverUsed := s.serverUsed + 1 }, false))
      else PMF.pure (.inr (.inl .ack), (s, false))
    | .deliverToClient b => match s.pending with
      | none => PMF.pure (.inr (.inl .ack), (s, false))
      | some (inp, rSim) =>
        if allowDeliverToClient F C d s.resp b then
          let resp' := if (0 : Fin 2) ∈ C then s.resp else none
          let tag := if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit rSim) b) else none
          (stepTableFn outBits κ (tag, inp) s.table).map fun (y, tab') =>
            (.inr (.inl .ack), ({ s with
              pending := none, resp := resp', ready := some y, table := tab' }, false))
        else PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) =>
        (.inr (.inr (.inl (some v))), sb)
    else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr roQ))), s =>
    (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) => (.inr (.inr (.inr v)), sb)

/-- Flag-forgetting unflagged `StateT` view of `unifiedStep`. -/
@[expose] noncomputable def unifiedUnflagged (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (UnifiedState F d) PMF (OPRFExecSpec F q) :=
  fun q s => (unifiedStep F outBits κ C d k isReal q s).map (Prod.map id Prod.fst)

/-- Whenever the server is corrupted (`0 ∈ C`), the real and ideal unified steps coincide
identically. -/
theorem unifiedStep_eq_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : UnifiedState F d) :
    unifiedStep F outBits κ C d k true q s = unifiedStep F outBits κ C d k false q s := by
  have hro : ∀ roQ, unifiedROStep F outBits κ C d k true roQ s =
      unifiedROStep F outBits κ C d k false roQ s := fun roQ => by
    cases roQ with
    | hashGroup _ _ => rfl
    | hashOut x u =>
      simp only [unifiedROStep]
      cases s.h2 (x, u) with
      | some _ => rfl
      | none => simp only [h0, not_true_eq_false, ↓reduceIte]
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · by_cases hi : i ∈ C <;> simp only [unifiedStep, hi, ↓reduceIte, hro]
  · simp only [unifiedStep, hro]

/-- For every corruption set `C`, the flagged real and ideal unified handlers are identical until
`OracleComp.FlagBad`. -/
theorem unified_identicalUntilBad (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k true))
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)) OracleComp.FlagBad := by
  have hro (roQ s v s') :
      unifiedROStep F outBits κ C d k true roQ s (v, (s', false)) =
        unifiedROStep F outBits κ C d k false roQ s (v, (s', false)) := by
    cases roQ with
    | hashGroup _ _ => rfl
    | hashOut x u =>
      simp only [unifiedROStep]
      cases s.h2 (x, u) with
      | some _ => rfl
      | none =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, not_true_eq_false, ↓reduceIte]
        · simp only [h0, false_and, not_false_eq_true, Bool.false_eq_true, ↓reduceIte,
            PMF.bind_apply]
          refine tsum_congr fun ⟨_, _⟩ => congrArg (_ * ·) ?_
          dsimp only
          split_ifs
          · rfl
          · simp only [PMF.map_apply, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte,
              tsum_zero]
          · rfl
  have hwrap {R : Type} (f : OPRFROValue → R) (roQ a s s') :
      ((unifiedROStep F outBits κ C d k true roQ s).map fun (v, sb) => (f v, sb)) (a, (s', false)) =
        ((unifiedROStep F outBits κ C d k false roQ s).map fun (v, sb) => (f v, sb))
          (a, (s', false)) := by
    simp only [PMF.map_apply]
    refine tsum_congr fun ⟨v, s₁, b₁⟩ => ?_
    split_ifs with heq
    · cases heq
      exact hro roQ s v s'
    · rfl
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨i, roQ⟩ | roQ)))
  · rfl
  · rfl
  · rfl
  · by_cases hi : i ∈ C
    · simpa only [unifiedStep, hi, ↓reduceIte] using
        hwrap (fun v => .inr (.inr (.inl (some v)))) roQ a s s'
    · simp only [unifiedStep, hi, ↓reduceIte]
  · simpa only [unifiedStep] using hwrap (fun v => .inr (.inr (.inr v))) roQ a s s'

/-! ### Lifting `idealFnHandler` to `unifiedUnflagged ... false` for all `C` -/

private structure IdealGhost (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  st : IdealFnState F d := {}
  evalXs : List (List Bool) := []

private noncomputable def idealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (IdealGhost F d) PMF (OPRFExecSpec F q) :=
  fun q g => (idealFnHandler F outBits κ C d k q g.st).map fun (r, st') =>
    let xs' := match q with
      | .inl (i, .serverEval inp) => if i = 0 ∧ i ∉ C then inp :: g.evalXs else g.evalXs
      | .inl (i, .eval inp) =>
        if i = 1 ∧ i ∉ C ∧ g.st.pending.isNone then inp :: g.evalXs else g.evalXs
      | .inr (.inr (.inr (.inr (.hashOut x u)))) =>
        if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone then x :: g.evalXs
        else g.evalXs
      | _ => g.evalXs
    (r, { st := st', evalXs := xs' })

private structure IdealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : IdealFnState F d) : Prop where
  clientCorrupt_pending : (1 : Fin 2) ∈ C → st.pending = none
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) →
    (st.simResp = none → st.used = st.serverUsed) ∧
    ∀ b, st.simResp = some b →
      st.used + 1 = st.serverUsed ∧ st.serverUsed ≤ st.allowed ∧
      st.pending.isSome = true ∧ st.simBlinded.isSome = true
  simBlinded_prop : ∀ sb, st.simBlinded = some sb →
    st.pending.isSome = true ∧ sb.blindedMsg = F.encode d (sb.blind • F.generator d)

private theorem IdealUInv.of_fields {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {st st' : IdealFnState F d} (hinv : IdealUInv F C d st)
    (hp : st'.pending = st.pending) (hr : st'.simResp = st.simResp)
    (hsb : st'.simBlinded = st.simBlinded) (ha : st'.allowed = st.allowed)
    (hsu : st'.serverUsed = st.serverUsed)
    (hu : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C → st'.used = st.used) :
    IdealUInv F C d st' :=
  ⟨fun h => hp.trans (hinv.clientCorrupt_pending h),
   fun h01 => by simpa only [hr, hu h01, hsu, ha, hp, hsb] using hinv.honest_resp h01,
   fun sb h => by simpa only [hp] using hinv.simBlinded_prop sb (hsb ▸ h)⟩

private theorem IdealUInv.simBlinded_eq_none {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {st : IdealFnState F d}
    (hinv : IdealUInv F C d st) (hp : st.pending = none) : st.simBlinded = none := by
  cases hb : st.simBlinded with
  | none => rfl
  | some sb => exact absurd (hinv.simBlinded_prop sb hb).1 (by simp [hp])

/-- Pre-resolve a finite list of `H₁(d, ·)` trapdoor unit queries from `Uniform (ZMod q)ˣ`. -/
noncomputable abbrev preH1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    List (List Bool) → (List Bool → Option (ZMod (F.order d))ˣ) →
      PMF (List Bool → Option (ZMod (F.order d))ˣ) :=
  RandomOracle.answerList fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ

private def syncedPending (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : IdealFnState F d) : Option (List Bool × (ZMod (F.order d))ˣ) :=
  st.pending.bind fun inp => st.simBlinded.map fun sb => (inp, sb.blind)

private def idealToUnified (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : IdealFnState F d)
    (p : Option (List Bool × (ZMod (F.order d))ˣ))
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) : UnifiedState F d where
  allowed := st.allowed
  used := if (1 : Fin 2) ∈ C then st.used else 0
  serverUsed := st.serverUsed
  pending := p
  resp := st.simResp
  ready := st.ready
  h1 := h1'
  h1Other := st.h1Other
  h2 := st.h2
  table := st.table

private noncomputable def pendingDist (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : IdealFnState F d) : PMF (Option (List Bool × (ZMod (F.order d))ˣ)) :=
  match st.pending with
  | none => PMF.pure none
  | some inp => match st.simBlinded with
    | some sb => PMF.pure (some (inp, sb.blind))
    | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim => some (inp, rSim)

private noncomputable def idealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) : PMF (UnifiedState F d) :=
  (pendingDist F d g.st).bind fun p =>
    (preH1 F d g.evalXs g.st.h1).map fun h1' => idealToUnified F C d g.st p h1'

private theorem idealUKernel_sync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) :
    ((idealFnSync F C d g.st).bind fun st₁ => idealUKernel F C d { g with st := st₁ }) =
      idealUKernel F C d g := by
  unfold idealFnSync idealUKernel
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases hp : g.st.pending with
    | none => simp [pendingDist, idealToUnified, hp]
    | some inp =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases hb : g.st.simBlinded with
      | some _ => simp [pendingDist, hp, hb]
      | none =>
        simp only [pendingDist, idealToUnified, hp, hb, sampleUnitElem, ProbComp.eval_uniform,
          pmf_norm]

private theorem idealU_sync_inv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : IdealFnState F d) (hinv : IdealUInv F C d st)
    {st₁ : IdealFnState F d} (hm : st₁ ∈ (idealFnSync F C d st).support) :
    IdealUInv F C d st₁ ∧ (st₁.pending.isSome = true → st₁.simBlinded.isSome = true) ∧
      st₁.h2 = st.h2 := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hm [idealFnSync, h1]
    exact ⟨hinv, fun hp => by simp [hinv.clientCorrupt_pending h1] at hp, rfl⟩
  · cases hp : st.pending with
    | none =>
      supp_cases hm [idealFnSync, h1, hp, Option.isSome_none]
      exact ⟨hinv.of_fields hp.symm rfl (hinv.simBlinded_eq_none hp).symm rfl rfl (fun _ => rfl),
        fun h => by simp at h, rfl⟩
    | some inp =>
      cases hb : st.simBlinded with
      | some _ =>
        supp_cases hm [idealFnSync, h1, hp, hb, Option.isSome_some]
        exact ⟨hinv, fun _ => by simp [hb], rfl⟩
      | none =>
        supp_cases hm [idealFnSync, h1, hp, hb, Option.isSome_some, sampleUnitElem]
        refine ⟨⟨fun h => absurd h h1, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb' =>
            absurd ((hinv.honest_resp h01).2 b hb').2.2.2 (by simp [hb])⟩,
          fun _ h => Option.some.inj h ▸ ⟨by simp, rfl⟩⟩, fun _ => rfl, rfl⟩

private theorem pendingDist_of_synced (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : IdealFnState F d) (hsb : st.pending.isSome = true → st.simBlinded.isSome = true) :
    pendingDist F d st = PMF.pure (syncedPending F d st) := by
  unfold pendingDist syncedPending
  cases hp : st.pending with
  | none => rfl
  | some inp =>
    have := hsb (by simp [hp])
    cases hb : st.simBlinded with
    | none => simp [hb] at this
    | some sb => rfl

private theorem idealUKernel_of_synced (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    idealUKernel F C d g = (preH1 F d g.evalXs g.st.h1).map
      fun h1' => idealToUnified F C d g.st (syncedPending F d g.st) h1' := by
  rw [idealUKernel, pendingDist_of_synced F d g.st hsb, PMF.pure_bind]

private theorem bind_pure_eq_idealUKernel_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) (v : β) :
    (preH1 F d g.evalXs g.st.h1).bind
        (fun h1' => PMF.pure (v, idealToUnified F C d g.st (syncedPending F d g.st) h1')) =
      (idealUKernel F C d g).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

private theorem bind_map_eq_bind_idealUKernel {γ β : Type*} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (μ : PMF γ) (v : γ → β)
    (st : γ → IdealFnState F d) (evalXs : List (List Bool))
    (h1₀ : List Bool → Option (ZMod (F.order d))ˣ) (hh1 : ∀ z, (st z).h1 = h1₀)
    (hsb : ∀ z, (st z).pending.isSome = true → (st z).simBlinded.isSome = true) :
    (preH1 F d evalXs h1₀).bind
        (fun h1' => μ.map fun z =>
          (v z, idealToUnified F C d (st z) (syncedPending F d (st z)) h1')) =
      μ.bind fun z =>
        (idealUKernel F C d { st := st z, evalXs := evalXs }).map fun e' => (v z, e') := by
  conv_rhs =>
    arg 2
    ext z
    rw [idealUKernel_of_synced F C d { st := st z, evalXs := evalXs } (hsb z), hh1 z, PMF.map_comp]
  pmf_swap

private theorem idealU_step_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashGroup d' x) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashGroup d' x) g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · rcases F.encDesc.injective (beq_iff_eq.mp hdd) with rfl
    simp only [Function.comp_def, unifiedROStep, stepH1Fn, hdd, ↓reduceIte, idealFnROStep,
      idealToUnified, pmf_norm, Prod.map, id_eq]
    rw [← PMF.map_bind, RandomOracle.answerList_bind_answer, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨_, h1₁⟩ => by
      rw [idealUKernel_of_synced F C d' { g with st := { g.st with h1 := h1₁ } } hsb]
      simp only [PMF.map_comp, Function.comp_def, idealToUnified, syncedPending])
  · simpa only [Function.comp_def, unifiedROStep, hdd, Bool.false_eq_true, ↓reduceIte,
      idealFnROStep, idealToUnified, syncedPending, pmf_norm, Prod.map, id_eq] using
      bind_map_eq_bind_idealUKernel F C d _ (fun p : List Bool × _ => OPRFROValue.groupElem p.1)
        (fun p => { g.st with h1Other := p.2 }) g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb)

private theorem map_ite_flag {α β γ : Type*} (p : Prop) [Decidable p]
    (μ : PMF α) (f : α → β) (g : α → γ) :
    ((if p then μ.map fun a => (f a, (g a, true)) else μ.map fun a => (f a, (g a, false))).map
      (Prod.map id Prod.fst)) = μ.map fun a => (f a, g a) := by
  split_ifs <;> simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq]

open Classical in
private theorem idealU_step_ro_hashOut_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d {
          st := st'
          evalXs := if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C then x :: g.evalXs else g.evalXs }).map
            fun e' => (v, e') := by
  have hdy (h1₁) := bind_map_eq_bind_idealUKernel F C d (dyadicSample outBits κ).eval
    OPRFROValue.digest
    (fun y => { g.st with h1 := h1₁, h2 := Function.update g.st.h2 (x, u) (some y) })
    g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb)
  have htab (h1₁) (u' : ℕ) (key : Option (List Bool) × List Bool) :=
    bind_map_eq_bind_idealUKernel F C d (stepTableFn outBits κ key g.st.table)
      (fun p => OPRFROValue.digest p.1)
      (fun p => { g.st with
        used := u', h1 := h1₁, table := p.2, h2 := Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb)
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, idealToUnified, h2]
  by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
  · simp only [h01.1, h01.2, not_true_eq_false, not_false_eq_true, false_and, and_self, ↓reduceIte]
    by_cases he : F.isElem (d, u) = true
    · simp only [he, ↓reduceIte, PMF.map_bind, PMF.bind_bind]
      rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨t, h1₁⟩ => ?_)
      simpa only [PMF.map_comp, PMF.bind_map, Function.comp_def, idealToUnified, syncedPending,
        Prod.map, id_eq, h01.2, ↓reduceIte] using
        htab h1₁ g.st.used (some (unblindWord F d (.ofUnit t) u), x)
    · simpa only [he, Bool.false_eq_true, ↓reduceIte, idealFnSampleH2, PMF.map_comp, PMF.bind_map,
        Function.comp_def, idealToUnified, syncedPending, Prod.map, id_eq, h01.2] using hdy g.st.h1
  · by_cases h0 : (0 : Fin 2) ∉ C
    · by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h0, h1, not_true_eq_false, not_false_eq_true, and_false, true_and,
          Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.bind_bind]
        rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨t, h1₁⟩ => ?_)
        rw [PMF.bind_map]
        dsimp only [Function.comp_def]
        split_ifs
        · simpa only [PMF.map_comp, PMF.bind_map, Function.comp_def, idealToUnified, syncedPending,
            Prod.map, id_eq, h1, ↓reduceIte] using htab h1₁ (g.st.used + 1) (none, x)
        all_goals
          simpa only [idealFnSampleH2, PMF.map_comp, PMF.bind_map, Function.comp_def,
            idealToUnified, syncedPending, Prod.map, id_eq, h1, ↓reduceIte] using hdy h1₁
      · simp only [h0, h1, false_and, and_false, not_false_eq_true, and_self,
          Bool.false_eq_true, ↓reduceIte, PMF.map_bind, map_ite_flag]
        rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer]
        have hker (h2') := idealUKernel_of_synced F C d
          { st := { g.st with h2 := h2' }, evalXs := x :: g.evalXs } hsb
        simp only [hker, idealToUnified, idealFnSampleH2, h1, ↓reduceIte,
          RandomOracle.answerList_cons, pmf_norm]
        pmf_swap
    · simpa only [h01, h0, false_and, ↓reduceIte, idealFnSampleH2, PMF.map_comp, PMF.bind_map,
        Function.comp_def, idealToUnified, syncedPending, Prod.map, id_eq] using hdy g.st.h1

private theorem idealU_step_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d {
          st := st'
          evalXs := match roQ with
            | .hashOut x u =>
              if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone then x :: g.evalXs
              else g.evalXs
            | _ => g.evalXs }).map fun e' => (v, e') := by
  cases roQ with
  | hashGroup d' x => exact idealU_step_ro_hashGroup F outBits κ C d d' k x g hsb
  | hashOut x u =>
    cases h2 : g.st.h2 (x, u) with
    | some y =>
      rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
      simp only [Function.comp_def, unifiedROStep, idealFnROStep, idealToUnified, h2,
        Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d g hsb _
    | none =>
      simpa only [h2, Option.isNone_none, and_true] using
        idealU_step_ro_hashOut_none F outBits κ C d k x u g hsb h2

private theorem idealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToClient b)))) e) =
      (idealFnNetStep F outBits κ C d k (.deliverToClient b) g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  cases hp : g.st.pending with
  | none =>
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, idealToUnified,
      syncedPending, hp, hinv.simBlinded_eq_none hp, Option.bind_none, PMF.pure_map, PMF.pure_bind,
      Prod.map, id_eq]
    simpa only [idealToUnified, syncedPending, hp, Option.bind_none] using
      bind_pure_eq_idealUKernel_map F C d g hsb
        ((.inr (.inl .ack) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
  | some inp =>
    cases hb : g.st.simBlinded with
    | none => exact absurd hb (Option.isSome_iff_ne_none.mp (hsb (by simp [hp])))
    | some sb =>
      simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, idealToUnified,
        syncedPending, hp, hb, Option.bind_some, Option.map_some]
      by_cases hallow : allowDeliverToClient F C d g.st.simResp b = true
      · obtain ⟨h1, hresp_of, -⟩ := allowDeliverToClient_parts hallow
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [hallow, h0, h1, ↓reduceIte, PMF.map_comp, PMF.bind_map, idealUKernel,
            idealToUnified, pendingDist, Function.comp_def, Prod.map, id_eq]
          pmf_swap
        · obtain ⟨h1eq, h2le, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 b (hresp_of h0)
          simp only [hallow, h0, h1, show g.st.used < g.st.allowed by omega, ↓reduceIte,
            PMF.map_comp, PMF.bind_map, idealUKernel, idealToUnified, pendingDist,
            Function.comp_def, Prod.map, id_eq]
          pmf_swap
      · simpa only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind,
          Prod.map, id_eq, idealToUnified, syncedPending, hp, hb, Option.bind_some,
          Option.map_some] using bind_pure_eq_idealUKernel_map F C d g hsb
            ((.inr (.inl .ack) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))

private theorem idealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl netQ))) e) =
      (idealFnNetStep F outBits κ C d k netQ g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  have hmap : Option.map
      (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
      (syncedPending F d g.st) = Option.map (·.blindedMsg) g.st.simBlinded := by
    cases hp : g.st.pending with
    | none => simp [syncedPending, hp, hinv.simBlinded_eq_none hp]
    | some _ =>
      cases hb : g.st.simBlinded with
      | none => exact absurd hb (Option.isSome_iff_ne_none.mp (hsb (by simp [hp])))
      | some sb => simp [syncedPending, hp, hb, (hinv.simBlinded_prop sb hb).2]
  cases netQ with
  | deliverToClient b =>
    exact idealU_step_net_deliverClient F outBits κ C d k b g hinv hsb
  | readParams | readResponse | readBlinded =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simpa only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, idealToUnified,
      hmap, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq] using
      bind_pure_eq_idealUKernel_map F C d g hsb _
  | deliverToServer a =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, idealToUnified,
      hmap]
    by_cases hallow : allowDeliverToServer F C d g.st.serverUsed g.st.allowed g.st.simResp
        (Option.map (·.blindedMsg) g.st.simBlinded) a = true
    · simpa only [hallow, ↓reduceIte, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq,
        idealToUnified, syncedPending] using bind_pure_eq_idealUKernel_map F C d
        { g with st := { g.st with
          simResp := some (F.smul (d, k.val, a)), serverUsed := g.st.serverUsed + 1 } } hsb _
    · simpa only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind, Prod.map,
        id_eq, idealToUnified] using bind_pure_eq_idealUKernel_map F C d g hsb _

private theorem idealU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : IdealGhost F d) (hi : (0 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (0, .serverEval inp)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (0, .serverEval inp)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  simp only [idealUKernel, idealToUnified, pendingDist, unifiedUnflagged, unifiedStep,
    idealGhostHandler, idealFnHandler, stepH1Fn, hi, ↓reduceIte, not_false_eq_true, true_and,
    Prod.map, id_eq, pmf_norm]
  pmf_swap with y p
  rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
  simp only [RandomOracle.answerList_cons, PMF.map_bind]
  pmf_swap

private theorem idealU_step_inl_client (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) (hi : (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (1, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (1, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases x with
  | params | serverEval _ | allow =>
    simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi,
      ← PMF.bind_pure_comp, Function.comp_def]
  | poll =>
    simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi, idealUKernel,
      idealToUnified, ← PMF.bind_pure_comp, Function.comp_def]
  | eval inp =>
    cases hp : g.st.pending with
    | some _ =>
      cases hb : g.st.simBlinded <;>
        simp [unifiedUnflagged, unifiedStep, h10, hp, hb, idealGhostHandler, idealFnHandler, hi,
          idealUKernel, idealToUnified, pendingDist, ← PMF.bind_pure_comp, pmf_norm]
    | none =>
      have hsb : g.st.simBlinded = none := hinv.simBlinded_eq_none hp
      simp only [unifiedUnflagged, unifiedStep, h10, hp, hsb, idealGhostHandler, idealFnHandler,
        stepH1Fn, hi, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte,
        idealUKernel, idealToUnified, pendingDist, RandomOracle.answerList_cons, pmf_norm]
      rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
      pmf_swap

private theorem idealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (i, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (i, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · cases x <;>
      simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ | poll =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
      | allow =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi, idealUKernel,
          idealToUnified, pendingDist, ← PMF.bind_pure_comp, Function.comp_def]
      | serverEval inp => exact idealU_step_inl_serverEval F outBits κ C d k inp g hi
    · have h1 : i = 1 := by omega
      subst h1
      exact idealU_step_inl_client F outBits κ C d k x g hinv hi

private theorem idealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false q e) =
      (idealGhostHandler F outBits κ C d k q g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  have hro_wrap (roQ : OPRFROQuery F) (xs' : List (List Bool))
      (wrap : OPRFROValue → RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
      (hxs : ∀ st₁ : IdealFnState F d, st₁.h2 = g.st.h2 →
        (match roQ with
        | .hashOut x u =>
          if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (st₁.h2 (x, u)).isNone then x :: g.evalXs
          else g.evalXs
        | _ => g.evalXs) = xs') :
      (idealUKernel F C d g).bind (fun e =>
          ((unifiedROStep F outBits κ C d k false roQ e).map fun (v, sb) => (wrap v, sb)).map
            (Prod.map id Prod.fst)) =
        (((idealFnSync F C d g.st).bind fun s₁ =>
          (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) => (wrap v, s₂)).map
            fun (r, st') => (r, ({ st := st', evalXs := xs' } : IdealGhost F d))).bind fun y =>
          (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
    rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨_, hsb₁, hh2⟩ := idealU_sync_inv F C d g.st hinv hm₁
    simpa only [hxs st₁ hh2, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map,
      id_eq] using congrArg (PMF.map (Prod.map wrap id))
        (idealU_step_ro F outBits κ C d k roQ { g with st := st₁ } hsb₁)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact idealU_step_inl F outBits κ C d k i x g hinv
  · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, ← PMF.bind_pure_comp,
      Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁, -⟩ := idealU_sync_inv F C d g.st hinv hm₁
    simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using
      idealU_step_net F outBits κ C d k netQ { g with st := st₁ } hinv₁ hsb₁
  · by_cases hi : i ∈ C
    · simpa only [idealGhostHandler, idealFnHandler, hi, ↓reduceIte, unifiedUnflagged,
        unifiedStep] using
        hro_wrap roQ g.evalXs (fun v => .inr (.inr (.inl (some v)))) fun _ _ => by
          cases roQ with
          | hashGroup _ _ => rfl
          | hashOut _ _ =>
            exact ite_eq_right fun ⟨h0, h1, _⟩ => by
              fin_cases i <;> first | exact h0 hi | exact h1 hi
    · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · cases roQ with
    | hashGroup _ _ =>
      simpa only [idealGhostHandler, idealFnHandler, unifiedUnflagged, unifiedStep] using
        hro_wrap _ g.evalXs (fun v => .inr (.inr (.inr v))) fun _ _ => rfl
    | hashOut _ _ =>
      simpa only [idealGhostHandler, idealFnHandler, unifiedUnflagged, unifiedStep] using
        hro_wrap _ _ (fun v => .inr (.inr (.inr v))) fun _ hh2 => by simp only [hh2]

private theorem idealU_keep_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st)
    {v : OPRFROValue} {st' : IdealFnState F d}
    (hro : (v, st') ∈ (idealFnROStep F outBits κ C d k roQ st).support) :
    IdealUInv F C d st' := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hd : (F.encDesc d' == F.encDesc d) = true <;>
      · supp_cases hro [idealFnROStep, hd]
        exact hinv.of_fields rfl rfl rfl rfl rfl (fun _ => rfl)
  | hashOut x u =>
    cases h2 : st.h2 (x, u) with
    | some _ =>
      supp_cases hro [idealFnROStep, h2]
      exact hinv
    | none =>
      simp only [idealFnROStep, h2] at hro
      split_ifs at hro with h01 _ h10 <;>
        · supp_cases hro [idealFnSampleH2]
          all_goals
            exact hinv.of_fields rfl rfl rfl rfl rfl
              (fun h => by first | rfl | exact absurd h10.2 h.2)

private theorem idealU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st)
    {r : OPRFNetR F.Desc} {st' : IdealFnState F d}
    (hnet : (r, st') ∈ (idealFnNetStep F outBits κ C d k (.deliverToClient b) st).support) :
    IdealUInv F C d st' := by
  cases hb : st.simBlinded with
  | none =>
    supp_cases hnet [idealFnNetStep, hb]
    exact hinv
  | some sb =>
    by_cases hallow : allowDeliverToClient F C d st.simResp b = true
    · obtain ⟨h1, hresp_of, -⟩ := allowDeliverToClient_parts hallow
      cases hp : st.pending with
      | none => exact absurd (hinv.simBlinded_prop sb hb).1 (by simp [hp])
      | some inp =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · supp_cases hnet [idealFnNetStep, hb, hallow, hp, h0]
          exact ⟨fun h => absurd h h1, fun h => absurd h0 h.1, nofun⟩
        · obtain ⟨h1eq, h2le, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 b (hresp_of h0)
          supp_cases hnet [idealFnNetStep, hb, hallow, hp, h0, show st.used < st.allowed by omega]
          exact ⟨fun h => absurd h h1, fun _ => ⟨fun _ => h1eq, nofun⟩, nofun⟩
    · supp_cases hnet [idealFnNetStep, hb, hallow]
      exact hinv

private theorem idealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st)
    {r : OPRFNetR F.Desc} {st' : IdealFnState F d}
    (hnet : (r, st') ∈ (idealFnNetStep F outBits κ C d k netQ st).support) :
    IdealUInv F C d st' := by
  cases netQ with
  | readParams | readBlinded | readResponse =>
    supp_cases hnet [idealFnNetStep]
    exact hinv
  | deliverToClient b =>
    exact idealU_keep_net_deliverClient F outBits κ C d k b hinv hnet
  | deliverToServer a =>
    by_cases hallow : allowDeliverToServer F C d st.serverUsed st.allowed st.simResp
        (st.simBlinded.map (·.blindedMsg)) a = true
    · supp_cases hnet [idealFnNetStep, hallow]
      obtain ⟨_, hlt', hauth, -⟩ := allowDeliverToServer_parts hallow
      by_cases h1 : (1 : Fin 2) ∈ C
      · exact ⟨hinv.clientCorrupt_pending, fun h => absurd h1 h.2, hinv.simBlinded_prop⟩
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
          beq_iff_eq] at hauth
        cases hb : st.simBlinded with
        | none => simp [hb] at hauth
        | some sb =>
          exact ⟨hinv.clientCorrupt_pending, fun h01 => ⟨nofun, fun _ hb' =>
            Option.some.inj hb' ▸ ⟨(hinv.honest_resp h01).1 hauth.1 ▸ rfl, hlt',
              (hinv.simBlinded_prop sb hb).1, by simp⟩⟩,
            fun _ hsb' => Option.some.inj hsb' ▸ hinv.simBlinded_prop sb hb⟩
    · supp_cases hnet [idealFnNetStep, hallow]
      exact hinv

private theorem idealU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st) {r : Option (OPRFOutput F.Desc)}
    {st' : IdealFnState F d}
    (hm : (r, st') ∈ (idealFnHandler F outBits κ C d k (.inl (i, x)) st).support) :
    IdealUInv F C d st' := by
  by_cases hi : i ∈ C
  · supp_cases hm [idealFnHandler, hi]
    exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | allow =>
        supp_cases hm [idealFnHandler, hi]
        exact ⟨hinv.clientCorrupt_pending, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb =>
          let ⟨h1, h2, rest⟩ := (hinv.honest_resp h01).2 b hb
          ⟨h1, Nat.le_succ_of_le h2, rest⟩⟩, hinv.simBlinded_prop⟩
      | serverEval _ =>
        supp_cases hm [idealFnHandler, hi]
        exact hinv.of_fields rfl rfl rfl rfl rfl (fun _ => rfl)
      | _ =>
        supp_cases hm [idealFnHandler, hi]
        exact hinv
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | eval _ =>
        cases hp : st.pending with
        | some _ =>
          supp_cases hm [idealFnHandler, hi, h0, hp]
          exact hinv
        | none =>
          supp_cases hm [idealFnHandler, hi, h0, hp]
          exact ⟨fun h => absurd h hi, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb =>
            absurd ((hinv.honest_resp h01).2 b hb).2.2.1 (by simp [hp])⟩,
            fun sb hb => absurd (hinv.simBlinded_prop sb hb).1 (by simp [hp])⟩
      | _ =>
        supp_cases hm [idealFnHandler, hi, h0]
        exact hinv

private theorem idealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (y : OPRFExecSpec F q × IdealGhost F d)
    (hy : y ∈ (idealGhostHandler F outBits κ C d k q g).support) :
    IdealUInv F C d y.2.st := by
  supp_cases hy [idealGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact idealU_keep_inl F outBits κ C d k i x hinv hm
  · supp_cases hm [idealFnHandler]
    exact hinv
  · supp_cases hm [idealFnHandler] with ⟨st₁, hst₁, ⟨_, st₂⟩, hnet, _, rfl⟩
    exact idealU_keep_net F outBits κ C d k netQ (idealU_sync_inv F C d g.st hinv hst₁).1 hnet
  · by_cases hi : i ∈ C
    · supp_cases hm [idealFnHandler, hi] with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, _, rfl⟩
      exact idealU_keep_ro F outBits κ C d k roQ (idealU_sync_inv F C d g.st hinv hst₁).1 hro
    · supp_cases hm [idealFnHandler, hi]
      exact hinv
  · supp_cases hm [idealFnHandler] with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, _, rfl⟩
    exact idealU_keep_ro F outBits κ C d k roQ (idealU_sync_inv F C d g.st hinv hst₁).1 hro

/-- **Universal flagged ideal execution:** for every `C`, `d`, and `k`, `idealFnHandler` has the
exact same output law as `withBadFlag (unifiedStep F outBits κ C d k false)`. -/
theorem eval_idealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (OPRFExecSpec F) α) :
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k) P {}).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
        P ({}, false)).map Prod.fst := by
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (idealFnHandler F outBits κ C d k) (idealGhostHandler F outBits κ C d k)
    (unifiedUnflagged F outBits κ C d k false) (fun g : IdealGhost F d => g.st)
    (idealUKernel F C d) (fun g : IdealGhost F d => IdealUInv F C d g.st) {} {} {} rfl
    ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
    (fun _ _ => PMF.map_map_eq_self _ fun ⟨_, _⟩ => rfl)
    (fun q g hg r g' hy => idealU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => idealU_step F outBits κ C d k q g hg)
    (by simp only [idealUKernel, idealToUnified, pendingDist, preH1, RandomOracle.answerList,
      PMF.pure_bind, PMF.pure_map, ite_self])
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (unifiedStep F outBits κ C d k false) (unifiedUnflagged F outBits κ C d k false)
    (fun _ _ => rfl) P {} false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← hflag]
  rfl

end Cslib.Crypto.Protocols.UC.OPRF

end
