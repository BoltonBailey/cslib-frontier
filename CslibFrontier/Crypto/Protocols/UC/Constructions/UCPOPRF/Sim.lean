/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Protocol
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Candidate Unified Simulator for `3HashSDHI` UC POPRF

This module defines the candidate unified dummy-adversary simulator `poprfSim` for `poprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCPOPRF/Protocol.lean`) against `fpoprf`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/POPRF.lean`) across all four static corruption
sets `C : Finset (Fin 2)` and certifies its constant-polynomial call budget `Polynomial.C 7`
(`poprfSim_polyBounded`).

This is an original simulator construction in the local call-bounded typed pull and programmable
random-oracle UC port model (not a cited result), part of Layer 2 of `#17987`. Exact `C = {0, 1}`
execution equality (`eval_exec_poprf_corruptBoth`), the universal until-bad advantage bound
(`advantage_poprf_le_bad`), and unconditional corrupted-server (`0 ∈ C`) Chaum–Pedersen DLEQ
soundness and obliviousness bounds are developed in the companion modules of `UCPOPRF/`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.POPRFSimCore`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFSimState`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFIdealNetQ`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFIdealNetR`,
  `Cslib.Crypto.Protocols.UC.POPRF.SimProg`: simulator state, routed ideal network ports, and
  simulator oracle computation monad.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfCandidatePK`: classical public-key tag extractor solving
  `pk + H₃(d, info) • g = t • g` from `(H₁(d, x), H₃(d, info), t⁻¹ • H₁(d, x))` for
  corrupted-server `H₂` consistency via `fpoprf.offlineEvalForKey`.
* `Cslib.Crypto.Protocols.UC.POPRF.simQueryStatus`,
  `Cslib.Crypto.Protocols.UC.POPRF.simInitCore`,
  `Cslib.Crypto.Protocols.UC.POPRF.simSyncBlinded`,
  `Cslib.Crypto.Protocols.UC.POPRF.simEnsureH1`,
  `Cslib.Crypto.Protocols.UC.POPRF.simEnsureH3`,
  `Cslib.Crypto.Protocols.UC.POPRF.simEnsureHChal`,
  `Cslib.Crypto.Protocols.UC.POPRF.simSampleH2`,
  `Cslib.Crypto.Protocols.UC.POPRF.simHandleROOther`,
  `Cslib.Crypto.Protocols.UC.POPRF.simHandleRO`,
  `Cslib.Crypto.Protocols.UC.POPRF.simHandleNet`,
  `Cslib.Crypto.Protocols.UC.POPRF.simWithCore`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfSimHandle`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfSim`: candidate unified dummy-adversary simulator
  `poprfSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.poprfCandidatePK_eq_some_iff`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfCandidatePK_eq_some_of_tweak`: exact characterization and
  tweaked-key recovery for `poprfCandidatePK`.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfSim_polyBounded`: constant-polynomial call budget
  `Polynomial.C 7` for `poprfSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols and simulators.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456) and Section 19.5.2 (pp. 777–778): OPRF and Chaum–Pedersen DLEQ.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Candidate unified dummy-adversary simulator `poprfSim` -/

/-- State of `poprfSim` after learning `desc` from `fpoprf`. -/
structure POPRFSimCore (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description learned from `fpoprf.status`. -/
  desc : F.Desc
  /-- Simulated server secret key exponent (used when `0 ∉ C`). -/
  key : ℕ
  /-- Trapdoor cache for `H₁(desc, x)`. -/
  h1Trapdoor : List (List Bool × UnitScalar) := []
  /-- Lazy cache for `H₃(desc, info)`. -/
  h3Cache : List (List Bool × ℕ) := []
  /-- Lazy cache for `H_chal(desc, tweakedPK, b, a, t₁, t₂)`. -/
  hChalCache : List ((List Bool × List Bool × List Bool × List Bool × List Bool) × ℕ) := []
  /-- Shared lazy cache for `H₁`, `H₃`, and `H_chal` on descriptions `d' ≠ desc`. -/
  roOther : List (POPRFROQuery F × POPRFROValue) := []
  /-- Local cache for `H₂(x, info, u)`. -/
  h2Cache : List ((List Bool × List Bool × List Bool) × ℕ) := []
  /-- Simulated `(info, r_sim, r_sim • g)` for a pending honest client. -/
  simBlinded : Option (List Bool × UnitScalar × List Bool) := none
  /-- Simulated honest server outgoing response `(info, b, π)`. -/
  simResp : Option POPRFServerResp := none
  /-- Log of blinded requests answered by the simulated honest server. -/
  simUsedLog : List (List Bool) := []

/-- Full state of `poprfSim`. -/
structure POPRFSimState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Initialized simulator core once `fpoprf.status` has been queried. -/
  core : Option (POPRFSimCore F) := none

/-- Routed network query type of `fpoprf` seen by `poprfSim`. -/
abbrev POPRFIdealNetQ : Type := RoutedNetQ 2 POPRFInput POPRFBackQ

/-- Routed network reply type of `fpoprf` seen by `poprfSim`. -/
abbrev POPRFIdealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (POPRFOutput F.Desc) (POPRFBackR F.Desc)

/-- Programs inside `poprfSim` querying `fpoprf`'s routed network port. -/
abbrev SimProg (F : DecodablePrimeOrderGroupFamily) (α : Type) : Type :=
  ProbOracleComp (netSpec POPRFIdealNetQ (POPRFIdealNetR F)) α

/-- Given trapdoor `H₁(d, x) = h₁ • g`, `m = H₃(d, info)`, and a valid non-identity word `u`,
extract the unique group element `pk` such that `u = (t⁻¹ * h₁) • g` where
`t • g = pk + m • g` (`t ≠ 0`), enabling consistent pre-registration `offlineEvalForKey`
queries under `0 ∈ C ∧ 1 ∉ C`. -/
@[expose] noncomputable def poprfCandidatePK (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) (m : ℕ) (u : List Bool) : Option (List Bool) :=
  if F.isElem (d, u) && (u != F.encode d 0) then
    match F.decode d (unblindWord F d sc u) with
    | none => none
    | some v =>
      let α := (Equiv.ofBijective _ (F.smul_generator_bijective d)).symm v
      if α == 0 then none
      else some (F.encode d ((α⁻¹ - (m : ZMod (F.order d))) • F.generator d))
  else none

/-- Exact characterization of `poprfCandidatePK F d (.ofUnit h₁) m u = some pk`. -/
theorem poprfCandidatePK_eq_some_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (h₁ : (ZMod (F.order d))ˣ) (m : ℕ) (u pk : List Bool) :
    poprfCandidatePK F d (.ofUnit h₁) m u = some pk ↔
      ∃ t : (ZMod (F.order d))ˣ,
        u = F.encode d (((t⁻¹ * h₁ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d) ∧
        pk = F.encode d (((t : ZMod (F.order d)) - (m : ZMod (F.order d))) • F.generator d) := by
  let e : ZMod (F.order d) ≃ F.Carrier d :=
    Equiv.ofBijective _ (F.smul_generator_bijective d)
  constructor
  · intro h
    unfold poprfCandidatePK at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    obtain ⟨U, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hcond.1
    rw [unblindWord_ofUnit_encode, F.decode_encode] at h
    dsimp only at h
    split_ifs at h with hzero
    rw [Option.some.injEq] at h
    simp only [beq_iff_eq] at hzero
    set α := e.symm (h₁⁻¹ • U)
    have hα : α • F.generator d = h₁⁻¹ • U := e.apply_symm_apply _
    let αu : (ZMod (F.order d))ˣ := Units.mk0 α hzero
    refine ⟨αu⁻¹, ?_, ?_⟩
    · have hUeq :
          ((((αu⁻¹)⁻¹ * h₁ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d) = U := by
        rw [inv_inv, Units.val_mul, mul_comm, ← smul_smul, ← Units.smul_def]
        change h₁ • (α • F.generator d) = U
        rw [hα, smul_inv_smul]
      exact congrArg (F.encode d) hUeq.symm
    · rw [Units.val_inv_eq_inv_val]
      exact h.symm
  · rintro ⟨t, rfl, rfl⟩
    have hnz : F.encode d (((t⁻¹ * h₁ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) •
        F.generator d) ≠ F.encode d 0 := by
      intro h0
      have h1 : (((t⁻¹ * h₁ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d) =
          (0 : ZMod (F.order d)) • F.generator d := by
        rw [zero_smul]
        exact F.encode_injective d h0
      exact (t⁻¹ * h₁).ne_zero (F.smul_generator_injective d h1)
    unfold poprfCandidatePK
    have hunb : unblindWord F d (.ofUnit h₁)
        (F.encode d (((t⁻¹ * h₁ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d)) =
        F.encode d ((t⁻¹ : (ZMod (F.order d))ˣ) • F.generator d) := by
      rw [unblindWord_ofUnit_encode, ← Units.smul_def, ← mul_smul, mul_comm t⁻¹ h₁,
        ← mul_assoc, inv_mul_cancel, one_mul]
    have hsymm : (Equiv.ofBijective _ (F.smul_generator_bijective d)).symm
        ((t⁻¹ : (ZMod (F.order d))ˣ) • F.generator d) =
        ((t⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) := by
      rw [Units.smul_def]
      exact (Equiv.ofBijective _ (F.smul_generator_bijective d)).symm_apply_apply _
    simp only [F.isElem_encode, bne_iff_ne.mpr hnz, Bool.and_self, ↓reduceIte, hunb,
      F.decode_encode, hsymm, Units.val_inv_eq_inv_val, beq_iff_eq, inv_eq_zero, Units.ne_zero,
      inv_inv]

/-- Recover `poprfCandidatePK = some pk` whenever `pk` is a valid group word whose tweaked key
`tweakPKWord F d pk m` equals `t • g` (`t` a unit) and `u = (t⁻¹ * h₁) • g`. -/
theorem poprfCandidatePK_eq_some_of_tweak (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (h₁ t : (ZMod (F.order d))ˣ) (m : ℕ) {pk u : List Bool}
    (hpkElem : F.isElem (d, pk) = true)
    (htw : tweakPKWord F d pk m = F.encode d ((t : ZMod (F.order d)) • F.generator d))
    (hu : u = F.encode d (((t⁻¹ * h₁ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) •
      F.generator d)) :
    poprfCandidatePK F d (.ofUnit h₁) m u = some pk := by
  obtain ⟨PK, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hpkElem
  dsimp only [tweakPKWord] at htw
  rw [F.smul_encode, F.add_encode] at htw
  have hsum : PK + (m : ZMod (F.order d)) • F.generator d =
      (t : ZMod (F.order d)) • F.generator d := F.encode_injective d htw
  have hPK : PK = ((t : ZMod (F.order d)) - (m : ZMod (F.order d))) • F.generator d := by
    rw [sub_smul, eq_sub_iff_add_eq]
    exact hsum
  exact (poprfCandidatePK_eq_some_iff F d h₁ m u (F.encode d PK)).mpr
    ⟨t, hu, congrArg (F.encode d) hPK⟩

/-- Query `fpoprf.status`. -/
@[expose] def simQueryStatus (F : DecodablePrimeOrderGroupFamily) :
    SimProg F (Option (POPRFStatus F.Desc)) := do
  match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr .status) with
  | .inr (.status st) => return some st
  | _ => return none

/-- Ensure `POPRFSimCore` is initialized from `st.param`. -/
@[expose] noncomputable def simInitCore (F : DecodablePrimeOrderGroupFamily)
    (st : POPRFStatus F.Desc) (s : POPRFSimState F) : SimProg F (POPRFSimCore F) :=
  match s.core with
  | some c => pure c
  | none => do
    let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order st.param)))
    return { desc := st.param, key := k.val }

/-- Synchronize `simBlinded` with `st.pendingInfo` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (c : POPRFSimCore F) :
    SimProg F (POPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else match st.pendingInfo with
    | some info =>
      match c.simBlinded with
      | some _ => pure c
      | none => do
        let (r, w) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
        return { c with simBlinded := some (info, UnitScalar.ofUnit r, w) }
    | none => pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)`. -/
@[expose] noncomputable def simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : POPRFSimCore F) : SimProg F (UnitScalar × POPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let (t, _) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
    let sc := UnitScalar.ofUnit t
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Look up or lazily sample `H₃(c.desc, info)` in `{0, ..., F.order c.desc - 1}`. -/
@[expose] noncomputable def simEnsureH3 (F : DecodablePrimeOrderGroupFamily)
    (info : List Bool) (c : POPRFSimCore F) : SimProg F (ℕ × POPRFSimCore F) :=
  match c.h3Cache.lookup info with
  | some m => pure (m, c)
  | none => do
    let m ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
    return (m.val, { c with h3Cache := (info, m.val) :: c.h3Cache })

/-- Look up or lazily sample `H_chal(c.desc, tweakedPK, b, a, t₁, t₂)` in
`{0, ..., F.order c.desc - 1}`. -/
@[expose] noncomputable def simEnsureHChal (F : DecodablePrimeOrderGroupFamily)
    (key : List Bool × List Bool × List Bool × List Bool × List Bool) (c : POPRFSimCore F) :
    SimProg F (ℕ × POPRFSimCore F) :=
  match c.hChalCache.lookup key with
  | some ch => pure (ch, c)
  | none => do
    let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
    return (ch.val, { c with hChalCache := (key, ch.val) :: c.hChalCache })

/-- Sample a fresh `outBits κ`-bit `H₂` digest and prepend it to `c.h2Cache`. -/
@[expose] noncomputable def simSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (x info u : List Bool) (c : POPRFSimCore F) :
    SimProg F (POPRFROValue × POPRFSimCore F) := do
  let y ← ProbOracleComp.sample (dyadicSample outBits κ)
  return (.digest y, { c with h2Cache := ((x, info, u), y) :: c.h2Cache })

/-- Lazily sample a `poprfRO` query on a non-session description `d' ≠ c.desc` via `c.roOther`. -/
@[expose] noncomputable def simHandleROOther (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (q : POPRFROQuery F) (c : POPRFSimCore F) :
    SimProg F (POPRFROValue × POPRFSimCore F) :=
  match c.roOther.lookup q with
  | some v => pure (v, c)
  | none => do
    let v ← ProbOracleComp.sample (poprfROSample F outBits κ q)
    return (v, { c with roOther := (q, v) :: c.roOther })

/-- Simulate one `poprfRO` query inside `poprfSim`. -/
noncomputable def simHandleRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : POPRFROQuery F) (c : POPRFSimCore F) :
    SimProg F (POPRFROValue × POPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← simEnsureH1 F x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else simHandleROOther F outBits κ (.hashGroup d x) c
  | .hashInfo d info =>
    if F.encDesc d == F.encDesc c.desc then do
      let (m, c₁) ← simEnsureH3 F info c
      return (.scalar m, c₁)
    else simHandleROOther F outBits κ (.hashInfo d info) c
  | .hashChal d y b a t1 t2 =>
    if F.encDesc d == F.encDesc c.desc then do
      let (ch, c₁) ← simEnsureHChal F (y, b, a, t1, t2) c
      return (.scalar ch, c₁)
    else simHandleROOther F outBits κ (.hashChal d y b a t1 t2) c
  | .hashOut x info u =>
    match c.h2Cache.lookup (x, info, u) with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (c.desc, u) && (u != F.encode c.desc 0) then do
          let (sc, c₁) ← simEnsureH1 F x c
          let (m, c₂) ← simEnsureH3 F info c₁
          match poprfCandidatePK F c.desc sc m u with
          | some pk =>
            match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
                (.inr (.offlineEvalForKey pk info x)) with
            | .inr (.evalResult (some y)) =>
              return (.digest y, { c₂ with h2Cache := ((x, info, u), y) :: c₂.h2Cache })
            | _ => simSampleH2 F outBits κ x info u c₂
          | none => simSampleH2 F outBits κ x info u c₂
        else simSampleH2 F outBits κ x info u c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← simEnsureH1 F x c
        let (m, c₂) ← simEnsureH3 F info c₁
        let t : ZMod (F.order c.desc) :=
          (c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))
        if t != 0 then
          let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
          if u == F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, h) then
            match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
                (.inl (1, .eval info x)) with
            | .inl (some (.value y)) =>
              return (.digest y, { c₂ with h2Cache := ((x, info, u), y) :: c₂.h2Cache })
            | _ => simSampleH2 F outBits κ x info u c₂
          else simSampleH2 F outBits κ x info u c₂
        else simSampleH2 F outBits κ x info u c₂
      else simSampleH2 F outBits κ x info u c

/-- Simulate one `poprfHybrid` network query against `fpoprf`. -/
@[expose] noncomputable def simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (netQ : POPRFNetQ) (c : POPRFSimCore F) :
    SimProg F (POPRFNetR F.Desc × POPRFSimCore F) :=
  match netQ with
  | .readParams => pure (.params c.desc, c)
  | .readPK => pure (.pubKey st.committedKey, c)
  | .publishPK =>
    if decide ((0 : Fin 2) ∉ C) && st.committedKey.isNone then do
      let pk := F.encode c.desc ((c.key : ZMod (F.order c.desc)) • F.generator c.desc)
      let _ ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr (.registerKey pk))
      return (.ack, c)
    else pure (.ack, c)
  | .registerPK pk =>
    if decide ((0 : Fin 2) ∈ C) && st.committedKey.isNone &&
        F.isElem (c.desc, pk) && (pk != F.encode c.desc 0) then do
      let _ ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr (.registerKey pk))
      return (.ack, c)
    else pure (.ack, c)
  | .readBlinded =>
    pure (.blinded (c.simBlinded.map fun (info, _, blindedMsg) =>
      { info := info, blindedMsg := blindedMsg }), c)
  | .readResponse => pure (.resp c.simResp, c)
  | .deliverToServer info a =>
    if allowDeliverToServer F C c.desc st.committedKey c.simUsedLog st.allowedLog c.simResp
        (c.simBlinded.map fun (info, _, blindedMsg) =>
          { info := info, blindedMsg := blindedMsg }) info a then do
      let (m, c₁) ← simEnsureH3 F info c
      let t : ZMod (F.order c.desc) :=
        (c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))
      if t == 0 then pure (.ack, c₁)
      else
        let b := F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, a)
        let tweakedPK := F.encode c.desc (t • F.generator c.desc)
        let w ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
        let t1 := F.encode c.desc (w • F.generator c.desc)
        let t2 := F.smul (c.desc, w.val, b)
        let (cChal, c₂) ← simEnsureHChal F (tweakedPK, b, a, t1, t2) c₁
        let cMod : ZMod (F.order c.desc) := (cChal : ZMod (F.order c.desc))
        let sResp : ZMod (F.order c.desc) := w - cMod * t
        let π : DLEQProof := { challenge := cMod.val, response := sResp.val }
        return (.ack, { c₂ with
          simResp := some { info := info, evalElem := b, proof := π }
          simUsedLog := info :: c₂.simUsedLog })
    else pure (.ack, c)
  | .deliverToClient b π => match c.simBlinded with
    | some (info, _, aSim) =>
      if allowDeliverToClient F C c.desc st.committedKey c.simResp info b π then
        match st.committedKey with
        | none => pure (.ack, c)
        | some pk => do
          let (m, c₁) ← simEnsureH3 F info c
          let tweakedPK := tweakPKWord F c.desc pk m
          if tweakedPK == F.encode c.desc 0 then pure (.ack, c₁)
          else
            let t1 := dleqRecomputeT1 F c.desc tweakedPK π
            let t2 := dleqRecomputeT2 F c.desc b aSim π
            let (cChal, c₂) ← simEnsureHChal F (tweakedPK, b, aSim, t1, t2) c₁
            if cChal == π.challenge then do
              let _ ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr .deliver)
              let resp' := if (0 : Fin 2) ∈ C then c₂.simResp else none
              return (.ack, { c₂ with simResp := resp', simBlinded := none })
            else pure (.ack, c₂)
      else pure (.ack, c)
    | none => pure (.ack, c)

/-- Query `fpoprf.status`, initialize/synchronize `POPRFSimCore`, and execute `k st c₁`. The
`fallback` return is unreachable against `fpoprf`, whose `status` query always returns
`.status _`. -/
noncomputable def simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F))
    (s : POPRFSimState F) : SimProg F (α × POPRFSimState F) := do
  let some st ← simQueryStatus F | return (fallback, s)
  let c₀ ← simInitCore F st s
  let c₁ ← simSyncBlinded F C st c₀
  let (r, c₂) ← k st c₁
  return (r, { s with core := some c₂ })

/-- Explicit transition handler of `poprfSim` on `POPRFSimState F`. -/
@[expose] noncomputable def poprfSimHandle (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) (s : POPRFSimState F) :
    SimProg F (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F) × POPRFSimState F) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl netQ) =>
    simWithCore F C (.inr (.inl .ack)) (fun st c => do
      let (r, c') ← simHandleNet F C st netQ c
      return (.inr (.inl r), c')) s
  | .inr (.inr (.inl (i, roQ))) =>
    if i ∈ C then
      simWithCore F C (.inr (.inr (.inl none))) (fun _ c => do
        let (v, c') ← simHandleRO F outBits s.secParam C roQ c
        return (.inr (.inr (.inl (some v))), c')) s
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr roQ)) =>
    simWithCore F C (.inr (.inr (.inr (.digest 0)))) (fun _ c => do
      let (v, c') ← simHandleRO F outBits s.secParam C roQ c
      return (.inr (.inr (.inr v)), c')) s

/-- Candidate unified dummy-adversary simulator `poprfSim F outBits` for `poprfReal` against
`fpoprf` across all static corruption sets `C : Finset (Fin 2)` (emulation bounds developed in the
companion modules of `UCPOPRF/`, with the honest-server `OM-Gap-SDHI` reduction tracked in
`#17987`). -/
@[expose] noncomputable def poprfSim (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) POPRFBackQ (POPRFBackR F.Desc)
      (RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
      (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)) := fun κ C => {
  State := POPRFSimState F
  init := pure { secParam := κ }
  handle q s := poprfSimHandle F outBits C q s }

/-! ### Simulator handler equations -/

/-- Unfolding equation for `simHandleRO` on a `hashGroup` query. -/
theorem simHandleRO_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (x : List Bool) (c : POPRFSimCore F) :
    simHandleRO F outBits κ C (.hashGroup d x) c =
      if F.encDesc d == F.encDesc c.desc then do
        let (sc, c₁) ← simEnsureH1 F x c
        return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
      else simHandleROOther F outBits κ (.hashGroup d x) c := by
  simp only [simHandleRO]

/-- Unfolding equation for `simHandleRO` on a `hashInfo` query. -/
theorem simHandleRO_hashInfo (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (info : List Bool) (c : POPRFSimCore F) :
    simHandleRO F outBits κ C (.hashInfo d info) c =
      if F.encDesc d == F.encDesc c.desc then do
        let (m, c₁) ← simEnsureH3 F info c
        return (.scalar m, c₁)
      else simHandleROOther F outBits κ (.hashInfo d info) c := by
  simp only [simHandleRO]

/-- Unfolding equation for `simHandleRO` on a `hashChal` query. -/
theorem simHandleRO_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (y b a t1 t2 : List Bool) (c : POPRFSimCore F) :
    simHandleRO F outBits κ C (.hashChal d y b a t1 t2) c =
      if F.encDesc d == F.encDesc c.desc then do
        let (ch, c₁) ← simEnsureHChal F (y, b, a, t1, t2) c
        return (.scalar ch, c₁)
      else simHandleROOther F outBits κ (.hashChal d y b a t1 t2) c := by
  simp only [simHandleRO]

/-- `simHandleRO` returns a cached `H₂` digest without touching `fpoprf`. -/
theorem simHandleRO_hashOut_of_some (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {x info u : List Bool} {y : ℕ} {c : POPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, info, u) = some y) :
    simHandleRO F outBits κ C (.hashOut x info u) c = pure (.digest y, c) := by
  simp only [simHandleRO, hlk]

/-- `simHandleRO` on `H₂(x, info, u)` under corrupted server (`0 ∈ C ∧ 1 ∉ C`) and valid nonzero
`u` extracts the candidate key tag via `poprfCandidatePK` and queries `fpoprf.offlineEvalForKey`. -/
theorem simHandleRO_hashOut_corruptServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    {x info u : List Bool} {c : POPRFSimCore F} (hlk : c.h2Cache.lookup (x, info, u) = none)
    (hu : F.isElem (c.desc, u) = true) (hunz : u ≠ F.encode c.desc 0) :
    simHandleRO F outBits κ C (.hashOut x info u) c = (do
      let (sc, c₁) ← simEnsureH1 F x c
      let (m, c₂) ← simEnsureH3 F info c₁
      match poprfCandidatePK F c.desc sc m u with
      | some pk =>
        match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
            (.inr (.offlineEvalForKey pk info x)) with
        | .inr (.evalResult (some y)) =>
          return (.digest y, { c₂ with h2Cache := ((x, info, u), y) :: c₂.h2Cache })
        | _ => simSampleH2 F outBits κ x info u c₂
      | none => simSampleH2 F outBits κ x info u c₂) := by
  simp only [simHandleRO, hlk, hC.1, hC.2, not_false_eq_true, and_self, ↓reduceIte, hu,
    bne_iff_ne.mpr hunz, Bool.and_self]
  rfl

/-- `simHandleRO` on `H₂(x, info, u)` under corrupted server (`0 ∈ C ∧ 1 ∉ C`) and invalid or
identity `u` lazily samples a fresh `outBits κ`-bit digest. -/
theorem simHandleRO_hashOut_corruptServer_invalid (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    {x info u : List Bool} {c : POPRFSimCore F} (hlk : c.h2Cache.lookup (x, info, u) = none)
    (hu : (F.isElem (c.desc, u) && (u != F.encode c.desc 0)) = false) :
    simHandleRO F outBits κ C (.hashOut x info u) c = simSampleH2 F outBits κ x info u c := by
  simp only [simHandleRO, hlk, hC.1, hC.2, not_false_eq_true, and_self, ↓reduceIte, hu,
    Bool.false_eq_true]

/-- `simHandleRO` on `H₂(x, info, u)` under corrupted client (`0 ∉ C ∧ 1 ∈ C`) forwards an `eval`
query for `(info, x)` when `t = c.key + m ≠ 0` and `u = t⁻¹ • H₁(c.desc, x)` and lazily samples a
fallback digest otherwise. -/
theorem simHandleRO_hashOut_corruptClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C)
    {x info u : List Bool} {c : POPRFSimCore F} (hlk : c.h2Cache.lookup (x, info, u) = none) :
    simHandleRO F outBits κ C (.hashOut x info u) c = (do
      let (sc, c₁) ← simEnsureH1 F x c
      let (m, c₂) ← simEnsureH3 F info c₁
      let t : ZMod (F.order c.desc) :=
        (c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))
      if t != 0 then
        let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
        if u == F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, h) then
          match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
              (.inl (1, .eval info x)) with
          | .inl (some (.value y)) =>
            return (.digest y, { c₂ with h2Cache := ((x, info, u), y) :: c₂.h2Cache })
          | _ => simSampleH2 F outBits κ x info u c₂
        else simSampleH2 F outBits κ x info u c₂
      else simSampleH2 F outBits κ x info u c₂) := by
  simp only [simHandleRO, hlk, hC.1, hC.2, not_true_eq_false, not_false_eq_true, and_self,
    ↓reduceIte]
  rfl

/-- `simHandleRO` on an uncached `H₂(x, info, u)` when server and client share corruption status
(`C = ∅` or `C = {0, 1}`) lazily samples a fresh `outBits κ`-bit digest. -/
theorem simHandleRO_hashOut_fresh (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C))
    (h10 : ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C))
    {x info u : List Bool} {c : POPRFSimCore F} (hlk : c.h2Cache.lookup (x, info, u) = none) :
    simHandleRO F outBits κ C (.hashOut x info u) c = simSampleH2 F outBits κ x info u c := by
  simp only [simHandleRO, hlk, h01, h10, ↓reduceIte]

/-- When party `1` is corrupted (`1 ∈ C`), `simWithCore` skips blinded-message synchronization and
passes `simInitCore` directly to `k`. -/
theorem simWithCore_of_mem_client {α : Type} (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∈ C) (fallback : α)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F))
    (s : POPRFSimState F) :
    simWithCore F C fallback k s = do
      let some st ← simQueryStatus F | return (fallback, s)
      let c₀ ← simInitCore F st s
      let (r, c₂) ← k st c₀
      return (r, { s with core := some c₂ }) := by
  unfold simWithCore
  congr 1
  funext opt
  cases opt with
  | none => rfl
  | some st => simp only [simSyncBlinded, hC, ↓reduceIte, pure_bind]

/-- When party `1` is honest (`1 ∉ C`), `simWithCore` synchronizes `simBlinded` with
`st.pendingInfo` via `sampleUnitElem` before calling `k`. -/
theorem simWithCore_of_not_mem_client {α : Type} (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∉ C) (fallback : α)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F))
    (s : POPRFSimState F) :
    simWithCore F C fallback k s = do
      let some st ← simQueryStatus F | return (fallback, s)
      let c₀ ← simInitCore F st s
      let c₁ : POPRFSimCore F ←
        match st.pendingInfo with
        | some info =>
          match c₀.simBlinded with
          | some _ => pure c₀
          | none => (do
            let (r, w) ← ProbOracleComp.sample (sampleUnitElem F c₀.desc)
            return { c₀ with simBlinded := some (info, UnitScalar.ofUnit r, w) } :
              SimProg F (POPRFSimCore F))
        | none => pure { c₀ with simBlinded := none }
      let (r, c₂) ← k st c₁
      return (r, { s with core := some c₂ }) := by
  unfold simWithCore
  congr 1
  funext opt
  cases opt with
  | none => rfl
  | some st =>
    simp only [simSyncBlinded, hC, ↓reduceIte]
    congr 1
    funext c₀
    cases st.pendingInfo with
    | none => rfl
    | some _ => cases c₀.simBlinded <;> rfl

/-! ### Simulator call budget -/

private theorem simEnsureH1_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : POPRFSimCore F) : OracleComp.IsQueryBounded (simEnsureH1 F x c) 1 := by
  unfold simEnsureH1
  cases c.h1Trapdoor.lookup x with
  | some _ => exact .pure _ 1
  | none => exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure

private theorem simEnsureH3_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (info : List Bool) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simEnsureH3 F info c) 1 := by
  unfold simEnsureH3
  cases c.h3Cache.lookup info with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample
      (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind_pure

private theorem simEnsureHChal_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (key : List Bool × List Bool × List Bool × List Bool × List Bool) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simEnsureHChal F key c) 1 := by
  unfold simEnsureHChal
  cases c.hChalCache.lookup key with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample
      (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind_pure

private theorem simSampleH2_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (x info u : List Bool) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simSampleH2 F outBits κ x info u c) 1 :=
  (Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind_pure

private theorem simHandleROOther_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (q : POPRFROQuery F) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleROOther F outBits κ q c) 1 := by
  unfold simHandleROOther
  cases c.roOther.lookup q with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample (poprfROSample_isQueryBounded F outBits κ q)).bind_pure

private theorem simHandleRO_hashOut_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (x info u : List Bool) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleRO F outBits κ C (.hashOut x info u) c) 4 := by
  dsimp only [simHandleRO]
  cases c.h2Cache.lookup (x, info, u) with
  | some _ => exact .pure _ 4
  | none =>
    dsimp only
    split_ifs
    · refine ((simEnsureH1_isQueryBounded F x c).bind (m := 3) fun (_, c₁) =>
        ((simEnsureH3_isQueryBounded F info c₁).bind (m := 2) fun (_, c₂) => ?_).mono
          (by omega)).mono (by omega)
      cases poprfCandidatePK F c.desc _ _ u with
      | none => exact (simSampleH2_isQueryBounded F outBits κ x info u c₂).mono (by omega)
      | some pk =>
        exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
          rcases r with _ | back
          · exact simSampleH2_isQueryBounded F outBits κ x info u c₂
          · cases back with
            | status _ => exact simSampleH2_isQueryBounded F outBits κ x info u c₂
            | evalResult val => cases val with
              | none => exact simSampleH2_isQueryBounded F outBits κ x info u c₂
              | some _ => exact .pure _ 1).mono (by omega)
    · exact (simSampleH2_isQueryBounded F outBits κ x info u c).mono (by omega)
    · refine ((simEnsureH1_isQueryBounded F x c).bind (m := 3) fun (_, c₁) =>
        ((simEnsureH3_isQueryBounded F info c₁).bind (m := 2) fun (_, c₂) => ?_).mono
          (by omega)).mono (by omega)
      dsimp only
      split_ifs
      · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
          rcases r with opt | _
          · cases opt with
            | none => exact simSampleH2_isQueryBounded F outBits κ x info u c₂
            | some v => cases v with
              | params _ | publicKey _ => exact simSampleH2_isQueryBounded F outBits κ x info u c₂
              | value _ => exact .pure _ 1
          · exact simSampleH2_isQueryBounded F outBits κ x info u c₂).mono (by omega)
      · exact (simSampleH2_isQueryBounded F outBits κ x info u c₂).mono (by omega)
      · exact (simSampleH2_isQueryBounded F outBits κ x info u c₂).mono (by omega)
    · exact (simSampleH2_isQueryBounded F outBits κ x info u c).mono (by omega)

private theorem simHandleRO_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : POPRFROQuery F) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleRO F outBits κ C q c) 4 := by
  cases q with
  | hashGroup d x =>
    dsimp only [simHandleRO]
    split_ifs
    · exact (simEnsureH1_isQueryBounded F x c).bind_pure.mono (by omega)
    · exact (simHandleROOther_isQueryBounded F outBits κ (.hashGroup d x) c).mono (by omega)
  | hashInfo d info =>
    dsimp only [simHandleRO]
    split_ifs
    · exact (simEnsureH3_isQueryBounded F info c).bind_pure.mono (by omega)
    · exact (simHandleROOther_isQueryBounded F outBits κ (.hashInfo d info) c).mono (by omega)
  | hashChal d y b a t1 t2 =>
    dsimp only [simHandleRO]
    split_ifs
    · exact (simEnsureHChal_isQueryBounded F (y, b, a, t1, t2) c).bind_pure.mono (by omega)
    · exact (simHandleROOther_isQueryBounded F outBits κ (.hashChal d y b a t1 t2) c).mono
        (by omega)
  | hashOut x info u => exact simHandleRO_hashOut_isQueryBounded F outBits κ C x info u c

private theorem simHandleNet_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (netQ : POPRFNetQ) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleNet F C st netQ c) 3 := by
  cases netQ with
  | readParams | readPK | readBlinded | readResponse => exact .pure _ 3
  | publishPK | registerPK _ =>
    dsimp only [simHandleNet]
    split_ifs
    · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure.mono (by omega)
    · exact .pure _ 3
  | deliverToServer info a =>
    dsimp only [simHandleNet]
    split_ifs
    · refine ((simEnsureH3_isQueryBounded F info c).bind (m := 2) fun (_, c₁) => ?_).mono
        (by omega)
      dsimp only
      split_ifs
      · exact .pure _ 2
      · exact ((Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind fun _ =>
            (simEnsureHChal_isQueryBounded F _ c₁).bind_pure).mono (by omega)
    · exact .pure _ 3
  | deliverToClient b π =>
    dsimp only [simHandleNet]
    cases c.simBlinded with
    | none => exact .pure _ 3
    | some sb =>
      dsimp only
      by_cases hallow : allowDeliverToClient F C c.desc st.committedKey c.simResp sb.1 b π
      · simp only [hallow, ↓reduceIte]
        cases st.committedKey with
        | none => exact .pure _ 3
        | some pk =>
          refine ((simEnsureH3_isQueryBounded F sb.1 c).bind (m := 2) fun (m, c₁) => ?_).mono
            (by omega)
          dsimp only
          by_cases htw : tweakPKWord F c.desc pk m == F.encode c.desc 0
          · simp only [htw, ↓reduceIte]
            exact .pure _ 2
          · simp only [htw]
            refine ((simEnsureHChal_isQueryBounded F _ c₁).bind (m := 1)
                fun (ch, c₂) => by
              split_ifs
              all_goals first
                | exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure
                | exact .pure _ 1).mono (by omega)
      · simp only [hallow]
        exact .pure _ 3

private theorem simWithCore_isQueryBounded {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α) {B : ℕ}
    {k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F)}
    (hk : ∀ st c, OracleComp.IsQueryBounded (k st c) B) (s : POPRFSimState F) :
    OracleComp.IsQueryBounded (simWithCore F C fallback k s) (B + 3) := by
  have hst : OracleComp.IsQueryBounded (simQueryStatus F) 1 := by
    unfold simQueryStatus
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_zero_right fun r => by
      cases r with
      | inl _ => exact .pure _ 0
      | inr r => cases r <;> exact .pure _ 0
  have hinit : ∀ st, OracleComp.IsQueryBounded (simInitCore F st s) 1 := fun st => by
    unfold simInitCore
    cases s.core with
    | some _ => exact .pure _ 1
    | none =>
      exact (Machine.isQueryBounded_sample
        (ProbComp.isQueryBounded_uniform (ZMod (F.order st.param)))).bind_pure
  have hsync : ∀ st c, OracleComp.IsQueryBounded (simSyncBlinded F C st c) 1 := fun st c => by
    unfold simSyncBlinded
    split_ifs
    · exact .pure _ 1
    · cases st.pendingInfo with
      | none => exact .pure _ 1
      | some _ =>
        cases c.simBlinded with
        | some _ => exact .pure _ 1
        | none =>
          exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure
  unfold simWithCore
  refine (hst.bind (m := B + 2) fun opt => ?_).mono (by omega)
  cases opt with
  | none => exact .pure _ (B + 2)
  | some st =>
    exact ((hinit st).bind fun c₀ => (hsync st c₀).bind fun c₁ => (hk st c₁).bind_pure).mono
      (by omega)

/-- `poprfSim F outBits` has constant polynomial call budget `Polynomial.C 7`. -/
theorem poprfSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (poprfSim F outBits).PolyBounded (Polynomial.C 7) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ 7, fun q s => ?_⟩
  rcases q with _ | (netQ | (⟨i, roQ⟩ | roQ))
  · exact .pure _ 7
  · exact (simWithCore_isQueryBounded F C _ (B := 3) (fun st c =>
      (simHandleNet_isQueryBounded F C st netQ c).bind_pure) s).mono (by omega)
  · by_cases hi : i ∈ C
    · simp only [poprfSim, StateT.run, poprfSimHandle, hi, ↓reduceIte]
      exact simWithCore_isQueryBounded F C _ (B := 4)
        (fun _ c => (simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind_pure) s
    · simp only [poprfSim, StateT.run, poprfSimHandle, hi, ↓reduceIte]
      exact .pure _ 7
  · exact simWithCore_isQueryBounded F C _ (B := 4)
      (fun _ c => (simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind_pure) s

end Cslib.Crypto.Protocols.UC.POPRF
