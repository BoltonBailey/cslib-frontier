/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPre
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PMFSwap

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: DDH hybrid hop

Original result in this library's model (not a cited theorem): constructs the explicit early-abort
DDH distinguisher `bhDDHDistinguisher` (injecting `(A, B, K)` and aborting with `false` on
`C₀ κ ≠ ∅` or any corruption prior to both-honest ciphertext emission) and proves the concrete
zero-slack DDH hybrid bound `advantage_bhReal_bhMid_true_le_ddh` via the `earlyCorrupt` split,
combining `bhMid_early_true_eq`, `μPre_step`, `Machine.closeEval_runFrom_le_intertwine`, and
`Machine.closeEval_runFrom_kernel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BHDDHState`, `Cslib.Crypto.Protocols.UC.bhDDHFinish`,
  `Cslib.Crypto.Protocols.UC.bhDDHHandle`, `Cslib.Crypto.Protocols.UC.bhDDHMachine`,
  `Cslib.Crypto.Protocols.UC.bhDDHDistinguisher`,
  `Cslib.Crypto.Protocols.UC.bhDDHDistinguisherSampled`: explicit early-abort DDH distinguishers
  (for fixed and sampled auxiliary input) and their underlying state machine.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_bhReal_bhMid_true_le_ddh`,
  `Cslib.Crypto.Protocols.UC.advantage_bhReal_bhMid_true_sampled_le_ddh`: exact zero-slack DDH
  bounds between the real erasing execution of `bhOTPChannel` (with `adaptiveDummyAdversary`) and
  `bhMidMachine true`, for fixed and sampled auxiliary input.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing DH-OTP
  protocol design.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 10.5
  (Attack Game 10.6, DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure)
open scoped ENNReal NNReal

/-! ### Explicit DDH distinguisher with early-corruption abort -/

/-- Internal state of `bhDDHMachine` tracking early-corruption aborts and DDH transcripts. -/
structure BHDDHState : Type where
  /-- Whether `C₀ κ ≠ ∅` or an early corruption triggered abort (output forced to `false`). -/
  aborted : Bool := false
  /-- Sender's public share `wA` once committed. -/
  pubA : Option (List Bool) := none
  /-- Sender's public share `wA` delivered by the adversary to the receiver. -/
  deliveredA : Option (List Bool) := none
  /-- Receiver's public share `wB` once derived. -/
  pubB : Option (List Bool) := none
  /-- Receiver's public share `wB` delivered by the adversary to the sender. -/
  deliveredB : Option (List Bool) := none
  /-- Ciphertext `wC` emitted by the sender. -/
  pubC : Option (List Bool) := none
  /-- Pending plaintext word submitted by the sender before `deliveredB` arrives. -/
  pendingMsg : Option (List Bool) := none
  /-- Whether the sender has emitted ciphertext `pubC`. -/
  senderSent : Bool := false
  /-- Whether the receiver has been activated. -/
  recvActive : Bool := false
  /-- Whether the receiver currently holds `kElem` in state (cleared after `deliverC`). -/
  recvHasKey : Bool := false
  /-- Plaintext word delivered to the receiver once `deliverC` succeeds. -/
  delivered : Option (List Bool) := none
  /-- Current set of corrupted parties. -/
  corrupted : Finset (Fin 2) := ∅
  deriving DecidableEq

/-- Sender ciphertext finalization helper for `bhDDHHandle`, emitting `m + kElem`. -/
@[expose] def bhDDHFinish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (kElem : F.Carrier desc) (st : BHDDHState) : BHDDHState :=
  if !st.senderSent then
    match st.pubA, st.pendingMsg, st.deliveredB with
    | some _, some wM, some _ =>
      match F.decode desc wM with
      | some m =>
        { st with pendingMsg := none, senderSent := true,
                  pubC := some (F.encode desc (m + kElem)) }
      | none => st
    | _, _, _ => st
  else st

/-- One activation of `bhDDHMachine` embedding `(aElem, bElem, kElem)`. -/
@[expose] def bhDDHHandle (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc) :
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) →
      StateT BHDDHState (ProbOracleComp OracleSpec.empty) (BHDummySpec q)
  | .inl (.party i x), st =>
    if st.aborted || decide (i ∈ st.corrupted) then pure (none, st)
    else if i = 0 then
      match x with
      | .send w =>
        if st.pendingMsg.isNone && !st.senderSent && F.isElem (desc, w) then
          pure (none, bhDDHFinish F desc kElem
            { st with pubA := some (F.encode desc aElem), pendingMsg := some w })
        else pure (none, bhDDHFinish F desc kElem st)
      | .recv => pure (none, bhDDHFinish F desc kElem st)
    else
      let s₁ := { st with recvActive := true }
      if s₁.pubB.isNone && s₁.deliveredA.isSome then
        pure (s₁.delivered, { s₁ with pubB := some (F.encode desc bElem), recvHasKey := true })
      else pure (s₁.delivered, s₁)
  | .inl .status, st => pure (if st.aborted then (∅ : Finset (Fin 2)) else st.corrupted, st)
  | .inr (.party i _), st =>
    if st.aborted || decide (i ∉ st.corrupted) then pure (.party none, st)
    else if i = 0 then pure (.party none, st)
    else pure (.party st.delivered, { st with recvActive := true })
  | .inr (.corrupt i), st =>
    if st.aborted then pure (.corrupt none, st)
    else if !st.senderSent then pure (.corrupt none, { st with aborted := true })
    else
      let v : BHView :=
        if i = 0 then .sender none none true
        else .receiver (if st.recvHasKey then some (F.encode desc kElem) else none) st.delivered
      pure (.corrupt (some { current := v, history := none }),
        { st with corrupted := insert i st.corrupted })
  | .inr (.net nq), st =>
    if st.aborted then pure (.net .ack, st)
    else match nq with
    | .leakA => pure (.net (.leak st.pubA), st)
    | .leakB => pure (.net (.leak st.pubB), st)
    | .leakC => pure (.net (.leak st.pubC), st)
    | .deliverA w =>
      if st.deliveredA.isNone && decide (st.pubA = some w) then
        let s₁ := { st with deliveredA := some w }
        if s₁.recvActive && s₁.pubB.isNone then
          pure (.net .ack, { s₁ with pubB := some (F.encode desc bElem), recvHasKey := true })
        else pure (.net .ack, s₁)
      else pure (.net .ack, st)
    | .deliverB w =>
      if st.deliveredB.isNone && decide (st.pubB = some w) then
        pure (.net .ack, { st with deliveredB := some w })
      else pure (.net .ack, st)
    | .deliverC w =>
      if st.delivered.isNone && decide (st.pubC = some w) && st.recvHasKey then
        match F.decode desc w with
        | some cElem =>
          pure (.net .ack,
            { st with recvHasKey := false, delivered := some (F.encode desc (cElem - kElem)) })
        | none => pure (.net .ack, st)
      else pure (.net .ack, st)

/-- Explicit early-abort DDH machine embedding `(aElem, bElem, kElem)`. -/
@[expose] def bhDDHMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C₀ : Finset (Fin 2)) (aElem bElem kElem : F.Carrier desc) :
    Machine OracleSpec.empty BHDummySpec where
  State := BHDDHState
  init := pure { aborted := decide (C₀ ≠ ∅), corrupted := C₀ }
  handle := bhDDHHandle F desc aElem bElem kElem

/-- Explicit DDH distinguisher embedding `(A, B, K)` into an adaptive execution of `Z` with initial
corruption schedule `C₀` and auxiliary input `z`. Aborts returning `false` whenever `C₀ κ ≠ ∅` or
either party is corrupted before both-honest ciphertext emission, so it never needs `a` or `b`.
Certified uniform strict PPT by `isPPT_bhDDHDistinguisher` in
`UCAdaptiveOTPChannel.ErasingPPT`. -/
@[expose] def bhDDHDistinguisher (F : DecodablePrimeOrderGroupFamily) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (z : List Bool) : F.DDHDistinguisher :=
  fun κ desc aElem bElem kElem =>
    Machine.closeProgram do
      let res ← (bhDDHMachine F desc (C₀ κ) aElem bElem kElem).runFrom (Z κ z)
        { aborted := decide (C₀ κ ≠ ∅), corrupted := C₀ κ }
      pure (if res.2.aborted then false else res.1)

/-- Auxiliary-input-sampled version of `bhDDHDistinguisher`, drawing `z ← draw κ` before running
`bhDDHDistinguisher F C₀ Z z`. Certified uniform strict PPT by `isPPT_bhDDHDistinguisherSampled`
in `UCAdaptiveOTPChannel.ErasingPPT`. -/
@[expose] def bhDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (draw : ℕ → ProbComp (List Bool)) : F.DDHDistinguisher :=
  fun κ desc aElem bElem kElem => do
    let z ← draw κ
    bhDDHDistinguisher F C₀ Z z κ desc aElem bElem kElem

/-! ### Coupling `bhPreMachine` with `bhDDHMachine` on `¬earlyCorrupt` -/

private structure RelDDH (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState) : Prop where
  he : ps.mid.earlyCorrupt = false
  hab : ds.aborted = false
  hbh : ps.mid.bothHonestAtSend = ds.senderSent
  hpA : ps.mid.inner.pubA = ds.pubA
  hdA : ps.mid.inner.deliveredA = ds.deliveredA
  hpB : ps.mid.inner.pubB = ds.pubB
  hdB : ps.mid.inner.deliveredB = ds.deliveredB
  hpC : ps.mid.inner.pubC = ds.pubC
  hpm : ps.mid.inner.pendingMsg = ds.pendingMsg
  hss : ps.mid.inner.senderSent = ds.senderSent
  hra : ps.mid.inner.recvActive = ds.recvActive
  hdel : ps.mid.inner.delivered = ds.delivered
  hcor : ps.mid.inner.corrupted = ds.corrupted
  hA0 : ds.pubA = none → ps.a = a₀ ∧ ps.mid.inner.senderExp = none ∧ ds.pendingMsg = none ∧
    ds.deliveredA = none ∧ ds.pubB = none ∧ ds.deliveredB = none ∧ ds.senderSent = false
  hA1 : ∀ wA, ds.pubA = some wA → wA = F.encode desc (a₀ • F.generator desc) ∧
    ps.mid.inner.honestSubmitted = true ∧
    (ds.senderSent = false → ps.mid.inner.senderExp = some a₀.val ∧ ds.pendingMsg.isSome = true)
  hdA1 : ∀ wA, ds.deliveredA = some wA → wA = F.encode desc (a₀ • F.generator desc)
  hB0 : ds.pubB = none → ps.b = b₀ ∧ ds.deliveredB = none ∧ ds.senderSent = false ∧
    ds.recvHasKey = false ∧ ps.mid.inner.recvKey = none
  hB1 : ∀ wB, ds.pubB = some wB → wB = F.encode desc (b₀ • F.generator desc)
  hdB1 : ∀ wB, ds.deliveredB = some wB → wB = F.encode desc (b₀ • F.generator desc)
  hS0 : ds.senderSent = false → ps.z = z₀ ∧ ds.corrupted = ∅ ∧ ds.pubC = none ∧
    ds.recvHasKey = ds.pubB.isSome ∧
    (ds.recvHasKey = true →
      ps.mid.inner.recvKey = some (F.encode desc ((a₀ * b₀) • F.generator desc)))
  hS1 : ds.senderSent = true → ps.mid.inner.senderExp = none ∧ ds.pendingMsg = none ∧
    ps.mid.inner.honestSubmitted = true ∧ ds.pubA.isSome = true ∧ ds.pubB.isSome = true ∧
    ps.mid.inner.recvKey = if ds.recvHasKey then
      some (F.encode desc (if useRand then z₀ • F.generator desc
        else (a₀ * b₀) • F.generator desc)) else none

private theorem relDDH_finish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    RelDDH F desc a₀ b₀ z₀ useRand (bhPreFinish F desc useRand ps)
      (bhDDHFinish F desc (if useRand then z₀ • F.generator desc else (a₀ * b₀) • F.generator desc)
        ds) := by
  dsimp only [bhPreFinish, bhFinishArgs, bhDDHFinish]
  cases hsent : ds.senderSent with
  | true => simp only [hR.hss, hsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hR
  | false =>
    simp only [hR.hss, hsent, Bool.not_false, ↓reduceIte]
    cases ha : ds.pubA with
    | none => simp only [(hR.hA0 ha).2.1, hR.hpm, (hR.hA0 ha).2.2.1]; exact hR
    | some wA =>
      obtain ⟨rfl, hhs, hse_fn⟩ := hR.hA1 wA ha
      simp only [(hse_fn hsent).1, hR.hpm, hR.hdB]
      cases hm : ds.pendingMsg with
      | none => exact hR
      | some wM =>
        cases hb : ds.deliveredB with
        | none => exact hR
        | some wB =>
          obtain rfl := hR.hdB1 wB hb
          cases hdm : F.decode desc wM with
          | none => simp only [hdm, F.decode_encode]; exact hR
          | some m =>
            obtain ⟨hz, hc0, _, hrkB, hrkE⟩ := hR.hS0 hsent
            have hBp : ds.pubB.isSome = true := by
              cases h : ds.pubB <;> [exact absurd (hR.hB0 h).2.1 (by simp [hb]); rfl]
            have hrkT : ds.recvHasKey = true := hrkB.trans hBp
            have hke : (if useRand then ps.z • F.generator desc
                else (a₀.val : ZMod (F.order desc)) • (b₀ • F.generator desc)) =
                (if useRand then z₀ • F.generator desc else (a₀ * b₀) • F.generator desc) := by
              cases useRand <;> simp [hz, smul_smul]
            simp only [hdm, F.decode_encode, hR.hcor, hc0, Finset.notMem_empty, not_false_eq_true,
              and_self, ↓reduceIte, hke]
            exact ⟨hR.he, hR.hab, rfl, hR.hpA.trans ha, hR.hdA, hR.hpB, rfl, rfl, rfl, rfl,
              hR.hra, hR.hdel, rfl, (fun h => by cases h),
              (fun _ hw => ⟨Option.some.inj hw.symm, hhs, fun h => by cases h⟩), hR.hdA1,
              (fun h => by dsimp only at h; simp [h] at hBp), hR.hB1,
              (fun _ hw => Option.some.inj hw.symm), (fun h => by cases h),
              fun _ => ⟨rfl, rfl, hhs, rfl, hBp, by cases useRand <;> simp [hrkT, hrkE hrkT]⟩⟩

private theorem relDDH_unpack {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {a₀ b₀ z₀ : ZMod (F.order desc)} {useRand : Bool}
    {ps : BHPreState (F.order desc)} {ds : BHDDHState}
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    ∃ (pa pb pz : ZMod (F.order desc)) (pse : Option ℕ)
      (phs : Bool) (prk : Option (List Bool)) (dpA ddA dpB ddB dpC dpm : Option (List Bool))
      (dss dra drk : Bool) (ddel : Option (List Bool)) (dcor : Finset (Fin 2)),
      ps = ⟨pa, pb, pz, ⟨⟨dpA, ddA, dpB, ddB, dpC, pse, dpm, dss, phs, dra, prk,
        ddel, dcor⟩, false, dss⟩⟩ ∧
      ds = ⟨false, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor⟩ := by
  rcases ps with ⟨pa, pb, pz, ⟨⟨ppA, pdA, ppB, pdB, ppC, pse, ppm, pss, phs, pra, prk,
    pdel, pcor⟩, pec, pbh⟩⟩
  rcases ds with ⟨dab, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor⟩
  obtain rfl : pec = false := hR.he; obtain rfl : dab = false := hR.hab
  obtain rfl : dss = pbh := hR.hbh.symm; obtain rfl : dpA = ppA := hR.hpA.symm
  obtain rfl : ddA = pdA := hR.hdA.symm; obtain rfl : dpB = ppB := hR.hpB.symm
  obtain rfl : ddB = pdB := hR.hdB.symm; obtain rfl : dpC = ppC := hR.hpC.symm
  obtain rfl : dpm = ppm := hR.hpm.symm; obtain rfl : dss = pss := hR.hss.symm
  obtain rfl : dra = pra := hR.hra.symm; obtain rfl : ddel = pdel := hR.hdel.symm
  obtain rfl : dcor = pcor := hR.hcor.symm
  exact ⟨pa, pb, pz, pse, phs, prk, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor,
    rfl, rfl⟩

private theorem pre_ddh_step_inl_p1 (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (i : Fin 2) (u : SmtInput)
    (hi0 : i ≠ 0) (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) (hi : i ∉ ds.corrupted) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r ps' ds',
      bhPreHandle F desc useRand (.inl (.party i u)) ps = pure (r, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem (.inl (.party i u)) ds = pure (r, ds') ∧
      RelDDH F desc a₀ b₀ z₀ useRand ps' ds' := by
  intro g kElem
  obtain ⟨pa, pb, pz, pse, phs, prk, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor,
    rfl, rfl⟩ := relDDH_unpack hR
  have hba : b₀ • (a₀ • g) = (a₀ * b₀) • g := by rw [smul_smul, mul_comm]
  simp only [bhPreHandle, bhDDHHandle, hi, hi0, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq]
  cases dpB with
  | some wB =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ddel, _, _, rfl, rfl, { hR with hra := rfl }⟩
  | none =>
    obtain ⟨hb0, _, hssF, _, _⟩ := hR.hB0 rfl; obtain rfl : b₀ = pb := hb0.symm
    cases ddA with
    | none =>
      simp only [Option.isNone_none, Option.isSome_none, Option.bind_none, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨ddel, _, _, rfl, rfl, { hR with hra := rfl }⟩
    | some wA =>
      obtain rfl := hR.hdA1 wA rfl
      simp only [Option.isNone_none, Option.isSome_some, Option.bind_some, F.decode_encode,
        Bool.and_self, ↓reduceIte]
      exact ⟨ddel, _, _, rfl, rfl,
        { hR with
          hpB := rfl, hra := rfl
          hA0 := fun h => by have := (hR.hA0 h).2.2.2.1; cases this
          hB0 := fun h => by cases h
          hB1 := fun _ hw => Option.some.inj hw.symm
          hS0 := fun h => ⟨(hR.hS0 h).1, (hR.hS0 h).2.1, (hR.hS0 h).2.2.1, rfl,
            fun _ => by dsimp only; rw [hba]⟩
          hS1 := fun h => by cases h.symm.trans hssF }⟩

private theorem pre_ddh_step_inl_party (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (i : Fin 2) (u : SmtInput)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r ps' ds',
      bhPreHandle F desc useRand (.inl (.party i u)) ps = pure (r, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem (.inl (.party i u)) ds = pure (r, ds') ∧
      RelDDH F desc a₀ b₀ z₀ useRand ps' ds' := by
  intro g kElem
  by_cases hi : i ∈ ds.corrupted
  · simp only [bhPreHandle, bhDDHHandle, hR.he, hR.hab, hR.hcor, hi, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact ⟨none, ps, ds, rfl, rfl, hR⟩
  · by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨pa, pb, pz, pse, phs, prk, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor,
        rfl, rfl⟩ := relDDH_unpack hR
      simp only [bhPreHandle, bhDDHHandle, hi, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      cases u with
      | recv => exact ⟨none, _, _, rfl, rfl, relDDH_finish F desc a₀ b₀ z₀ useRand _ _ hR⟩
      | send w =>
        by_cases hc : (dpm.isNone && !dss && F.isElem (desc, w)) = true
        · simp only [hc, ↓reduceIte]
          have hAn : dpA = none := by
            cases h : dpA with
            | none => rfl
            | some wA =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
              have hpm := ((hR.hA1 wA h).2.2 hc.1.2).2
              cases hm : dpm <;> simp [hm] at hpm hc
          obtain ⟨ha0, _, _, _, _, _, hssF⟩ := hR.hA0 hAn; obtain rfl : a₀ = pa := ha0.symm
          exact ⟨none, _, _, rfl, rfl, relDDH_finish F desc a₀ b₀ z₀ useRand _ _
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              (fun h => by cases h),
              (fun _ hw' => ⟨Option.some.inj hw'.symm, rfl, fun _ => ⟨rfl, rfl⟩⟩), hR.hdA1,
              hR.hB0, hR.hB1, hR.hdB1, hR.hS0, fun h => by cases h.symm.trans hssF⟩⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, _, _, rfl, rfl, relDDH_finish F desc a₀ b₀ z₀ useRand _ _ hR⟩
    · exact pre_ddh_step_inl_p1 F desc a₀ b₀ z₀ useRand i u hi0 ps ds hR hi

private theorem pre_ddh_step_deliverA (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (w : List Bool)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r ps' ds',
      bhPreHandle F desc useRand (.inr (.net (.deliverA w))) ps = pure (r, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem (.inr (.net (.deliverA w))) ds = pure (r, ds') ∧
      RelDDH F desc a₀ b₀ z₀ useRand ps' ds' := by
  intro g kElem
  obtain ⟨pa, pb, pz, pse, phs, prk, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor,
    rfl, rfl⟩ := relDDH_unpack hR
  have hba : b₀ • (a₀ • g) = (a₀ * b₀) • g := by rw [smul_smul, mul_comm]
  simp only [bhPreHandle, bhDDHHandle, Bool.false_eq_true, ↓reduceIte]
  have hno : (dpA.isNone && decide ((0 : Fin 2) ∈ dcor)) = false := by
    cases h : dpA with
    | some _ => rfl
    | none => have hem : dcor = ∅ := (hR.hS0 (hR.hA0 h).2.2.2.2.2.2).2.1; simp [hem]
  simp only [hno, Bool.or_false]
  by_cases hc : (ddA.isNone && decide (dpA = some w)) = true
  · simp only [hc, ↓reduceIte]
    have hpw : dpA = some w := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2
    obtain rfl := (hR.hA1 w hpw).1
    simp only [F.decode_encode]
    by_cases hact : (dra && dpB.isNone) = true
    · have hpb : dpB = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp hact).2
      obtain ⟨hb0, _, hssF, _, _⟩ := hR.hB0 hpb
      obtain rfl : b₀ = pb := hb0.symm
      have hem : dcor = ∅ := (hR.hS0 hssF).2.1
      have h1n : (1 : Fin 2) ∉ dcor := hem ▸ Finset.notMem_empty 1
      have hact' : (dra && decide ((1 : Fin 2) ∉ dcor) && dpB.isNone) = true := by
        simp [(Bool.and_eq_true _ _ |>.mp hact).1, h1n, hpb]
      simp only [hact, hact', ↓reduceIte]
      exact ⟨.net .ack, _, _, rfl, rfl,
        { hR with
          hdA := rfl
          hpB := rfl
          hA0 := fun h => by dsimp only at h; simp [hpw] at h
          hdA1 := fun _ hw => Option.some.inj hw.symm
          hB0 := fun h => by cases h
          hB1 := fun _ hw => Option.some.inj hw.symm
          hS0 := fun h => ⟨(hR.hS0 h).1, (hR.hS0 h).2.1, (hR.hS0 h).2.2.1, rfl,
            fun _ => by dsimp only; rw [hba]⟩
          hS1 := fun h => by cases h.symm.trans hssF }⟩
    · have hact' : (dra && decide ((1 : Fin 2) ∉ dcor) && dpB.isNone) = false := by
        cases hr : dra <;> cases hb : dpB.isNone <;> simp [hr, hb] at hact ⊢
      simp only [hact, hact', Bool.false_eq_true, ↓reduceIte]
      exact ⟨.net .ack, _, _, rfl, rfl,
        { hR with
          hdA := rfl
          hA0 := fun h => by dsimp only at h; simp [hpw] at h
          hdA1 := fun _ hw => Option.some.inj hw.symm }⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.net .ack, _, _, rfl, rfl, hR⟩

private theorem pre_ddh_step_deliverC (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (w : List Bool)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r ps' ds',
      bhPreHandle F desc useRand (.inr (.net (.deliverC w))) ps = pure (r, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem (.inr (.net (.deliverC w))) ds = pure (r, ds') ∧
      RelDDH F desc a₀ b₀ z₀ useRand ps' ds' := by
  intro g kElem
  obtain ⟨pa, pb, pz, pse, phs, prk, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor,
    rfl, rfl⟩ := relDDH_unpack hR
  simp only [bhPreHandle, bhDDHHandle, bhNetStep, bhDeliverC, Bool.false_eq_true, ↓reduceIte,
    pure_bind]
  cases dss with
  | false =>
    obtain ⟨_, hc0, hpcN, _, _⟩ := hR.hS0 rfl
    dsimp only at hc0 hpcN; subst hc0; subst hpcN
    simp only [Finset.notMem_empty, decide_false, Option.isNone_none, Bool.and_false,
      Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    exact ⟨.net .ack, _, _, rfl, rfl, hR⟩
  | true =>
    obtain ⟨hse, hpmN, hhs, hAp, hBp, hrk⟩ := hR.hS1 rfl
    dsimp only at hhs hrk; subst hhs
    simp only [Bool.not_true, Bool.and_false, Bool.or_false]
    by_cases hc : (ddel.isNone && decide (dpC = some w)) = true
    · cases drk with
      | false =>
        subst hrk
        simp only [hc, Bool.false_eq_true, Bool.and_false, ↓reduceIte, Option.bind_none]
        exact ⟨.net .ack, _, _, rfl, rfl, hR⟩
      | true =>
        subst hrk
        simp only [hc, Bool.and_true, ↓reduceIte, Option.bind_some, F.decode_encode]
        cases hdw : F.decode desc w with
        | none => exact ⟨.net .ack, _, _, rfl, rfl, hR⟩
        | some cElem =>
          exact ⟨.net .ack, _, _, rfl, rfl,
            { hR with
              hdel := rfl
              hB0 := fun h => by cases (hR.hB0 h).2.2.1
              hS0 := fun h => by cases h
              hS1 := fun _ => ⟨hse, hpmN, rfl, hAp, hBp, rfl⟩ }⟩
    · simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.net .ack, _, _, rfl, rfl, hR⟩

private theorem pre_ddh_step_net (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (nq : BHNetQ)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r ps' ds',
      bhPreHandle F desc useRand (.inr (.net nq)) ps = pure (r, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem (.inr (.net nq)) ds = pure (r, ds') ∧
      RelDDH F desc a₀ b₀ z₀ useRand ps' ds' := by
  intro g kElem
  have hps : BHPreState.mk ps.a ps.b ps.z ⟨ps.mid.inner, false, ps.mid.bothHonestAtSend⟩ = ps :=
    by rcases ps with ⟨_, _, _, ⟨_, _, _⟩⟩; cases hR.he; rfl
  cases nq with
  | deliverA w => exact pre_ddh_step_deliverA F desc a₀ b₀ z₀ useRand w ps ds hR
  | deliverC w => exact pre_ddh_step_deliverC F desc a₀ b₀ z₀ useRand w ps ds hR
  | leakA =>
    simp only [bhPreHandle, bhDDHHandle, bhNetStep, hR.he, hR.hab, hR.hpA, Bool.false_eq_true,
      ↓reduceIte, pure_bind, hps]
    exact ⟨.net (.leak ds.pubA), ps, ds, rfl, rfl, hR⟩
  | leakB =>
    simp only [bhPreHandle, bhDDHHandle, bhNetStep, hR.he, hR.hab, hR.hpB, Bool.false_eq_true,
      ↓reduceIte, pure_bind, hps]
    exact ⟨.net (.leak ds.pubB), ps, ds, rfl, rfl, hR⟩
  | leakC =>
    simp only [bhPreHandle, bhDDHHandle, bhNetStep, hR.he, hR.hab, hR.hpC, Bool.false_eq_true,
      ↓reduceIte, pure_bind, hps]
    exact ⟨.net (.leak ds.pubC), ps, ds, rfl, rfl, hR⟩
  | deliverB w =>
    rcases ps with ⟨pa, pb, pz, ⟨⟨ppA, pdA, ppB, pdB, ppC, pse, ppm, pss, phs, pra, prk,
      pdel, pcor⟩, pec, pbh⟩⟩
    rcases ds with ⟨dab, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor⟩
    obtain rfl : pec = false := hR.he; obtain rfl : dab = false := hR.hab
    obtain rfl : ddB = pdB := hR.hdB.symm; obtain rfl : dpB = ppB := hR.hpB.symm
    obtain rfl : dcor = pcor := hR.hcor.symm
    simp only [bhPreHandle, bhDDHHandle, bhNetStep, bhDeliverB, Bool.false_eq_true, ↓reduceIte,
      pure_bind]
    have hno : (dpB.isNone && decide ((1 : Fin 2) ∈ dcor)) = false := by
      cases h : dpB with
      | some _ => rfl
      | none => have hem : dcor = ∅ := (hR.hS0 (hR.hB0 h).2.2.1).2.1; simp [hem]
    simp only [hno, Bool.or_false]
    by_cases hc : (ddB.isNone && decide (dpB = some w)) = true
    · have hpw : dpB = some w := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2
      obtain rfl := hR.hB1 w hpw
      subst hpw
      have hdn : ddB.isNone = true := (Bool.and_eq_true _ _).mp hc |>.1
      simp only [hdn, F.isElem_encode, decide_true, Bool.and_self, ↓reduceIte]
      exact ⟨.net .ack, _, _, rfl, rfl,
        { hR with
          hdB := rfl
          hA0 := fun h => by have := (hR.hA0 h).2.2.2.2.1; cases this
          hB0 := fun h => by cases h
          hdB1 := fun _ hw => Option.some.inj hw.symm }⟩
    · have hc' : (ddB.isNone && F.isElem (desc, w) && decide (dpB = some w)) = false := by
        cases hd : ddB.isNone <;> cases hp : decide (dpB = some w) <;> simp [hd, hp] at hc ⊢
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨.net .ack, _, _, rfl, rfl, hR⟩

private theorem pre_ddh_step_corrupt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (i : Fin 2)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r₁ ps' r₂ ds',
      bhPreHandle F desc useRand (.inr (.corrupt i)) ps = pure (r₁, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem (.inr (.corrupt i)) ds = pure (r₂, ds') ∧
      ((ps'.mid.earlyCorrupt = true ∧ ds'.aborted = true) ∨
        (r₁ = r₂ ∧ RelDDH F desc a₀ b₀ z₀ useRand ps' ds')) := by
  intro g kElem
  rcases ps with ⟨pa, pb, pz, ⟨pIn, pec, pbh⟩⟩; obtain rfl : pec = false := hR.he
  rcases ds with ⟨dab, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor⟩
  obtain rfl : dab = false := hR.hab; obtain rfl : dss = pbh := hR.hbh.symm
  simp only [bhPreHandle, bhDDHHandle, Bool.false_eq_true, ↓reduceIte]
  cases dss with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨_, _, _, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | true =>
    obtain ⟨hse, hpmN, hhs, hAp, hBp, hrk⟩ := hR.hS1 rfl; dsimp only at hse hpmN hrk
    have hpm : pIn.pendingMsg = dpm := hR.hpm
    have hss : pIn.senderSent = true := hR.hss
    have hdel : pIn.delivered = ddel := hR.hdel
    have hcor : pIn.corrupted = dcor := hR.hcor
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hv : bhViewOf i (if i ∈ pIn.corrupted then pIn
          else { pIn with corrupted := insert i pIn.corrupted }) =
        if i = 0 then .sender none none true
        else .receiver (if drk then some (F.encode desc kElem) else none) ddel := by
      by_cases him : i ∈ pIn.corrupted <;> simp only [him, ↓reduceIte] <;>
        by_cases hi0 : i = 0 <;>
        simp [bhViewOf, hi0, hse, hpm, hpmN, hss, hrk, hdel, kElem, g]
    rw [hv]
    have hcor' : (if i ∈ pIn.corrupted then pIn
          else { pIn with corrupted := insert i pIn.corrupted }).corrupted = insert i dcor := by
      split_ifs with hi <;> [exact hcor.trans (Finset.insert_eq_of_mem (hcor ▸ hi)).symm;
        simp [hcor]]
    by_cases him : i ∈ pIn.corrupted <;> simp only [him, ↓reduceIte] <;>
      exact ⟨_, _, _, _, rfl, rfl, Or.inr ⟨rfl,
        { hR with
          hcor := by simpa [him] using hcor'
          hS0 := fun h => by cases h
          hS1 := fun _ => ⟨hse, hpmN, hhs, hAp, hBp, hrk⟩ }⟩⟩

private theorem pre_ddh_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (ps : BHPreState (F.order desc)) (ds : BHDDHState)
    (hR : RelDDH F desc a₀ b₀ z₀ useRand ps ds) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    ∃ r₁ ps' r₂ ds',
      bhPreHandle F desc useRand q ps = pure (r₁, ps') ∧
      bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem q ds = pure (r₂, ds') ∧
      ((ps'.mid.earlyCorrupt = true ∧ ds'.aborted = true) ∨
        (r₁ = r₂ ∧ RelDDH F desc a₀ b₀ z₀ useRand ps' ds')) := by
  intro g kElem
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · obtain ⟨r, ps', ds', h1, h2, hR'⟩ := pre_ddh_step_inl_party F desc a₀ b₀ z₀ useRand i u ps ds hR
    exact ⟨r, ps', r, ds', h1, h2, Or.inr ⟨rfl, hR'⟩⟩
  · simp only [bhPreHandle, bhDDHHandle, hR.he, hR.hab, hR.hcor, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ds.corrupted, ps, ds.corrupted, ds, rfl, rfl, Or.inr ⟨rfl, hR⟩⟩
  · rcases ps with ⟨pa, pb, pz, ⟨pIn, pec, pbh⟩⟩; obtain rfl : pec = false := hR.he
    rcases ds with ⟨dab, dpA, ddA, dpB, ddB, dpC, dpm, dss, dra, drk, ddel, dcor⟩
    obtain rfl : dab = false := hR.hab
    have hcor : pIn.corrupted = dcor := hR.hcor
    have hss : pIn.senderSent = dss := hR.hss
    have hpB : pIn.pubB = dpB := hR.hpB
    have hdel : pIn.delivered = ddel := hR.hdel
    simp only [bhPreHandle, bhDDHHandle, hcor, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq]
    by_cases hi : i ∈ dcor
    · have hst : dss = true := by
        cases h : dss with
        | true => rfl
        | false =>
          have hem : dcor = ∅ := (hR.hS0 h).2.1
          exact absurd (hem ▸ hi) (Finset.notMem_empty _)
      obtain ⟨_, _, _, _, hBp, _⟩ := hR.hS1 hst
      simp only [hi, not_true_eq_false, ↓reduceIte]; by_cases hi0 : i = 0
      · subst hi0
        have hs0 : bhSenderStep F desc u pIn = pure (none, pIn) := by
          cases u <;> simp [bhSenderStep, bhFinishSender, hss, hst]
        simp only [↓reduceIte, hs0, pure_bind]
        exact ⟨.party none, _, .party none, _, rfl, rfl, Or.inr ⟨rfl, hR⟩⟩
      · have hr1 : bhRecvStep F desc pIn = pure (ddel, { pIn with recvActive := true }) := by
          cases hb : dpB <;> simp [hb] at hBp
          simp [bhRecvStep, hpB, hb, hdel]
        simp only [hi0, ↓reduceIte, hr1, pure_bind]
        exact ⟨.party ddel, _, .party ddel, _, rfl, rfl, Or.inr ⟨rfl, { hR with hra := rfl }⟩⟩
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      exact ⟨.party none, _, .party none, _, rfl, rfl, Or.inr ⟨rfl, hR⟩⟩
  · exact pre_ddh_step_corrupt F desc a₀ b₀ z₀ useRand i ps ds hR
  · obtain ⟨r, ps', ds', h1, h2, hR'⟩ := pre_ddh_step_net F desc a₀ b₀ z₀ useRand nq ps ds hR
    exact ⟨r, ps', r, ds', h1, h2, Or.inr ⟨rfl, hR'⟩⟩

private theorem relDDH_init (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) :
    RelDDH F desc a₀ b₀ z₀ useRand ⟨a₀, b₀, z₀, bhMidInit ∅⟩ {} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ => ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩),
   fun h => by cases h⟩

private theorem pure_step_le_of_disj {α₁ α₂ : Type} {p₁ : ProbOracleComp OracleSpec.empty α₁}
    {p₂ : ProbOracleComp OracleSpec.empty α₂} {a₁ : α₁} {a₂ : α₂}
    {k₁ : α₁ → ProbOracleComp OracleSpec.empty Bool}
    {k₂ : α₂ → ProbOracleComp OracleSpec.empty Bool}
    (h1 : p₁ = pure a₁) (h2 : p₂ = pure a₂)
    (h : closeEval (k₁ a₁) true = 0 ∨ closeEval (k₁ a₁) true ≤ closeEval (k₂ a₂) true) :
    closeEval (p₁ >>= k₁) true ≤ closeEval (p₂ >>= k₂) true :=
  le_trans (le_trans (congrArg (fun p => closeEval p true)
    ((congrArg (· >>= k₁) h1).trans (pure_bind _ _))).le
    (h.elim (fun h0 => h0.le.trans zero_le) id))
    (congrArg (fun p => closeEval p true) ((congrArg (· >>= k₂) h2).trans (pure_bind _ _))).symm.le

private theorem pre_not_early_le_ddh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (prog : ProbOracleComp BHDummySpec Bool) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    closeEval ((bhPreMachine F desc useRand).runFrom prog ⟨a₀, b₀, z₀, bhMidInit ∅⟩ >>=
        fun x => pure (if x.2.mid.earlyCorrupt then false else x.1)) true ≤
      closeEval ((bhDDHMachine F desc ∅ (a₀ • g) (b₀ • g) kElem).runFrom prog {} >>=
        fun x => pure (if x.2.aborted then false else x.1)) true := by
  intro g kElem
  refine Machine.closeEval_runFrom_le_intertwine (bhPreMachine F desc useRand)
    (bhDDHMachine F desc ∅ (a₀ • g) (b₀ • g) kElem) (fun _ => True)
    (RelDDH F desc a₀ b₀ z₀ useRand) (fun s => s.mid.earlyCorrupt = true) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    ⟨a₀, b₀, z₀, bhMidInit ∅⟩ {} (relDDH_init F desc a₀ b₀ z₀ useRand) _ _ true
    (fun a s₁ s₂ hR => by simp [hR.he, hR.hab])
    (fun a s₁ hs => by simp [hs, closeEval_pure])
    (fun q s₁ {x} _ hs hx => by
      change x ∈ (closeEval (bhPreHandle F desc useRand q s₁)).support at hx
      simp only [bhPreHandle, hs, ↓reduceIte, closeEval_bind] at hx
      obtain ⟨y, hy, hx'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
      obtain rfl := mem_support_closeEval_pure.mp hx'
      exact (bhMid_flags_keep F desc useRand q s₁.mid y hy).1 hs) ?_
  intro q ps ds k₁ k₂ _ hR hcont htrap
  obtain ⟨r₁, ps', r₂, ds', h1, h2, hdisj⟩ := pre_ddh_step F desc a₀ b₀ z₀ useRand q ps ds hR
  exact pure_step_le_of_disj h1 h2 (hdisj.imp (fun h => htrap r₁ ps' h.1)
    fun ⟨hr, hR'⟩ => by subst hr; exact hcont r₁ ps' ds' hR')

private theorem ddh_le_pre_not_early (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (prog : ProbOracleComp BHDummySpec Bool) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    closeEval ((bhDDHMachine F desc ∅ (a₀ • g) (b₀ • g) kElem).runFrom prog {} >>=
        fun x => pure (if x.2.aborted then false else x.1)) true ≤
      closeEval ((bhPreMachine F desc useRand).runFrom prog ⟨a₀, b₀, z₀, bhMidInit ∅⟩ >>=
        fun x => pure (if x.2.mid.earlyCorrupt then false else x.1)) true := by
  intro g kElem
  refine Machine.closeEval_runFrom_le_intertwine
    (bhDDHMachine F desc ∅ (a₀ • g) (b₀ • g) kElem) (bhPreMachine F desc useRand) (fun _ => True)
    (fun ds ps => RelDDH F desc a₀ b₀ z₀ useRand ps ds) (fun s => s.aborted = true) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    {} ⟨a₀, b₀, z₀, bhMidInit ∅⟩ (relDDH_init F desc a₀ b₀ z₀ useRand) _ _ true
    (fun a s₁ s₂ hR => by simp [hR.he, hR.hab])
    (fun a s₁ hs => by simp [hs, closeEval_pure])
    (fun q s₁ {x} _ hs hx => by
      rcases q with (⟨_, _⟩ | _) | (⟨_, _⟩ | _ | _) <;>
        (change x ∈ (closeEval (bhDDHHandle F desc (a₀ • g) (b₀ • g) kElem _ s₁)).support at hx;
         simp only [bhDDHHandle, hs, Bool.true_or, ↓reduceIte] at hx;
         obtain rfl := mem_support_closeEval_pure.mp hx; exact hs)) ?_
  intro q ds ps k₁ k₂ _ hR hcont htrap
  obtain ⟨r₁, ps', r₂, ds', h1, h2, hdisj⟩ := pre_ddh_step F desc a₀ b₀ z₀ useRand q ps ds hR
  exact pure_step_le_of_disj h2 h1 (hdisj.imp (fun h => htrap r₂ ds' h.2)
    fun ⟨hr, hR'⟩ => by subst hr; exact hcont r₁ ds' ps' hR')

private theorem pre_not_early_eq_ddh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a₀ b₀ z₀ : ZMod (F.order desc)) (useRand : Bool) (prog : ProbOracleComp BHDummySpec Bool) :
    let g := F.generator desc
    let kElem : F.Carrier desc := if useRand then z₀ • g else (a₀ * b₀) • g
    (closeEval ((bhPreMachine F desc useRand).runFrom prog ⟨a₀, b₀, z₀, bhMidInit ∅⟩)).map
      (fun x => if x.2.mid.earlyCorrupt then false else x.1) =
    (closeEval ((bhDDHMachine F desc ∅ (a₀ • g) (b₀ • g) kElem).runFrom prog {})).map
      (fun x => if x.2.aborted then false else x.1) := by
  intro g kElem
  refine Cslib.Probability.PMF.ext_bool ?_
  have hm {α : Type} (p : ProbOracleComp OracleSpec.empty α) (f : α → Bool) :
      (closeEval p).map f true = closeEval (p >>= fun x => pure (f x)) true := by
    rw [closeEval_bind]; rfl
  rw [hm, hm]
  exact le_antisymm (pre_not_early_le_ddh F desc a₀ b₀ z₀ useRand prog)
    (ddh_le_pre_not_early F desc a₀ b₀ z₀ useRand prog)

private theorem advantage_fst_eq_of_snd_true_eq {p q : PMF (Bool × Bool)}
    (h : p (true, true) = q (true, true)) :
    Game.advantage (p.map Prod.fst) (q.map Prod.fst) =
      Game.advantage (p.map fun x => if x.2 then false else x.1)
        (q.map fun x => if x.2 then false else x.1) := by
  have hfst (μ : PMF (Bool × Bool)) :
      (μ.map Prod.fst) true = μ (true, false) + μ (true, true) := by
    rw [PMF.map_apply, tsum_fintype]; simp [Fintype.sum_prod_type, add_comm]
  have hab (μ : PMF (Bool × Bool)) :
      (μ.map fun x => if x.2 then false else x.1) true = μ (true, false) := by
    rw [PMF.map_apply, tsum_fintype]; simp [Fintype.sum_prod_type]
  have hsucc (μ : PMF (Bool × Bool)) :
      (Game.succProbability (μ.map Prod.fst) : ℝ) =
        (Game.succProbability (μ.map fun x => if x.2 then false else x.1) : ℝ) +
          ((μ (true, true)).toNNReal : ℝ) := by
    simp only [Game.succProbability, hfst, hab]
    rw [ENNReal.toNNReal_add (μ.apply_ne_top _) (μ.apply_ne_top _), NNReal.coe_add]
  apply NNReal.coe_injective
  rw [Game.coe_advantage, Game.coe_advantage, hsucc p, hsucc q, h]; ring_nf

private theorem mid_abort_eq_ddh (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) (hc0 : C₀ κ = ∅) (useRand : Bool) :
    let desc := d κ
    ((closeEval ((bhMidMachine F desc ∅ useRand).runFrom (Z κ z) (bhMidInit ∅))).map
      fun x => if x.2.earlyCorrupt then false else x.1) =
    (if useRand then
      F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ
    else
      F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ) := by
  intro desc
  let g := F.generator desc
  have hk := Machine.closeEval_runFrom_kernel (bhPreMachine F desc useRand)
    (bhMidMachine F desc ∅ useRand) BHMidInv (μPre (F.order desc))
    (fun q s hI => μPre_step F desc useRand q s hI)
    (fun q s hI y hy => bhMidInv_keep F desc useRand q s hI y hy) (Z κ z) (bhMidInit ∅)
    (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩),
      (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), fun h => by cases h⟩)
  have hm := congrArg (PMF.map fun x : Bool × BHPreState (F.order desc) =>
    if x.2.mid.earlyCorrupt then false else x.1) hk
  have hrhs : ((closeEval ((bhMidMachine F desc ∅ useRand).runFrom (Z κ z) (bhMidInit ∅))).bind
      fun y => (μPre (F.order desc) y.2).map fun ps => (y.1, ps)).map
        (fun x => if x.2.mid.earlyCorrupt then false else x.1) =
      (closeEval ((bhMidMachine F desc ∅ useRand).runFrom (Z κ z) (bhMidInit ∅))).map
        (fun x => if x.2.earlyCorrupt then false else x.1) := by
    refine (PMF.map_bind _ _ _).trans ?_
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    dsimp only [μPre, PMF.map]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_apply, PMF.bind_const]
  refine hrhs.symm.trans (hm.symm.trans ((PMF.map_bind _ _ _).trans ?_))
  dsimp only [μPre]
  simp only [bhMidInit, ne_eq, not_true_eq_false, decide_false, Option.isNone_none,
    Bool.not_false, Bool.and_self, ↓reduceIte]
  let f : BHPreState (F.order desc) → PMF Bool := fun s =>
    (closeEval ((bhPreMachine F desc useRand).runFrom (Z κ z) s)).map
      fun x => if x.2.mid.earlyCorrupt then false else x.1
  have hflat : (((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun c =>
          PMF.pure ⟨a, b, c, bhMidInit ∅⟩).bind f) =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun c =>
            f ⟨a, b, c, bhMidInit ∅⟩ := by
    simp only [PMF.bind_bind, PMF.pure_bind]
  refine hflat.trans ?_
  dsimp only [f]
  have hddh (a b c : ZMod (F.order desc)) :
      (bhDDHDistinguisher F C₀ Z z κ desc (a • g) (b • g)
        (if useRand then c • g else (a * b) • g)).eval =
      (closeEval ((bhDDHMachine F desc ∅ (a • g) (b • g)
        (if useRand then c • g else (a * b) • g)).runFrom (Z κ z) {})).map
        (fun x => if x.2.aborted then false else x.1) := by
    simp only [bhDDHDistinguisher, hc0, decide_false, ne_eq, not_true_eq_false]
    exact (closeEval_bind _ _).trans (PMF.bind_congr_on_support _ _ _ fun _ _ => closeEval_pure _)
  cases useRand with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq,
      Game.withSetup_pure, eval_ddhRealExperiment]
    refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    refine (PMF.bind_congr_on_support _ _ _ fun c _ => ?_).trans (PMF.bind_const _ _)
    exact (pre_not_early_eq_ddh F desc a b c false (Z κ z)).trans (hddh a b c).symm
  | true =>
    simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure,
      eval_ddhRandomExperiment]
    refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_congr_on_support _ _ _ fun b _ =>
      PMF.bind_congr_on_support _ _ _ fun c _ => ?_
    exact (pre_not_early_eq_ddh F desc a b c true (Z κ z)).trans (hddh a b c).symm

/-- Concrete zero-slack DDH hop showing that the distinguishing advantage between
`bhMidMachine false` and `bhMidMachine true` under sampled auxiliary input `draw` is at most
`bhDDHDistinguisherSampled`. -/
private theorem advantage_bhMid_false_true_sampled_le_ddh (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z => ((bhMidMachine F (d κ) (C₀ κ) false).run (Z κ z)).eval)
      ((draw κ).eval.bind fun z => ((bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ) := by
  by_cases hc0 : C₀ κ = ∅
  · rw [hc0]
    let μ (u : Bool) : PMF (Bool × Bool) :=
      (draw κ).eval.bind fun z =>
        (closeEval ((bhMidMachine F (d κ) ∅ u).runFrom (Z κ z) (bhMidInit ∅))).map
          fun x => (x.1, x.2.earlyCorrupt)
    have hrun (u : Bool) :
        ((draw κ).eval.bind fun z => ((bhMidMachine F (d κ) ∅ u).run (Z κ z)).eval) =
          (μ u).map Prod.fst := by
      rw [PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
      change closeEval ((bhMidMachine F (d κ) ∅ u).link (Z κ z)) = _
      simp only [Machine.link, bhMidMachine, closeEval_bind, closeEval_sample, ProbComp.eval_pure,
        PMF.pure_bind, closeEval_map, PMF.map_comp]
      rfl
    have htrue : μ false (true, true) = μ true (true, true) := by
      simp only [μ, PMF.bind_apply]
      exact tsum_congr fun z => congrArg _ (bhMid_early_true_eq F (d κ) (Z κ z))
    have hmap (u : Bool) :
        (μ u).map (fun x => if x.2 then false else x.1) =
          if u then
            F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ
          else
            F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ := by
      rw [PMF.map_bind]
      have hmid : ((draw κ).eval.bind fun z =>
          ((closeEval ((bhMidMachine F (d κ) ∅ u).runFrom (Z κ z) (bhMidInit ∅))).map
            fun x => (x.1, x.2.earlyCorrupt)).map (fun x => if x.2 then false else x.1)) =
          (draw κ).eval.bind fun z =>
            if u then
              F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ
            else
              F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ :=
        PMF.bind_congr_on_support _ _ _ fun z _ => by
          rw [PMF.map_comp]
          exact mid_abort_eq_ddh F d C₀ Z κ z hc0 u
      refine hmid.trans ?_
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq,
          Game.withSetup_pure, eval_ddhRealExperiment, bhDDHDistinguisherSampled,
          ProbComp.eval_bind]
        pmf_swap
      · simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure,
          eval_ddhRandomExperiment, bhDDHDistinguisherSampled, ProbComp.eval_bind]
        pmf_swap
    rw [hrun false, hrun true, advantage_fst_eq_of_snd_true_eq htrue]
    have hf := hmap false
    have ht := hmap true
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
    exact le_of_eq (congrArg₂ Game.advantage hf ht)
  · have heq :
        ((draw κ).eval.bind fun z => ((bhMidMachine F (d κ) (C₀ κ) false).run (Z κ z)).eval) =
        ((draw κ).eval.bind fun z => ((bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)).eval) :=
      PMF.bind_congr_on_support _ _ _ fun z _ => bhMid_nonempty_eq F (d κ) (C₀ κ) hc0 (Z κ z)
    rw [heq, Game.advantage_self]
    exact zero_le

/-- Original result in this library's model: concrete zero-slack DDH hybrid bound under sampled
auxiliary input `draw`, showing that replacing the Diffie–Hellman shared key in the real adaptive
execution of `bhOTPChannel F d` (against `adaptiveDummyAdversary C₀`) by an independent uniform
group element (`bhMidMachine ... true`) changes the environment's output probability by at most
the concrete DDH advantage of `bhDDHDistinguisherSampled F C₀ Z draw`. -/
theorem advantage_bhReal_bhMid_true_sampled_le_ddh (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (adaptiveExec .adaptive (bhOTPChannel F d)
            (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          ((bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ) := by
  have heq : ((draw κ).eval.bind fun z =>
      (adaptiveExec .adaptive (bhOTPChannel F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval) =
      (draw κ).eval.bind fun z => ((bhMidMachine F (d κ) (C₀ κ) false).run (Z κ z)).eval :=
    PMF.bind_congr_on_support _ _ _ fun z _ => eval_bhReal_eq_bhMid_false F d C₀ Z κ z
  rw [heq]
  exact advantage_bhMid_false_true_sampled_le_ddh F d C₀ Z draw κ

/-- Original result in this library's model: concrete zero-slack DDH hybrid bound showing that
replacing the Diffie–Hellman shared key in the real adaptive execution of `bhOTPChannel F d`
(against `adaptiveDummyAdversary C₀`) by an independent uniform group element (`bhMidMachine ...
true`) changes the environment's output probability by at most the concrete DDH advantage of
`bhDDHDistinguisher F C₀ Z z`. -/
theorem advantage_bhReal_bhMid_true_le_ddh (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
        (adaptiveExec .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval
        ((bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)).eval ≤
      Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ) := by
  have h := advantage_bhReal_bhMid_true_sampled_le_ddh F d C₀ Z (fun _ => pure z) κ
  simpa only [ProbComp.eval_pure, PMF.pure_bind, PrimeOrderGroupFamily.ddhRealGame_eq,
    PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
    eval_ddhRandomExperiment, bhDDHDistinguisherSampled, ProbComp.eval_bind] using h

end Cslib.Crypto.Protocols.UC
