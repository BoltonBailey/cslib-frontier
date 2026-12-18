/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.OneMoreGapDH
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `C = {1}` One-More Gap Diffie–Hellman Reduction for `2HashDH` UC OPRF

Constructs the explicit reduction `oprfOMGapDHRed` from any environment triggering `FlagBad` in
`unifiedStep F outBits κ {1} d k false` (corrupted client, honest server) to a word-level
`OneMoreGapDHAdversary` over `DecodablePrimeOrderGroupFamily`, and proves tight concrete bounds on
`oprfBadGame` and real-vs-ideal UC distinguishing advantage
(`advantage_oprf_corruptClient_le_oneMoreGapDH` and
`advantage_oprf_sampled_corruptClient_le_oneMoreGapDH`).

The reduction answers each fresh same-group `H₁(d, x)` query via `queryOMChallenge`, each admitted
`deliverToServer` request via `queryOMDHEval` (matching `serverUsed < allowed`), and each fresh
`H₂(x, u)` query via `queryOMDDH`. Whenever `FlagBad` fires (`allowed ≤ used` on a fresh valid
`(x, k • H₁(d, x))` query), the recorded claim list contains `used + 1 > serverUsed = evalCount`
distinct valid challenge-index pairs; `oprfOMStep` freezes immediately on `st.won = true` so
`evalCount` never advances afterward.

Uniform strict oracle-PPT certification of `oprfOMGapDHRed` and the asymptotic `OneMoreGapDH`
theorem live in `OneMoreGapDHPPT.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.OMRedState`, `Cslib.Crypto.Protocols.UC.OPRF.ensureOMH1`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfOMROStep`, `Cslib.Crypto.Protocols.UC.OPRF.oprfOMStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfOMGapDHRed`: explicit `C = {1}` One-More Gap-DH reduction.
* `Cslib.Crypto.Protocols.UC.OPRF.OMReplyInv`: reply-fit state invariant for `oprfOMStep` against
  arbitrary external oracles.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_oprfOMGapDHRed`: every `q`-query-bounded absorbed
  execution yields a `2 * q`-query `OneMoreGapDH` adversary.
* `Cslib.Crypto.Protocols.UC.OPRF.isCostBounded_omDHEval_oprfOMGapDHRed`: every `q`-query-bounded
  absorbed execution makes at most `q` `.dhEval` oracle calls.
* `Cslib.Crypto.Protocols.UC.OPRF.succProbability_oprfBadGame_corruptClient_le_oneMoreGapDH`,
  `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_corruptClient_le_oneMoreGapDH`,
  `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_sampled_corruptClient_le_oneMoreGapDH`: concrete
  `C = {1}` One-More Gap-DH bounds on `oprfBadGame` and real-vs-ideal UC distinguishing advantage.

All definitions and theorems here are original formalizations for this library's pull-based
programmable-RO UC word model (building on `RealUnified.lean`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### `C = {1}` One-More Gap-DH reduction -/

/-- State of the `C = {1}` One-More Gap-DH reduction handler `oprfOMStep`. -/
structure OMRedState : Type where
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Ideal OPRF ticket counter consumed on valid corrupted-client `H₂` queries. -/
  used : ℕ := 0
  /-- Number of blinded requests answered by the honest server (`dhEval` calls made). -/
  serverUsed : ℕ := 0
  /-- Outgoing honest-server response word. -/
  resp : Option (List Bool) := none
  /-- Next chronological challenge index to allocate on a fresh `H₁(d, x)` query. -/
  nextIdx : ℕ := 0
  /-- Same-group `H₁(d, x)` table mapping `x ↦ (challengeIndex, challengeWord)`. -/
  h1 : List (List Bool × (ℕ × List Bool)) := []
  /-- Lazy off-group `H₁(d', x)` cache (`(encDesc d', x) ↦ w`). -/
  h1Other : List ((List Bool × List Bool) × List Bool) := []
  /-- Direct `H₂(x, u)` digest cache. -/
  h2 : List ((List Bool × List Bool) × ℕ) := []
  /-- Collected valid `(challengeIndex, dhWord)` claims. -/
  solved : List OneMoreGapDHClaim := []
  /-- Freeze latch set once `FlagBad` fires (`allowed ≤ used` on a fresh valid `H₂` pair). -/
  won : Bool := false
  /-- Lazy honest-server `foprf` random-function table (`x ↦ y`). -/
  table : List (List Bool × ℕ) := []
  deriving DecidableEq, Repr

/-- Ensure `x` has a challenge index and encoded group word in `h1`, requesting a fresh
`.challenge` word from the `OneMoreGapDHOp` oracle if absent. -/
@[expose] noncomputable def ensureOMH1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (nextIdx : ℕ) (h1 : List (List Bool × (ℕ × List Bool))) :
    FunctionOracleComp OneMoreGapDHOp ((ℕ × List Bool) × ℕ × List (List Bool × (ℕ × List Bool))) :=
  match h1.lookup x with
  | some p => pure (p, nextIdx, h1)
  | none => do
    let w ← queryOMChallenge (F.elemLenBound d)
    return ((nextIdx, w), nextIdx + 1, (x, (nextIdx, w)) :: h1)

/-- Random-oracle transition step of the `C = {1}` One-More Gap-DH reduction. -/
@[expose] noncomputable def oprfOMROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (roQ : OPRFROQuery F) (st : OMRedState) :
    FunctionOracleComp OneMoreGapDHOp (OPRFROValue × OMRedState) :=
  let κ := inp.secParam
  let d := inp.groupParameters
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then do
      let ((_, w), nextIdx', h1') ← ensureOMH1 F d x st.nextIdx st.h1
      return (.groupElem w, { st with nextIdx := nextIdx', h1 := h1' })
    else do
      let (w, ho') ← ProbOracleComp.sample (stepH1OtherList F κ d' x st.h1Other)
      return (.groupElem w, { st with h1Other := ho' })
  | .hashOut x u => match st.h2.lookup (x, u) with
    | some y => pure (.digest y, st)
    | none => do
      let ((idx, hWord), nextIdx', h1') ← ensureOMH1 F d x st.nextIdx st.h1
      let isDH ← queryOMDDH hWord u
      if isDH && F.isElem (d, u) then
        if st.used < st.allowed then do
          let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ x st.table)
          return (.digest y, { st with
            used := st.used + 1, nextIdx := nextIdx', h1 := h1',
            h2 := ((x, u), y) :: st.h2, solved := ⟨idx, u⟩ :: st.solved, table := tab' })
        else do
          let y ← ProbOracleComp.sample (dyadicSample outBits κ)
          return (.digest y, { st with
            nextIdx := nextIdx', h1 := h1', h2 := ((x, u), y) :: st.h2,
            solved := ⟨idx, u⟩ :: st.solved, won := true })
      else do
        let y ← ProbOracleComp.sample (dyadicSample outBits κ)
        return (.digest y, { st with
          nextIdx := nextIdx', h1 := h1', h2 := ((x, u), y) :: st.h2 })

/-- Stateful handler simulating `unifiedStep F outBits κ {1} d k false` against the interactive
`OneMoreGapDHOp` oracle, freezing immediately once `st.won = true`. -/
@[expose] noncomputable def oprfOMStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT OMRedState (FunctionOracleComp OneMoreGapDHOp) (OPRFExecSpec F q) :=
  fun q st =>
    let κ := inp.secParam
    let d := inp.groupParameters
    if st.won then pure (oprfDummyReply F d q, st)
    else match q with
    | .inl (i, x) =>
      if i = 1 then pure (none, st)
      else match x with
        | .params => pure (some (.params d), st)
        | .allow => pure (none, { st with allowed := st.allowed + 1 })
        | .serverEval msg => do
          let (_, nextIdx', h1') ← ensureOMH1 F d msg st.nextIdx st.h1
          let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
          return (some (.value y), { st with nextIdx := nextIdx', h1 := h1', table := tab' })
        | .eval _ | .poll => pure (none, st)
    | .inr (.inl _) => pure (.inl none, st)
    | .inr (.inr (.inl netQ)) => match netQ with
      | .readParams => pure (.inr (.inl (.params d)), st)
      | .readBlinded => pure (.inr (.inl (.msg none)), st)
      | .readResponse => pure (.inr (.inl (.msg st.resp)), st)
      | .deliverToServer a =>
        if decide (st.serverUsed < st.allowed) && F.isElem (d, a) then do
          let w ← queryOMDHEval (F.elemLenBound d) a
          return (.inr (.inl .ack),
            { st with resp := some w, serverUsed := st.serverUsed + 1 })
        else pure (.inr (.inl .ack), st)
      | .deliverToClient _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl (i, roQ)))) =>
      if i = 1 then do
        let (v, st') ← oprfOMROStep F outBits inp roQ st
        return (.inr (.inr (.inl (some v))), st')
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr roQ))) => do
      let (v, st') ← oprfOMROStep F outBits inp roQ st
      return (.inr (.inr (.inr v)), st')

/-- Explicit `C = {1}` One-More Gap-DH reduction adversary from `(A, Z, draw)`. -/
@[expose] noncomputable def oprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) : F.OneMoreGapDHAdversary := fun inp => do
  let z ← ProbOracleComp.sample (draw inp.secParam)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (oprfOMStep F outBits inp))
    (absorbAdversary {1} A Z inp.secParam z)).run {}
  return res.2.solved

/-! ### Explicit query-budget bounds on `oprfOMGapDHRed` -/

private theorem isCostBounded_sample_bind {cost : OneMoreGapDHOp × List Bool → ℕ}
    {α β : Type} {P : ProbComp α} {k : α → FunctionOracleComp OneMoreGapDHOp β} {n : ℕ}
    (hk : ∀ a, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (k a) n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (ProbOracleComp.sample P >>= k) n := by
  rw [← Nat.zero_add n]
  exact (ProbOracleComp.isCostBounded_sample cost P).bind hk

private theorem isCostBounded_ensureOMH1 {cost : OneMoreGapDHOp × List Bool → ℕ} {cCh : ℕ}
    (hCh : ∀ w, cost (.challenge, w) ≤ cCh) (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (nextIdx : ℕ) (h1 : List (List Bool × (ℕ × List Bool))) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (ensureOMH1 F d x nextIdx h1) cCh := by
  unfold ensureOMH1
  cases h1.lookup x with
  | some _ => exact OracleComp.IsCostBounded.pure _ cCh
  | none =>
    rw [← Nat.add_zero cCh]
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
        (Sum.inr (OneMoreGapDHOp.challenge, []))).mono (hCh []))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem isCostBounded_oprfOMROStep {cost : OneMoreGapDHOp × List Bool → ℕ} {cCh cDDH : ℕ}
    (hCh : ∀ w, cost (.challenge, w) ≤ cCh) (hDDH : ∀ w, cost (.ddh, w) ≤ cDDH)
    (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (roQ : OPRFROQuery F) (st : OMRedState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (oprfOMROStep F outBits inp roQ st) (cCh + cDDH) := by
  cases roQ with
  | hashGroup d' x =>
    dsimp only [oprfOMROStep]; split_ifs
    · exact ((isCostBounded_ensureOMH1 hCh F inp.groupParameters x st.nextIdx st.h1).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ (cCh + cDDH)
  | hashOut x u =>
    dsimp only [oprfOMROStep]
    cases st.h2.lookup (x, u) with
    | some _ => exact OracleComp.IsCostBounded.pure _ (cCh + cDDH)
    | none =>
      refine ((isCostBounded_ensureOMH1 hCh F inp.groupParameters x st.nextIdx st.h1).bind fun p =>
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
            (Sum.inr (OneMoreGapDHOp.ddh, encDDHOracleQuery ⟨p.1.2, u⟩))).mono (hDDH _))).bind
          fun _ => by
            split_ifs <;> exact isCostBounded_sample_bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem isCostBounded_oprfOMStep {cost : OneMoreGapDHOp × List Bool → ℕ}
    {cCh cDH cDDH B : ℕ}
    (hCh : ∀ w, cost (.challenge, w) ≤ cCh) (hDH : ∀ w, cost (.dhEval, w) ≤ cDH)
    (hDDH : ∀ w, cost (.ddh, w) ≤ cDDH) (hB1 : cCh + cDDH ≤ B) (hB2 : cDH ≤ B)
    (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : OMRedState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (oprfOMStep F outBits inp q st) B := by
  unfold oprfOMStep; dsimp only
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ B
  · rcases q with ⟨i, x⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
    · dsimp only; split_ifs
      · exact OracleComp.IsCostBounded.pure _ B
      · cases x with
        | serverEval msg =>
          exact ((isCostBounded_ensureOMH1 hCh F inp.groupParameters msg st.nextIdx st.h1).bind
            fun _ => isCostBounded_sample_bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact OracleComp.IsCostBounded.pure _ B
    · exact OracleComp.IsCostBounded.pure _ B
    · cases nq with
      | deliverToServer a =>
        dsimp only; split_ifs
        · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
              (Sum.inr (OneMoreGapDHOp.dhEval, a))).mono (hDH a))).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        · exact OracleComp.IsCostBounded.pure _ B
      | _ => exact OracleComp.IsCostBounded.pure _ B
    · dsimp only; split_ifs
      · exact ((isCostBounded_oprfOMROStep hCh hDDH F outBits inp roQ st).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · exact OracleComp.IsCostBounded.pure _ B
    · exact ((isCostBounded_oprfOMROStep hCh hDDH F outBits inp roQ st).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Each UC query handled by `oprfOMGapDHRed` issues at most `2` `OneMoreGapDHOp` oracle calls
(at most `1` `.challenge` + `1` `.ddh` on `H₂`, or `1` `.dhEval` on `deliverToServer`), so a
`q`-query-bounded absorbed execution yields a `2 * q`-query `OneMoreGapDH` adversary. -/
theorem isQueryBounded_oprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary {1} A Z inp.secParam z).IsQueryBounded q) :
    (oprfOMGapDHRed F outBits A Z draw inp).IsQueryBounded (2 * q) := by
  unfold oprfOMGapDHRed
  refine isCostBounded_sample_bind fun z => ?_
  have h2q : OracleComp.IsCostBounded (Sum.elim (fun _ => 0)
      (fun _ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) => 2))
      (absorbAdversary {1} A Z inp.secParam z) (2 * q) :=
    (((hQ z).add (hQ z)).of_le (fun req => by cases req <;> simp)).mono (by omega)
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) => 2)
    (cost' := fun _ : OneMoreGapDHOp × List Bool => 1)
    (fun req st => isCostBounded_oprfOMStep (cCh := 1) (cDH := 1) (cDDH := 1) (B := 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (by decide) (by decide)
      F outBits inp req st) h2q ({} : OMRedState)
  rw [← Nat.add_zero (2 * q)]
  exact hrun.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Each UC query handled by `oprfOMGapDHRed` issues at most `1` `.dhEval` query, so a
`q`-query-bounded absorbed execution makes at most `q` `.dhEval` calls in total. -/
theorem isCostBounded_omDHEval_oprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary {1} A Z inp.secParam z).IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) omDHEvalCost)
      (oprfOMGapDHRed F outBits A Z draw inp) q := by
  unfold oprfOMGapDHRed
  refine isCostBounded_sample_bind fun z => ?_
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) => 1)
    (cost' := omDHEvalCost)
    (fun req st => isCostBounded_oprfOMStep (cCh := 0) (cDH := 1) (cDDH := 0) (B := 1)
      (fun _ => by simp [omDHEvalCost]) (fun _ => by simp [omDHEvalCost])
      (fun _ => by simp [omDHEvalCost]) (by decide) (by decide)
      F outBits inp req st) (hQ z) ({} : OMRedState)
  rw [← Nat.add_zero q]
  exact hrun.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-! ### Reply-fit invariant for `oprfOMStep` (arbitrary external oracle) -/

/-- Reply-fit invariant on `OMRedState` ensuring every reply produced by `oprfOMStep` against any
external oracle satisfies `OPRFReplyFits`. -/
structure OMReplyInv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (B : ℕ) (st : OMRedState) : Prop where
  /-- Any stored outgoing server response fits in `B` bits. -/
  resp : ∀ w, st.resp = some w → w.length ≤ B
  /-- Any cached same-group `H₁(d, x)` image fits in `B` bits. -/
  h1 : ∀ x idx w, (x, (idx, w)) ∈ st.h1 → w.length ≤ B
  /-- Any cached off-group `H₁(d', x)` image fits in `F.elemLenBound d'`. -/
  h1Other : ∀ d' x w, ((F.encDesc d', x), w) ∈ st.h1Other → w.length ≤ F.elemLenBound d'
  /-- Any cached `H₂(x, u)` digest has binary length at most `outBits κ`. -/
  h2 : ∀ p y, (p, y) ∈ st.h2 → (encNat y).length ≤ outBits κ
  /-- Any cached ideal table digest has binary length at most `outBits κ`. -/
  table : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits κ

/-- The empty `OMRedState` satisfies `OMReplyInv`. -/
theorem omReplyInv_empty (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ B : ℕ) :
    OMReplyInv F outBits κ B {} :=
  ⟨fun _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h,
   fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

private theorem mem_support_ensureOMH1_fits {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {B : ℕ} (hB : F.elemLenBound d ≤ B) {x : List Bool} {nextIdx : ℕ}
    {h1 : List (List Bool × (ℕ × List Bool))}
    (hh1 : ∀ x' idx' w', (x', (idx', w')) ∈ h1 → w'.length ≤ B)
    {ExtState : Type} (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {p : ℕ × List Bool} {nextIdx' : ℕ}
    {h1' : List (List Bool × (ℕ × List Bool))} {ext' : ExtState}
    (hm : ((p, nextIdx', h1'), ext') ∈
      (ProbOracleComp.runWith oracle (ensureOMH1 F d x nextIdx h1) ext).support) :
    p.2.length ≤ B ∧ (∀ x' idx' w', (x', (idx', w')) ∈ h1' → w'.length ≤ B) := by
  simp only [ensureOMH1] at hm
  cases hlu : h1.lookup x with
  | some p₀ =>
    simp only [hlu, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨hh1 x p.1 p.2 (mem_of_lookup_eq_some hlu), hh1⟩
  | none =>
    simp only [hlu, queryOMChallenge, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
      Prod.map, id_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨w, ext1⟩, -, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hw : (List.take (F.elemLenBound d) w).length ≤ B :=
      (List.length_take_le _ _).trans hB
    exact ⟨hw, fun x' idx' w' hmem =>
      (List.mem_cons.mp hmem).elim (by rintro ⟨⟩; exact hw) (hh1 x' idx' w')⟩

private theorem omROStep_support_replyFits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ}
    {inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily} {B : ℕ}
    (hB : F.elemLenBound inp.groupParameters ≤ B)
    (roQ : OPRFROQuery F) (st : OMRedState) (hst : OMReplyInv F outBits inp.secParam B st)
    (hq : match roQ with | .hashGroup d' _ => F.elemLenBound d' ≤ B | _ => True)
    {ExtState : Type} (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {x : (OPRFROValue × OMRedState) × ExtState}
    (hx : x ∈ (ProbOracleComp.runWith oracle (oprfOMROStep F outBits inp roQ st) ext).support) :
    OMReplyInv F outBits inp.secParam B x.1.2 ∧
      (match x.1.1 with
        | .groupElem w => w.length ≤ B
        | .digest y => (encNat y).length ≤ outBits inp.secParam) := by
  cases roQ with
  | hashGroup d' m =>
    simp only [oprfOMROStep] at hx; split_ifs at hx
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨p, nextIdx', h1'⟩, ext1⟩, hm, rfl⟩
      obtain ⟨hw, hh1'⟩ := mem_support_ensureOMH1_fits hB hst.h1 oracle ext hm
      exact ⟨⟨hst.resp, hh1', hst.h1Other, hst.h2, hst.table⟩, hw⟩
    · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨w, ho'⟩, hm, rfl⟩
      obtain ⟨hw, hho'⟩ := mem_support_stepH1OtherList_fits hst.h1Other hm
      exact ⟨⟨hst.resp, hst.h1, hho', hst.h2, hst.table⟩, hw.trans hq⟩
  | hashOut m u =>
    simp only [oprfOMROStep] at hx
    cases hlu : st.h2.lookup (m, u) with
    | some y =>
      supp_cases hx [hlu, runWith_norm]
      exact ⟨hst, hst.h2 (m, u) y (mem_of_lookup_eq_some hlu)⟩
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨⟨p, nextIdx', h1'⟩, ext1⟩, hm, ⟨isDH, ext2⟩, -, hrest⟩
      obtain ⟨_, hh1'⟩ := mem_support_ensureOMH1_fits hB hst.h1 oracle ext hm
      split_ifs at hrest
      · supp_cases hrest [runWith_norm, pmf_norm] with ⟨⟨y, tab'⟩, htab, rfl⟩
        obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst.table htab
        exact ⟨⟨hst.resp, hh1', hst.h1Other,
          fun p' y' hmem => (List.mem_cons.mp hmem).elim (by rintro ⟨⟩; exact hy) (hst.h2 p' y'),
          htab'⟩, hy⟩
      all_goals
        supp_cases hrest [runWith_norm, pmf_norm] with ⟨y, hy0, rfl⟩
        have hy := mem_support_dyadicSample_length outBits inp.secParam hy0
        exact ⟨⟨hst.resp, hh1', hst.h1Other,
          fun p' y' hmem => (List.mem_cons.mp hmem).elim (by rintro ⟨⟩; exact hy) (hst.h2 p' y'),
          hst.table⟩, hy⟩

/-- Every step of `oprfOMStep` against an arbitrary external oracle preserves `OMReplyInv` and
produces a reply satisfying `OPRFReplyFits`. -/
theorem omStep_support_replyFits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ}
    {inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily} {B : ℕ}
    (hB : F.elemLenBound inp.groupParameters ≤ B)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OMRedState) (hst : OMReplyInv F outBits inp.secParam B st)
    (hq : OPRFQueryElemBound F B q)
    {ExtState : Type} (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {rep : OPRFExecSpec F q} {st' : OMRedState} {ext' : ExtState}
    (hx : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle
      (oprfOMStep F outBits inp q st) ext).support) :
    OMReplyInv F outBits inp.secParam B st' ∧
      OPRFReplyFits F inp.groupParameters B (outBits inp.secParam) q rep := by
  suffices ∀ {x : (OPRFExecSpec F q × OMRedState) × ExtState},
      x ∈ (ProbOracleComp.runWith oracle (oprfOMStep F outBits inp q st) ext).support →
      OMReplyInv F outBits inp.secParam B x.1.2 ∧
        OPRFReplyFits F inp.groupParameters B (outBits inp.secParam) q x.1.1 from this hx
  intro x hx
  simp only [oprfOMStep] at hx
  split_ifs at hx
  · supp_cases hx [runWith_norm]
    exact ⟨hst, oprfReplyFits_dummy F inp.groupParameters B (outBits inp.secParam) q⟩
  · rcases q with ⟨i, qi⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
    · dsimp only at hx
      split_ifs at hx
      · supp_cases hx [runWith_norm]
        exact ⟨hst, trivial⟩
      · cases qi with
        | serverEval msg =>
          supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm] with
            ⟨⟨⟨p, nextIdx', h1'⟩, ext1⟩, hm, ⟨y, tab'⟩, htab, rfl⟩
          obtain ⟨_, hh1'⟩ := mem_support_ensureOMH1_fits hB hst.h1 oracle ext hm
          obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst.table htab
          exact ⟨⟨hst.resp, hh1', hst.h1Other, hst.h2, htab'⟩, hy⟩
        | _ =>
          supp_cases hx [runWith_norm]
          first | exact ⟨hst, rfl⟩ | exact ⟨{ hst with }, trivial⟩
    · supp_cases hx [runWith_norm]
      exact ⟨hst, trivial⟩
    · cases nq with
      | readResponse =>
        supp_cases hx [runWith_norm]
        exact ⟨hst, by cases hr : st.resp with | none => trivial | some w => exact hst.resp w hr⟩
      | deliverToServer a =>
        dsimp only at hx
        split_ifs at hx
        · supp_cases hx [queryOMDHEval, runWith_norm, pmf_norm] with ⟨⟨w, ext1⟩, -, rfl⟩
          have hw : (List.take (F.elemLenBound inp.groupParameters) w).length ≤ B :=
            (List.length_take_le _ _).trans hB
          refine ⟨⟨fun _ heq => ?_, hst.h1, hst.h1Other, hst.h2, hst.table⟩, trivial⟩
          cases heq
          exact hw
        · supp_cases hx [runWith_norm]
          exact ⟨hst, trivial⟩
      | _ =>
        supp_cases hx [runWith_norm]
        first | exact ⟨hst, rfl⟩ | exact ⟨hst, trivial⟩
    · dsimp only at hx
      split_ifs at hx
      · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
          ⟨⟨⟨v, st'⟩, ext1⟩, hro, rfl⟩
        obtain ⟨hst', hv⟩ := omROStep_support_replyFits hB roQ st hst
          (by cases roQ <;> exact hq) oracle ext hro
        exact ⟨hst', by cases v <;> exact hv⟩
      · supp_cases hx [runWith_norm]
        exact ⟨hst, trivial⟩
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨v, st'⟩, ext1⟩, hro, rfl⟩
      obtain ⟨hst', hv⟩ := omROStep_support_replyFits hB roQ st hst
        (by cases roQ <;> exact hq) oracle ext hro
      exact ⟨hst', by cases v <;> exact hv⟩

/-! ### Exact coupling between `unifiedStep ... {1}` and `oprfOMStep` -/

private noncomputable def elemUnit (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) : (ZMod (F.order d))ˣ :=
  letI := Classical.propDecidable
  if hex : ∃ u : (ZMod (F.order d))ˣ, h = u • F.generator d then hex.choose else 1

private theorem elemUnit_smul_gen (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) : elemUnit F d (u • F.generator d) = u := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hex : ∃ u' : (ZMod (F.order d))ˣ, u • F.generator d = u' • F.generator d := ⟨u, rfl⟩
  simp only [elemUnit, dite_eq_left hex]
  have hspec := hex.choose_spec
  simp only [Units.smul_def] at hspec
  have hsub : ((u : ZMod (F.order d)) - (hex.choose : ZMod (F.order d))) • F.generator d = 0 := by
    rw [sub_smul, hspec, sub_self]
  have heq : (u : ZMod (F.order d)) = (hex.choose : ZMod (F.order d)) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (F.generator_ne_zero d))
  exact Units.ext heq.symm

private noncomputable def omStateProj (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (state : OMRedState × F.OneMoreGapDHState d) : UnifiedState F d × Bool :=
  let st := state.1
  let om := state.2
  ({ allowed := st.allowed, used := st.used, serverUsed := st.serverUsed,
     pending := none, resp := st.resp, ready := none,
     h1 := fun x => (st.h1.lookup x).bind fun p => (om.challenges[p.1]?).map (elemUnit F d),
     h1Other := lookupH1Other F st.h1Other,
     h2 := fun p => st.h2.lookup p,
     table := lookupTab st.table },
   st.won)

private structure OMInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (k : ZMod (F.order d))
    (state : OMRedState × F.OneMoreGapDHState d) : Prop where
  nextIdx_eq : state.1.nextIdx = state.2.challenges.length
  evalCount_eq : state.2.evalCount = state.1.serverUsed
  serverUsed_le : state.1.serverUsed ≤ state.1.allowed
  challenges_unit : ∀ h ∈ state.2.challenges, ∃ u : (ZMod (F.order d))ˣ, h = u • F.generator d
  h1_valid : ∀ x idx w, (x, (idx, w)) ∈ state.1.h1 →
    idx < state.2.challenges.length ∧
      (state.2.challenges[idx]?).map (F.encode d) = some w
  h1_keys_nodup : (state.1.h1.map Prod.fst).Nodup
  h1_idxs_nodup : (state.1.h1.map fun e => e.2.1).Nodup
  used_eq : state.1.won = false →
    state.1.used = state.1.solved.length ∧ state.1.used ≤ state.1.allowed
  solved_nodup : (state.1.solved.map OneMoreGapDHClaim.challengeIndex).Nodup
  solved_valid : ∀ c ∈ state.1.solved, ∃ x w h,
    state.1.h1.lookup x = some (c.challengeIndex, w) ∧
    state.2.challenges[c.challengeIndex]? = some h ∧
    c.dhWord = F.encode d (k • h) ∧
    (state.1.h2.lookup (x, c.dhWord)).isSome = true
  won_accept : state.1.won = true → F.oneMoreGapDHAccept d k state.2 state.1.solved = true

private theorem omInv_empty (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) : OMInv F d k ({}, {}) :=
  { nextIdx_eq := rfl
    evalCount_eq := rfl
    serverUsed_le := Nat.zero_le 0
    challenges_unit := fun _ h => by simp at h
    h1_valid := fun _ _ _ h => by simp at h
    h1_keys_nodup := List.nodup_nil
    h1_idxs_nodup := List.nodup_nil
    used_eq := fun _ => ⟨rfl, Nat.zero_le 0⟩
    solved_nodup := List.nodup_nil
    solved_valid := fun _ h => by simp at h
    won_accept := fun h => by simp at h }

private theorem lookup_unique_of_idxs_nodup {h1 : List (List Bool × (ℕ × List Bool))}
    (hnodup : (h1.map fun e => e.2.1).Nodup) {x₁ x₂ : List Bool} {idx : ℕ} {w₁ w₂ : List Bool}
    (h₁ : h1.lookup x₁ = some (idx, w₁)) (h₂ : h1.lookup x₂ = some (idx, w₂)) : x₁ = x₂ := by
  have hmem : ∀ {l : List (List Bool × (ℕ × List Bool))}, (l.map fun e => e.2.1).Nodup →
      ∀ {e₁ e₂}, e₁ ∈ l → e₂ ∈ l → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
    intro l hl
    induction l with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at hl ⊢
      rintro e₁ e₂ (rfl | h1) (rfl | h2) heq
      · rfl
      · exact absurd ⟨e₂, h2, heq.symm⟩ hl.1
      · exact absurd ⟨e₁, h1, heq⟩ hl.1
      · exact ih hl.2 h1 h2 heq
  exact congrArg Prod.fst (hmem hnodup (mem_of_lookup_eq_some h₁) (mem_of_lookup_eq_some h₂) rfl)

private theorem lookup_isSome_cons_of_isSome {K V : Type} [BEq K] [LawfulBEq K]
    {l : List (K × V)} {k k' : K} {v : V} (h : (l.lookup k').isSome = true) :
    (((k, v) :: l).lookup k').isSome = true := by
  classical
  by_cases heq : k' = k
  · subst heq; simp [List.lookup]
  · simp [List.lookup, beq_false_of_ne heq, h]

private theorem omInv_with_h1Other {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {st : OMRedState} {om : F.OneMoreGapDHState d}
    (hinv : OMInv F d k (st, om)) (ho : List ((List Bool × List Bool) × List Bool)) :
    OMInv F d k ({ st with h1Other := ho }, om) :=
  { hinv with }

private theorem omInv_with_table {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {st : OMRedState} {om : F.OneMoreGapDHState d}
    (hinv : OMInv F d k (st, om)) (tab : List (List Bool × ℕ)) :
    OMInv F d k ({ st with table := tab }, om) :=
  { hinv with }

private theorem omInv_after_ensureOMH1 {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {st : OMRedState} {om : F.OneMoreGapDHState d}
    (hinv : OMInv F d k (st, om)) (x : List Bool)
    {p : ℕ × List Bool} {nextIdx' : ℕ} {h1' : List (List Bool × (ℕ × List Bool))}
    {om' : F.OneMoreGapDHState d}
    (hm : ((p, nextIdx', h1'), om') ∈
      (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
        (ensureOMH1 F d x st.nextIdx st.h1) om).support) :
    OMInv F d k ({ st with nextIdx := nextIdx', h1 := h1' }, om') ∧
      h1'.lookup x = some p ∧
      ∃ h : F.Carrier d, om'.challenges[p.1]? = some h ∧ p.2 = F.encode d h ∧
        ∃ u : (ZMod (F.order d))ˣ, h = u • F.generator d := by
  simp only [ensureOMH1] at hm
  cases hlu : st.h1.lookup x with
  | some p₀ =>
    simp only [hlu, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨hlt, hget⟩ := hinv.h1_valid x p.1 p.2 (mem_of_lookup_eq_some hlu)
    have hch : om'.challenges[p.1]? = some om'.challenges[p.1] := List.getElem?_eq_getElem hlt
    rw [hch, Option.map_some, Option.some.injEq] at hget
    exact ⟨hinv, hlu, om'.challenges[p.1], hch, hget.symm,
      hinv.challenges_unit _ (List.getElem_mem hlt)⟩
  | none =>
    simp only [hlu, ProbOracleComp.runWith_bind, F.runWith_queryOMChallenge d k le_rfl,
      ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨u, -, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hnext := hinv.nextIdx_eq
    dsimp only at hnext
    have hlen : (om.challenges ++ [u • F.generator d]).length = st.nextIdx + 1 := by
      simp [hnext]
    have hget_last : (om.challenges ++ [u • F.generator d])[st.nextIdx]? =
        some (u • F.generator d) := by
      rw [hnext, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have hget_old : ∀ {i : ℕ}, i < om.challenges.length →
        (om.challenges ++ [u • F.generator d])[i]? = om.challenges[i]? :=
      fun hi => List.getElem?_append_left hi
    have hnotmem_key : x ∉ st.h1.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨x', v'⟩, hm', rfl⟩
      have hne := List.lookup_eq_none_iff.mp hlu (x', v') hm'
      simp at hne
    have hnotmem_idx : st.nextIdx ∉ st.h1.map (fun e => e.2.1) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨x', idx', w'⟩, hm', hidx⟩
      have hlt := (hinv.h1_valid x' idx' w' hm').1
      dsimp only at hlt hidx; omega
    have hinv' : OMInv F d k
        ({ st with
            nextIdx := st.nextIdx + 1,
            h1 := (x, (st.nextIdx, F.encode d (u • F.generator d))) :: st.h1 },
         { om with challenges := om.challenges ++ [u • F.generator d] }) :=
      { nextIdx_eq := hlen.symm
        evalCount_eq := hinv.evalCount_eq
        serverUsed_le := hinv.serverUsed_le
        challenges_unit := fun h hm' => by
          rcases List.mem_append.mp hm' with hm' | hm'
          · exact hinv.challenges_unit h hm'
          · simp only [List.mem_singleton] at hm'; exact ⟨u, hm'⟩
        h1_valid := fun x' idx' w' hm' => by
          rcases List.mem_cons.mp hm' with hEq | hm'
          · rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
            rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
            exact ⟨by simp [hnext], by simp [hget_last]⟩
          · obtain ⟨hlt, hget⟩ := hinv.h1_valid x' idx' w' hm'
            dsimp only at hlt
            exact ⟨by simp; omega, by rw [hget_old hlt]; exact hget⟩
        h1_keys_nodup := List.nodup_cons.mpr ⟨hnotmem_key, hinv.h1_keys_nodup⟩
        h1_idxs_nodup := List.nodup_cons.mpr ⟨hnotmem_idx, hinv.h1_idxs_nodup⟩
        used_eq := hinv.used_eq
        solved_nodup := hinv.solved_nodup
        solved_valid := fun c hc => by
          obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv.solved_valid c hc
          have hlt_c := (hinv.h1_valid xc c.challengeIndex wc (mem_of_lookup_eq_some hlu_c)).1
          have hne_x : xc ≠ x := fun hEq => by subst hEq; simp [hlu] at hlu_c
          refine ⟨xc, wc, hc', ?_, by rw [hget_old hlt_c]; exact hget_c, hdh_c, hh2_c⟩
          simp [List.lookup, beq_false_of_ne hne_x, hlu_c]
        won_accept := fun hwon => by
          have hacc := (F.oneMoreGapDHAccept_eq_true_iff d k om st.solved).mp (hinv.won_accept hwon)
          refine (F.oneMoreGapDHAccept_eq_true_iff d k _ st.solved).mpr
            ⟨hacc.1, hacc.2.1, fun c hc => ?_⟩
          obtain ⟨h, hget, hdh⟩ := hacc.2.2 c hc
          have hlt : c.challengeIndex < om.challenges.length :=
            (List.getElem?_eq_some_iff.mp hget).1
          exact ⟨h, by rw [hget_old hlt]; exact hget, hdh⟩ }
    refine ⟨hinv', by simp [List.lookup], u • F.generator d, hget_last, rfl, u, rfl⟩

private theorem runWith_ensureOMH1_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (x : List Bool) (st : OMRedState) (om : F.OneMoreGapDHState d)
    (hinv : OMInv F d k (st, om)) :
    (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
        (ensureOMH1 F d x st.nextIdx st.h1) om).map (fun ((p, _, h1'), om') =>
          (elemUnit F d (om'.challenges[p.1]?.getD 0),
            fun x' => (h1'.lookup x').bind fun q => (om'.challenges[q.1]?).map (elemUnit F d))) =
      stepH1Fn F d x (omStateProj F d (st, om)).1.h1 := by
  classical
  simp only [ensureOMH1, stepH1Fn, omStateProj]
  cases hlu : st.h1.lookup x with
  | some p =>
    obtain ⟨hlt, _⟩ := hinv.h1_valid x p.1 p.2 (mem_of_lookup_eq_some hlu)
    have hget : om.challenges[p.1]? = some om.challenges[p.1] := List.getElem?_eq_getElem hlt
    have hlu' : (st.h1.lookup x).bind (fun p => (om.challenges[p.1]?).map (elemUnit F d)) =
        some (elemUnit F d om.challenges[p.1]) := by
      simp [hlu, hget]
    rw [RandomOracle.answer_of_some _ _ x _ hlu']
    simp [ProbOracleComp.runWith_pure, hget]
  | none =>
    have hlu' :
        (st.h1.lookup x).bind (fun p => (om.challenges[p.1]?).map (elemUnit F d)) = none := by
      simp [hlu]
    rw [RandomOracle.answer_of_none _ _ x hlu']
    simp only [ProbOracleComp.runWith_bind, F.runWith_queryOMChallenge d k le_rfl,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    congr 1
    funext u
    have hget_last : (om.challenges ++ [u • F.generator d])[st.nextIdx]? =
        some (u • F.generator d) := by
      rw [hinv.nextIdx_eq, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    refine congrArg PMF.pure (Prod.ext ?_ ?_)
    · dsimp only
      rw [hget_last, Option.getD_some, elemUnit_smul_gen]
    · funext x'
      by_cases hx : x' = x
      · subst hx; simp [List.lookup, hget_last, elemUnit_smul_gen]
      · simp only [List.lookup, beq_false_of_ne hx, Function.update_of_ne hx]
        cases hlu' : st.h1.lookup x' with
        | none => rfl
        | some q =>
          have hlt := (hinv.h1_valid x' q.1 q.2 (mem_of_lookup_eq_some hlu')).1
          simp [List.getElem?_append_left hlt]

private theorem closeTo_stepH1Fn_ensureOMH1_bind (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (x : List Bool) (st : OMRedState) (om : F.OneMoreGapDHState d)
    (hinv : OMInv F d k (st, om)) {γ : Type*}
    {k₁ : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) → PMF γ}
    {k₂ : ((ℕ × List Bool) × ℕ × List (List Bool × (ℕ × List Bool))) ×
      F.OneMoreGapDHState d → PMF γ} {ε : ℝ≥0∞}
    (hk : ∀ p nextIdx' h1' om' h (u : (ZMod (F.order d))ˣ),
      ((p, nextIdx', h1'), om') ∈
        (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
          (ensureOMH1 F d x st.nextIdx st.h1) om).support →
      om'.challenges[p.1]? = some h → p.2 = F.encode d h → h = u • F.generator d →
      CloseTo
        (k₁ (u, fun x' => (h1'.lookup x').bind fun q => (om'.challenges[q.1]?).map (elemUnit F d)))
        (k₂ ((p, nextIdx', h1'), om')) ε) :
    CloseTo ((stepH1Fn F d x (omStateProj F d (st, om)).1.h1).bind k₁)
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
        (ensureOMH1 F d x st.nextIdx st.h1) om).bind k₂) ε := by
  rw [← runWith_ensureOMH1_eq F d k x st om hinv, PMF.bind_map]
  refine CloseTo.bind_right _ fun ⟨⟨p, nextIdx', h1'⟩, om'⟩ hm => ?_
  obtain ⟨_, _, h, hget, hp2, u, hu⟩ := omInv_after_ensureOMH1 hinv x hm
  simpa only [Function.comp_def, hget, Option.getD_some, hu, elemUnit_smul_gen] using
    hk p nextIdx' h1' om' h u hm hget hp2 hu

private noncomputable def omStepEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (state : OMRedState × F.OneMoreGapDHState d) :
    PMF (OPRFExecSpec F q × (OMRedState × F.OneMoreGapDHState d)) :=
  (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
    (oprfOMStep F outBits (F.oneMoreGapDHPublicInput κ d k) q state.1) state.2).map
    fun ((r, st'), om') => (r, (st', om'))

private theorem omStepEval_won_stay (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (state : OMRedState × F.OneMoreGapDHState d) (hwon : state.1.won = true)
    {x : OPRFExecSpec F q × (OMRedState × F.OneMoreGapDHState d)}
    (hx : x ∈ (omStepEval F outBits κ d k q state).support) :
    x.2.1.won = true := by
  supp_cases hx [omStepEval, oprfOMStep, hwon, runWith_norm]
  exact hwon

private theorem omROStep_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (st : OMRedState) (om : F.OneMoreGapDHState d) (hinv : OMInv F d k (st, om))
    (hwon : st.won = false) {x : (OPRFROValue × OMRedState) × F.OneMoreGapDHState d}
    (hx : x ∈ (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
      (oprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d k) roQ st) om).support) :
    OMInv F d k (x.1.2, x.2) := by
  cases roQ with
  | hashGroup d' m =>
    simp only [oprfOMROStep] at hx
    split_ifs at hx
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨p, nextIdx', h1'⟩, om1⟩, hm, rfl⟩
      exact (omInv_after_ensureOMH1 hinv m hm).1
    · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨w, ho'⟩, -, rfl⟩
      exact omInv_with_h1Other hinv ho'
  | hashOut m u =>
    simp only [oprfOMROStep] at hx
    cases hlu : st.h2.lookup (m, u) with
    | some y =>
      supp_cases hx [hlu, runWith_norm]
      exact hinv
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, F.runWith_queryOMDDH, PMF.pure_bind,
        PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨⟨p, nextIdx', h1'⟩, om1⟩, hm, hrest⟩
      obtain ⟨hinv1, hlu_m, h, hget_h, hp2, u0, hu0⟩ := omInv_after_ensureOMH1 hinv m hm
      by_cases hcond : (F.ddhOraclePred d k p.2 u && F.isElem (d, u)) = true
      · have hu_eq : u = F.encode d (k • h) := by
          obtain ⟨U, hU1, hU2⟩ :=
            (F.ddhOraclePred_eq_true_iff d k p.2 u).mp ((Bool.and_eq_true _ _).mp hcond).1
          rw [hp2] at hU1
          rw [hU2, F.encode_injective d hU1.symm]
        have hnot_solved : p.1 ∉ st.solved.map OneMoreGapDHClaim.challengeIndex := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨c, hc, hidx⟩
          obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv1.solved_valid c hc
          rw [hidx] at hlu_c hget_c
          have hxe : xc = m := lookup_unique_of_idxs_nodup hinv1.h1_idxs_nodup hlu_c hlu_m
          have hhe : hc' = h := Option.some.inj (hget_c.symm.trans hget_h)
          subst hxe
          subst hhe
          rw [hdh_c, ← hu_eq, hlu] at hh2_c
          simp at hh2_c
        have hnodup' : ((⟨p.1, u⟩ :: st.solved).map OneMoreGapDHClaim.challengeIndex).Nodup :=
          List.nodup_cons.mpr ⟨hnot_solved, hinv1.solved_nodup⟩
        have hvalid' : ∀ y : ℕ, ∀ c ∈ (⟨p.1, u⟩ :: st.solved), ∃ x' w' h',
            h1'.lookup x' = some (c.challengeIndex, w') ∧
            om1.challenges[c.challengeIndex]? = some h' ∧
            c.dhWord = F.encode d (k • h') ∧
            ((((m, u), y) :: st.h2).lookup (x', c.dhWord)).isSome = true := by
          intro y c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨m, p.2, h, hlu_m, hget_h, hu_eq, by simp [List.lookup]⟩
          · obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv1.solved_valid c hc
            exact ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, lookup_isSome_cons_of_isSome hh2_c⟩
        simp only [hcond, ↓reduceIte] at hrest
        by_cases hlt : st.used < st.allowed
        · supp_cases hrest [hlt, runWith_norm, pmf_norm] with ⟨⟨y, tab'⟩, -, rfl⟩
          exact { hinv1 with
            used_eq := fun _ => ⟨by
              have hused := (hinv1.used_eq hwon).1
              dsimp only at hused ⊢
              rw [List.length_cons, hused], hlt⟩
            solved_nodup := hnodup'
            solved_valid := hvalid' y
            won_accept := fun h => by simp [hwon] at h }
        · supp_cases hrest [hlt, runWith_norm, pmf_norm] with ⟨y, -, rfl⟩
          have hacc : F.oneMoreGapDHAccept d k om1 (⟨p.1, u⟩ :: st.solved) = true := by
            refine (F.oneMoreGapDHAccept_eq_true_iff d k om1 _).mpr ⟨hnodup', ?_, fun c hc => ?_⟩
            · have hused := (hinv1.used_eq hwon).1
              have hsu := hinv1.serverUsed_le
              have hev := hinv1.evalCount_eq
              dsimp only at hused hsu hev
              simp only [List.length_cons]
              omega
            · obtain ⟨_, _, h', _, hget', hdh', _⟩ := hvalid' y c hc
              exact ⟨h', hget', hdh'⟩
          exact { hinv1 with
            used_eq := fun h => by simp at h
            solved_nodup := hnodup'
            solved_valid := hvalid' y
            won_accept := fun _ => hacc }
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hrest
        supp_cases hrest [runWith_norm, pmf_norm] with ⟨y, -, rfl⟩
        exact { hinv1 with
          solved_valid := fun c hc => by
            obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv1.solved_valid c hc
            exact ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, lookup_isSome_cons_of_isSome hh2_c⟩ }

private theorem omStepEval_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (state : OMRedState × F.OneMoreGapDHState d) (hinv : OMInv F d k state)
    {x : OPRFExecSpec F q × (OMRedState × F.OneMoreGapDHState d)}
    (hx : x ∈ (omStepEval F outBits κ d k q state).support) :
    OMInv F d k x.2 := by
  rcases state with ⟨st, om⟩
  simp only [omStepEval, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨⟨r, st'⟩, om'⟩, hrun, rfl⟩
  dsimp only
  simp only [oprfOMStep] at hrun
  by_cases hwon : st.won = true
  · supp_cases hrun [hwon, runWith_norm]
    exact hinv
  · have hwf : st.won = false := Bool.eq_false_iff.mpr hwon
    simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrun
    rcases q with ⟨i, qi⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
    · dsimp only at hrun
      split_ifs at hrun
      · supp_cases hrun [runWith_norm]
        exact hinv
      · cases qi with
        | allow =>
          supp_cases hrun [runWith_norm]
          exact { hinv with
            serverUsed_le := Nat.le_succ_of_le hinv.serverUsed_le
            used_eq := fun _ => ⟨(hinv.used_eq hwf).1, Nat.le_succ_of_le (hinv.used_eq hwf).2⟩
            won_accept := fun hw => by simp at hw }
        | serverEval msg =>
          supp_cases hrun [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.mk.injEq] with
            ⟨⟨⟨p, nextIdx', h1'⟩, om1⟩, hm, ⟨y, tab'⟩, -, ⟨rfl, rfl⟩, rfl⟩
          exact { omInv_with_table (omInv_after_ensureOMH1 hinv msg hm).1 tab' with
            used_eq := fun _ => (omInv_after_ensureOMH1 hinv msg hm).1.used_eq hwf
            won_accept := fun hw => by simp at hw }
        | _ =>
          supp_cases hrun [runWith_norm]
          exact hinv
    · supp_cases hrun [runWith_norm]
      exact hinv
    · cases nq with
      | deliverToServer a =>
        by_cases hall : (decide (st.serverUsed < st.allowed) && F.isElem (d, a)) = true
        · have hlt : st.serverUsed < st.allowed :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp hall).1
          have ha : F.isElem (d, a) = true := ((Bool.and_eq_true _ _).mp hall).2
          supp_cases hrun [hall, ProbOracleComp.runWith_bind,
            F.runWith_queryOMDHEval_of_isElem d k le_rfl ha, ProbOracleComp.runWith_pure, pmf_norm]
          have hev := hinv.evalCount_eq
          dsimp only at hev
          exact { hinv with
            evalCount_eq := by simp [hev]
            serverUsed_le := hlt
            used_eq := fun _ => hinv.used_eq hwf
            won_accept := fun hw => by simp at hw }
        · supp_cases hrun [hall, Bool.false_eq_true, ↓reduceIte, runWith_norm]
          exact hinv
      | _ =>
        supp_cases hrun [runWith_norm]
        exact hinv
    · dsimp only at hrun
      split_ifs at hrun
      · supp_cases hrun [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq]
          with ⟨⟨⟨v, st1⟩, om1⟩, hro, ⟨rfl, rfl⟩, rfl⟩
        exact omROStep_inv F outBits κ d k roQ st om hinv hwf hro
      · supp_cases hrun [runWith_norm]
        exact hinv
    · supp_cases hrun [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq]
        with ⟨⟨⟨v, st1⟩, om1⟩, hro, ⟨rfl, rfl⟩, rfl⟩
      exact omROStep_inv F outBits κ d k roQ st om hinv hwf hro

private theorem omStepEval_close_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (st : OMRedState) (om : F.OneMoreGapDHState d) (hinv : OMInv F d k (st, om))
    (hwon : st.won = false) :
    CloseTo (unifiedROStep F outBits κ {1} d k false roQ (omStateProj F d (st, om)).1)
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
          (oprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d k) roQ st) om).map
        fun ((v, st'), om') => (v, omStateProj F d (st', om')))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  cases roQ with
  | hashGroup d' x =>
    simp only [unifiedROStep, oprfOMROStep]
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [hdd, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        pmf_norm]
      rw [← PMF.bind_pure_comp]
      refine closeTo_stepH1Fn_ensureOMH1_bind F d k x st om hinv fun p _ _ _ h u _ _ hp2 hu => ?_
      simp only [omStateProj, hwon, hp2, hu]
      exact (CloseTo.refl _).mono zero_le
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
      let post : List Bool × (OPRFROQuery F → Option (List Bool)) →
          OPRFROValue × (UnifiedState F d × Bool) := fun (w, ho') =>
        (.groupElem w, ({ (omStateProj F d (st, om)).1 with h1Other := ho' }, false))
      have hR : ((stepH1OtherList F κ d' x st.h1Other).eval.bind fun p =>
            PMF.pure (OPRFROValue.groupElem p.1,
              omStateProj F d ({ st with h1Other := p.2 }, om))) =
          ((stepH1OtherList F κ d' x st.h1Other).eval.map (Prod.map id (lookupH1Other F))).map
            post := by
        rw [PMF.map_comp, ← PMF.bind_pure_comp]
        simp only [Function.comp_def, Prod.map, id_eq, post, omStateProj, hwon]
      rw [hR]; exact (closeTo_stepH1OtherList F κ d' x st.h1Other).map post
  | hashOut x u =>
    have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
    simp only [unifiedROStep, oprfOMROStep]
    cases hlu : st.h2.lookup (x, u) with
    | some y =>
      simp only [omStateProj, hlu, hwon, ProbOracleComp.runWith_pure, pmf_norm]
      exact (CloseTo.refl _).mono zero_le
    | none =>
      have hlu' : (omStateProj F d (st, om)).1.h2 (x, u) = none := hlu
      simp only [hlu', h0, h1, false_and, not_false_eq_true, true_and, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_bind, F.runWith_queryOMDDH, pmf_norm]
      refine closeTo_stepH1Fn_ensureOMH1_bind F d k x st om hinv
        fun p nextIdx' h1' om' h u0 _ _ hp2 hu0 => ?_
      dsimp only [omStateProj]
      have hddh : (F.ddhOraclePred d k p.2 u && F.isElem (d, u)) =
          (u == F.encode d ((k * (u0 : ZMod (F.order d))) • F.generator d)) := by
        rw [hp2, hu0, Bool.eq_iff_iff, Bool.and_eq_true, F.ddhOraclePred_eq_true_iff, beq_iff_eq]
        refine ⟨fun ⟨⟨U, hU1, hU2⟩, _⟩ => ?_, fun hu =>
          ⟨⟨u0 • F.generator d, rfl, by rw [hu, Units.smul_def, smul_smul]⟩,
           hu ▸ F.isElem_encode d _⟩⟩
        rw [hU2, F.encode_injective d hU1.symm, Units.smul_def, smul_smul]
      rw [hddh]
      by_cases hddh' : (u == F.encode d ((k * (u0 : ZMod (F.order d))) • F.generator d)) = true
      · simp only [hddh', ↓reduceIte]
        by_cases hlt : st.used < st.allowed
        · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm]
          rw [← eval_stepTableList_map outBits κ x st.table, PMF.map_comp, ← PMF.bind_pure_comp]
          simp only [Function.comp_def, Prod.map, id_eq, hwon, lookup_cons_eq_update]
          exact (CloseTo.refl _).mono zero_le
        · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm]
          rw [← PMF.bind_pure_comp]
          simp only [Function.comp_def, lookup_cons_eq_update]
          exact (CloseTo.refl _).mono zero_le
      · simp only [hddh', Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
        rw [← PMF.bind_pure_comp]
        simp only [Function.comp_def, hwon, lookup_cons_eq_update]
        exact (CloseTo.refl _).mono zero_le

private theorem omStepEval_close_ro_wrap (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (st : OMRedState) (om : F.OneMoreGapDHState d) (hinv : OMInv F d k (st, om))
    (hwon : st.won = false) (wrap : OPRFROValue → RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) :
    CloseTo ((unifiedROStep F outBits κ {1} d k false roQ (omStateProj F d (st, om)).1).map
        fun (v, u) => (wrap v, u))
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
          (oprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d k) roQ st) om).bind
        fun a => PMF.pure (wrap a.1.1, omStateProj F d (a.1.2, a.2)))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have hR : ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
        (oprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d k) roQ st) om).bind
      fun a => PMF.pure (wrap a.1.1, omStateProj F d (a.1.2, a.2))) =
    (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
      (oprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d k) roQ st) om).map
      fun a => (wrap a.1.1, omStateProj F d (a.1.2, a.2)) :=
    PMF.bind_pure_comp _ _
  rw [hR]
  simpa only [PMF.map_comp, Function.comp_def] using
    (omStepEval_close_ro F outBits κ d k roQ st om hinv hwon).map fun x => (wrap x.1, x.2)

private theorem omStepEval_close (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (state : OMRedState × F.OneMoreGapDHState d) (hinv : OMInv F d k state)
    (hbad : (omStateProj F d state).2 = false) :
    CloseTo (OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false) q
        (omStateProj F d state))
      ((omStepEval F outBits κ d k q state).map (Prod.map id (omStateProj F d)))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  rcases state with ⟨st, om⟩
  have hwon : st.won = false := hbad
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hwith : OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false) q
      (omStateProj F d (st, om)) =
      unifiedStep F outBits κ {1} d k false q (omStateProj F d (st, om)).1 := by
    simp only [OracleComp.withBadFlag, hbad, Bool.false_or]
    have hid : Prod.map (id : OPRFExecSpec F q → OPRFExecSpec F q)
        (Prod.map (id : UnifiedState F d → UnifiedState F d) fun x : Bool => x) = id := by
      funext ⟨_, _, _⟩; rfl
    rw [hid, PMF.map_id]
  rw [hwith]
  simp only [omStepEval, oprfOMStep, hwon, Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
  rcases q with ⟨i, qi⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
  · simp only [unifiedStep]
    by_cases hi : i = 1
    · subst hi
      simp only [h1, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq,
        omStateProj, hwon]
      exact (CloseTo.refl _).mono zero_le
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h0, ↓reduceIte, show ((0 : Fin 2) = 1) ↔ False from by decide]
      cases qi with
      | serverEval msg =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, pmf_norm]
        refine closeTo_stepH1Fn_ensureOMH1_bind F d k msg st om hinv
          fun _ _ _ _ _ _ _ _ _ _ => ?_
        dsimp only [omStateProj]
        rw [← eval_stepTableList_map outBits κ msg st.table, PMF.map_comp, ← PMF.bind_pure_comp]
        simp only [Function.comp_def, Prod.map, id_eq]
        exact (CloseTo.refl _).mono zero_le
      | _ =>
        simp only [ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq, omStateProj, hwon]
        exact (CloseTo.refl _).mono zero_le
  · simp only [unifiedStep, ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq, omStateProj,
      hwon]
    exact (CloseTo.refl _).mono zero_le
  · cases nq with
    | readParams | readBlinded | readResponse | deliverToClient _ =>
      simp only [unifiedStep, omStateProj, Option.map_none, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map, id_eq, hwon]
      exact (CloseTo.refl _).mono zero_le
    | deliverToServer a =>
      simp only [unifiedStep, omStateProj, allowDeliverToServer, h0, h1, not_false_eq_true,
        decide_true, Bool.true_and, Bool.and_true, ↓reduceIte]
      by_cases hall : (decide (st.serverUsed < st.allowed) && F.isElem (d, a)) = true
      · have ha : F.isElem (d, a) = true := ((Bool.and_eq_true _ _).mp hall).2
        simp only [hall, ↓reduceIte, ProbOracleComp.runWith_bind,
          F.runWith_queryOMDHEval_of_isElem d k le_rfl ha, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map, id_eq, omStateProj]
        exact (CloseTo.refl _).mono zero_le
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map, id_eq, omStateProj, hwon]
        exact (CloseTo.refl _).mono zero_le
  · by_cases hi : i = 1
    · subst hi
      simp only [unifiedStep, h1, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
      exact omStepEval_close_ro_wrap F outBits κ d k roQ st om hinv hwon
        (fun v => .inr (.inr (.inl (some v))))
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [unifiedStep, h0, show ((0 : Fin 2) = 1) ↔ False from by decide, ↓reduceIte,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq, omStateProj, hwon]
      exact (CloseTo.refl _).mono zero_le
  · simp only [unifiedStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm,
      Prod.map, id_eq]
    exact omStepEval_close_ro_wrap F outBits κ d k roQ st om hinv hwon
      (fun v => .inr (.inr (.inr v)))

private theorem omStateProj_empty (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    omStateProj F d ({}, {}) = ({}, false) := by
  refine Prod.ext (UnifiedState.ext rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_) rfl
  · rfl
  · funext q'; cases q' <;> rfl
  · rfl
  · funext ⟨o, x⟩; cases o <;> simp [omStateProj, lookupTab]

private theorem bad_corruptClient_le_om_from_step_bound (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (d : F.Desc) (k : ZMod (F.order d)) (q : ℕ)
    (hstep :
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false))
          (absorbAdversary {1} A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true ≤
        ((ProbOracleComp.runWith (omStepEval F outBits κ d k)
          (absorbAdversary {1} A Z κ z) ({}, {})).map fun x => x.2.1.won) true +
          (q : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false))
        (absorbAdversary {1} A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true ≤
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
          (oprfOMGapDHRed F outBits A Z (fun _ => pure z)
            ⟨κ, d, F.encode d (k • F.generator d)⟩) {}).map fun (claims, omSt) =>
          F.oneMoreGapDHAccept d k omSt claims) true +
        (q : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have hred_eq :
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)
          ⟨κ, d, F.encode d (k • F.generator d)⟩) {}).map fun (claims, omSt) =>
        F.oneMoreGapDHAccept d k omSt claims) true =
      ((ProbOracleComp.runWith (omStepEval F outBits κ d k)
        (absorbAdversary {1} A Z κ z) ({}, {})).map fun x =>
          F.oneMoreGapDHAccept d k x.2.2 x.2.1.solved) true := by
    simp only [oprfOMGapDHRed, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.bind_map, Function.comp_def]
    rfl
  have hwin_le :
      ((ProbOracleComp.runWith (omStepEval F outBits κ d k)
        (absorbAdversary {1} A Z κ z) ({}, {})).map fun x => x.2.1.won) true ≤
      ((ProbOracleComp.runWith (omStepEval F outBits κ d k)
        (absorbAdversary {1} A Z κ z) ({}, {})).map fun x =>
          F.oneMoreGapDHAccept d k x.2.2 x.2.1.solved) true := by
    have hinvAll := ProbOracleComp.runWith_invariant (omStepEval F outBits κ d k)
      (OMInv F d k)
      (fun r state hinv res state' hy => omStepEval_inv F outBits κ d k r state hinv hy)
      (absorbAdversary {1} A Z κ z) ({}, {}) (omInv_empty F d k)
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ (ProbOracleComp.runWith (omStepEval F outBits κ d k)
        (absorbAdversary {1} A Z κ z) ({}, {})).support
    · cases hwon : x.2.1.won with
      | false => simp
      | true => have hacc := (hinvAll x.1 x.2 hx).won_accept hwon; simp [hacc]
    · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
  rw [hred_eq]
  exact hstep.trans (add_le_add hwin_le le_rfl)

private theorem succProbability_oprfBadGame_corruptClient_le_om_of_pointwise
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hpt : ∀ d ∈ (gen κ).eval.support, ∀ k : ZMod (F.order d),
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false))
          (absorbAdversary {1} A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true ≤
        ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
            (oprfOMGapDHRed F outBits A Z (fun _ => pure z)
              ⟨κ, d, F.encode d (k • F.generator d)⟩) {}).map fun (claims, omSt) =>
            F.oneMoreGapDHAccept d k omSt claims) true +
          (q : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) :
    Game.succProbability (oprfBadGame F gen outBits A ⟨{1}, Z, z⟩ κ) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (q : ℝ≥0) / 2 ^ κ := by
  let δ : ℝ≥0∞ := (((q : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)
  have hslack : (q : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) = δ := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1; ring
  have henn : oprfBadGame F gen outBits A ⟨{1}, Z, z⟩ κ true ≤
      F.oneMoreGapDHGame (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ true + δ := by
    simp only [oprfBadGame, DecodablePrimeOrderGroupFamily.oneMoreGapDHGame,
      DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment]
    rw [PMF.bind_apply, PMF.bind_apply, tsum_pmf_mul_add]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (gen κ).eval.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, PMF.bind_apply, tsum_pmf_mul_add]
      refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hslack ▸ hpt d hd k) zero_le
    · rw [PMF.mem_support_iff, not_not] at hd; simp [hd]
  have hne : F.oneMoreGapDHGame (fun n => (gen n).eval)
      (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ true + δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩
  simpa only [DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage, Game.succProbability, δ,
    ENNReal.toNNReal_coe] using
    (ENNReal.toNNReal_mono hne henn).trans_eq
      (ENNReal.toNNReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top)

/-- Tight concrete `C = {1}` One-More Gap-DH bound on `oprfBadGame`. -/
theorem succProbability_oprfBadGame_corruptClient_le_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary {1} A Z κ z).IsQueryBounded q) :
    Game.succProbability (oprfBadGame F gen outBits A ⟨{1}, Z, z⟩ κ) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (q : ℝ≥0) / 2 ^ κ := by
  refine succProbability_oprfBadGame_corruptClient_le_om_of_pointwise F gen outBits A Z κ z q
    fun d _ k => bad_corruptClient_le_om_from_step_bound F outBits A Z κ z d k q ?_
  have hbase := runWith_bad_le_win_of_closeTo
    (OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false))
    (omStepEval F outBits κ d k) (omStateProj F d) (OMInv F d k) Prod.snd (fun s => s.1.won)
    ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)
    (fun _ _ hbad => hbad)
    (fun r state _ hwon _ hx => omStepEval_won_stay F outBits κ d k r state hwon hx)
    (fun r state hinv _ hy => omStepEval_inv F outBits κ d k r state hinv hy)
    (fun r state hinv hbad => omStepEval_close F outBits κ d k r state hinv hbad)
    hQ (omInv_empty F d k)
  simpa only [omStateProj_empty] using hbase

/-- Tight concrete `C = {1}` One-More Gap-DH bound on real-vs-ideal UC distinguishing advantage of
`oprfReal` vs `(foprf, compSim oprfSim A)` for any `q`-query-bounded absorbed execution. -/
theorem advantage_oprf_corruptClient_le_oneMoreGapDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary {1} A Z κ z).IsQueryBounded q) :
    advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol A
      (compSim (oprfSim F outBits) A) {1} Z κ z ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (q : ℝ≥0) / 2 ^ κ :=
  (advantage_oprf_le_bad F gen outBits A {1} Z κ z).trans
    (succProbability_oprfBadGame_corruptClient_le_oneMoreGapDH F gen outBits A Z κ z hQ)

/-- Lowered-query-bounded concrete `C = {1}` One-More Gap-DH bound on `oprfBadGame` when
`absorbAdversary {1} A Z κ z` is `OPRFElemBoundedAt` and its lowered word-level execution is
`q`-query-bounded. -/
theorem succProbability_oprfBadGame_corruptClient_le_oneMoreGapDH_of_lowered
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hboundCap : ∀ d ∈ (gen κ).eval.support, F.elemLenBound d ≤ elemCap κ d)
    (helem : ∀ d ∈ (gen κ).eval.support,
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary {1} A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support,
      ((absorbAdversary {1} A Z κ z).lowerWith (oprfExecWire F descDecoder)
        (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    Game.succProbability (oprfBadGame F gen outBits A ⟨{1}, Z, z⟩ κ) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (q : ℝ≥0) / 2 ^ κ := by
  refine succProbability_oprfBadGame_corruptClient_le_om_of_pointwise F gen outBits A Z κ z q
    fun d hd k => bad_corruptClient_le_om_from_step_bound F outBits A Z κ z d k q ?_
  have hbase := runWith_bad_le_win_of_lowered_closeTo descDecoder outBits elemCap κ d
    (OracleComp.withBadFlag (unifiedStep F outBits κ {1} d k false))
    (omStepEval F outBits κ d k) (omStateProj F d)
    (fun s => UnifiedFits F outBits κ d (elemCap κ d) s.1)
    (fun state => OMReplyInv F outBits κ (elemCap κ d) state.1) (OMInv F d k)
    Prod.snd (fun s => s.1.won) ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)
    (fun r s hs hq ⟨rep, s', b'⟩ hx =>
      withBadFlag_unifiedStep_replyFits F outBits κ {1} d k false (elemCap κ d) (hboundCap d hd)
        r s hs hq hx)
    (fun r state hst hq _ hx => by
      supp_cases hx [omStepEval] with ⟨⟨⟨rep, st'⟩, om'⟩, hy, rfl⟩
      have hfit := omStep_support_replyFits (hboundCap d hd) r state.1 hst hq
        (F.oneMoreGapDHOracle d k) state.2 hy
      exact ⟨hfit.2, hfit.1⟩)
    (fun _ _ hbad => hbad)
    (fun r state _ hwon _ hx => omStepEval_won_stay F outBits κ d k r state hwon hx)
    (fun r state hinv _ hy => omStepEval_inv F outBits κ d k r state hinv hy)
    (fun r state hinv hbad => omStepEval_close F outBits κ d k r state hinv hbad)
    (helem d hd) (hQ d hd) (s₂ := ({}, {}))
    (omStateProj_empty F d ▸ unifiedFits_empty F outBits κ d _)
    (omReplyInv_empty F outBits κ _) (omInv_empty F d k)
  simpa only [omStateProj_empty] using hbase

/-- Concrete `C = {1}` One-More Gap-DH bound on sampled-auxiliary UC distinguishing advantage for
`z ← draw κ`. -/
theorem advantage_oprf_sampled_corruptClient_le_oneMoreGapDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) (q : ℕ)
    (hboundCap : ∀ d ∈ (gen κ).eval.support, F.elemLenBound d ≤ elemCap κ d)
    (helem : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary {1} A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      ((absorbAdversary {1} A Z κ z).lowerWith (oprfExecWire F descDecoder)
        (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    Game.advantage ((draw κ).eval.bind fun z => (exec (oprfReal F gen outBits) A {1} Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) {1} Z κ z).eval) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z draw) κ +
        (q : ℝ≥0) / 2 ^ κ := by
  let δ : ℝ≥0 := (q : ℝ≥0) / 2 ^ κ
  have hred_bind : F.oneMoreGapDHGame (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z draw) κ =
      (draw κ).eval.bind fun z =>
        F.oneMoreGapDHGame (fun n => (gen n).eval)
          (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ := by
    simp only [DecodablePrimeOrderGroupFamily.oneMoreGapDHGame,
      DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment, oprfOMGapDHRed,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.map_bind, PMF.bind_map,
      Function.comp_def]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype _) (draw κ).eval]
    rw [PMF.bind_comm (gen κ).eval (draw κ).eval]
  rw [DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage, hred_bind]
  refine advantage_bind_le_succProbability_bind_add (draw κ).eval _ _ _ δ fun z hz => ?_
  exact (advantage_oprf_le_bad F gen outBits A {1} Z κ z).trans
    (succProbability_oprfBadGame_corruptClient_le_oneMoreGapDH_of_lowered F descDecoder gen outBits
      elemCap A Z κ z q hboundCap (fun d hd => helem d hd z hz) (fun d hd => hQ d hd z hz))

end Cslib.Crypto.Protocols.UC.OPRF

end
