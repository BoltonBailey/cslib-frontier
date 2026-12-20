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
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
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
  | hashGroup _ x =>
    dsimp only [oprfOMROStep]
    split_ifs
    · exact ((isCostBounded_ensureOMH1 hCh F inp.groupParameters x st.nextIdx st.h1).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
        OracleComp.IsCostBounded.pure _ (cCh + cDDH)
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
            split_ifs <;> exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem isCostBounded_oprfOMStep {cost : OneMoreGapDHOp × List Bool → ℕ}
    {cCh cDH cDDH B : ℕ}
    (hCh : ∀ w, cost (.challenge, w) ≤ cCh) (hDH : ∀ w, cost (.dhEval, w) ≤ cDH)
    (hDDH : ∀ w, cost (.ddh, w) ≤ cDDH) (hB1 : cCh + cDDH ≤ B) (hB2 : cDH ≤ B)
    (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : OMRedState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (oprfOMStep F outBits inp q st) B := by
  dsimp only [oprfOMStep]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ B
  · rcases q with ⟨_, x⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ))) <;>
      try exact OracleComp.IsCostBounded.pure _ B
    · dsimp only
      split_ifs <;> try exact OracleComp.IsCostBounded.pure _ B
      cases x <;> try exact OracleComp.IsCostBounded.pure _ B
      exact ((isCostBounded_ensureOMH1 hCh F inp.groupParameters _ st.nextIdx st.h1).bind
        fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · cases nq <;> try exact OracleComp.IsCostBounded.pure _ B
      dsimp only
      split_ifs <;> try exact OracleComp.IsCostBounded.pure _ B
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
          (Sum.inr (OneMoreGapDHOp.dhEval, _))).mono (hDH _))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    all_goals
      dsimp only
      try split_ifs <;> try exact OracleComp.IsCostBounded.pure _ B
      exact ((isCostBounded_oprfOMROStep hCh hDDH F outBits inp roQ st).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem isCostBounded_oprfOMGapDHRed {cost : OneMoreGapDHOp × List Bool → ℕ}
    {cCh cDH cDDH B : ℕ} (hCh : ∀ w, cost (.challenge, w) ≤ cCh)
    (hDH : ∀ w, cost (.dhEval, w) ≤ cDH) (hDDH : ∀ w, cost (.ddh, w) ≤ cDDH)
    (hB1 : cCh + cDDH ≤ B) (hB2 : cDH ≤ B)
    (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) {q : ℕ}
    (hQ : ∀ z, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (fun _ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)
        => B))
      (absorbAdversary {1} A Z inp.secParam z) (B * q)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (oprfOMGapDHRed F outBits A Z draw inp) (B * q) := by
  unfold oprfOMGapDHRed
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) => B)
    (cost' := cost) (fun req st => isCostBounded_oprfOMStep hCh hDH hDDH hB1 hB2 F outBits inp
      req st) (hQ z) ({} : OMRedState)
  rw [← Nat.add_zero (B * q)]
  exact hrun.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Each UC query handled by `oprfOMGapDHRed` issues at most `2` `OneMoreGapDHOp` oracle calls
(at most `1` `.challenge` + `1` `.ddh` on `H₂`, or `1` `.dhEval` on `deliverToServer`), so a
`q`-query-bounded absorbed execution yields a `2 * q`-query `OneMoreGapDH` adversary. -/
theorem isQueryBounded_oprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary {1} A Z inp.secParam z).IsQueryBounded q) :
    (oprfOMGapDHRed F outBits A Z draw inp).IsQueryBounded (2 * q) :=
  isCostBounded_oprfOMGapDHRed (cCh := 1) (cDH := 1) (cDDH := 1) (B := 2)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (by decide) (by decide)
    F outBits A Z draw inp fun z =>
      (((hQ z).add (hQ z)).of_le (fun req => by cases req <;> simp)).mono (by omega)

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
  simpa only [one_mul] using
    isCostBounded_oprfOMGapDHRed (cost := omDHEvalCost) (cCh := 0) (cDH := 1) (cDDH := 0) (B := 1)
      (fun _ => by simp [omDHEvalCost]) (fun _ => by simp [omDHEvalCost])
      (fun _ => by simp [omDHEvalCost]) (by decide) (by decide)
      F outBits A Z draw inp fun z => by simpa only [one_mul] using hQ z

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
  ⟨nofun, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
    (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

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
  | some _ =>
    supp_cases hm [hlu, runWith_norm, Prod.mk.injEq] with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨hh1 x p.1 p.2 (mem_of_lookup_eq_some hlu), hh1⟩
  | none =>
    supp_cases hm [hlu, queryOMChallenge, runWith_norm, pmf_norm, Prod.mk.injEq] with
      ⟨⟨w, _⟩, -, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hw : (List.take (F.elemLenBound d) w).length ≤ B := (List.length_take_le _ _).trans hB
    exact ⟨hw, fun x' idx' w' hmem =>
      (List.mem_cons.mp hmem).elim (fun h => (Prod.mk.inj (Prod.mk.inj h).2).2 ▸ hw)
        (hh1 x' idx' w')⟩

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
  | hashGroup _ _ =>
    simp only [oprfOMROStep] at hx
    split_ifs at hx
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨_, _, _⟩, _⟩, hm, rfl⟩
      obtain ⟨hw, hh1'⟩ := mem_support_ensureOMH1_fits hB hst.h1 oracle ext hm
      exact ⟨{ hst with h1 := hh1' }, hw⟩
    · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨_, _⟩, hm, rfl⟩
      obtain ⟨hw, hho'⟩ := mem_support_stepH1OtherList_fits hst.h1Other hm
      exact ⟨{ hst with h1Other := hho' }, hw.trans hq⟩
  | hashOut m u =>
    simp only [oprfOMROStep] at hx
    cases hlu : st.h2.lookup (m, u) with
    | some y =>
      supp_cases hx [hlu, runWith_norm]
      exact ⟨hst, hst.h2 (m, u) y (mem_of_lookup_eq_some hlu)⟩
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, _⟩, -, hrest⟩
      obtain ⟨_, hh1'⟩ := mem_support_ensureOMH1_fits hB hst.h1 oracle ext hm
      have hcons {y : ℕ} (hy : (encNat y).length ≤ outBits inp.secParam) :
          ∀ p' y', (p', y') ∈ (((m, u), y) :: st.h2) → (encNat y').length ≤ outBits inp.secParam :=
        fun p' y' hm => (List.mem_cons.mp hm).elim (fun h => (Prod.mk.inj h).2 ▸ hy) (hst.h2 p' y')
      split_ifs at hrest
      · supp_cases hrest [runWith_norm, pmf_norm] with ⟨⟨_, _⟩, htab, rfl⟩
        obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst.table htab
        exact ⟨{ hst with h1 := hh1', h2 := hcons hy, table := htab' }, hy⟩
      all_goals
        supp_cases hrest [runWith_norm, pmf_norm] with ⟨_, hy0, rfl⟩
        have hy := mem_support_dyadicSample_length outBits inp.secParam hy0
        exact ⟨{ hst with h1 := hh1', h2 := hcons hy }, hy⟩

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
  have htriv {r : OPRFExecSpec F q}
      (h : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (pure (r, st)) ext).support)
      (hr' : OPRFReplyFits F inp.groupParameters B (outBits inp.secParam) q r) :
      OMReplyInv F outBits inp.secParam B st' ∧
        OPRFReplyFits F inp.groupParameters B (outBits inp.secParam) q rep := by
    supp_cases h [runWith_norm]
    exact ⟨hst, hr'⟩
  simp only [oprfOMStep] at hx
  split_ifs at hx
  · exact htriv hx (oprfReplyFits_dummy F inp.groupParameters B (outBits inp.secParam) q)
  · rcases q with ⟨_, qi⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ)))
    · dsimp only at hx
      split_ifs at hx
      · exact htriv hx trivial
      · cases qi with
        | serverEval _ =>
          supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm] with
            ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, _⟩, htab, ⟨rfl, rfl⟩, rfl⟩
          obtain ⟨_, hh1'⟩ := mem_support_ensureOMH1_fits hB hst.h1 oracle ext hm
          obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst.table htab
          exact ⟨{ hst with h1 := hh1', table := htab' }, hy⟩
        | _ =>
          supp_cases hx [runWith_norm]
          first | exact ⟨hst, rfl⟩ | exact ⟨{ hst with }, trivial⟩
    · exact htriv hx trivial
    · cases nq with
      | readResponse =>
        exact htriv hx
          (by cases hr : st.resp with | none => trivial | some w => exact hst.resp w hr)
      | deliverToServer _ =>
        dsimp only at hx
        split_ifs at hx
        · supp_cases hx [queryOMDHEval, runWith_norm, pmf_norm] with ⟨⟨w, _⟩, -, ⟨rfl, rfl⟩, rfl⟩
          have hw := (List.length_take_le (F.elemLenBound inp.groupParameters) w).trans hB
          exact ⟨{ hst with resp := fun _ heq => Option.some.inj heq ▸ hw }, trivial⟩
        · exact htriv hx trivial
      | _ =>
        supp_cases hx [runWith_norm]
        first | exact ⟨hst, rfl⟩ | exact ⟨hst, trivial⟩
    · dsimp only at hx
      split_ifs at hx
      · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
          ⟨⟨⟨v, _⟩, _⟩, hro, ⟨rfl, rfl⟩, rfl⟩
        have ⟨hst', hv⟩ := omROStep_support_replyFits hB roQ st hst
          (by cases roQ <;> exact hq) oracle ext hro
        exact ⟨hst', by cases v <;> exact hv⟩
      · exact htriv hx trivial
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨v, _⟩, _⟩, hro, ⟨rfl, rfl⟩, rfl⟩
      have ⟨hst', hv⟩ := omROStep_support_replyFits hB roQ st hst
        (by cases roQ <;> exact hq) oracle ext hro
      exact ⟨hst', by cases v <;> exact hv⟩

/-! ### Exact coupling between `unifiedStep ... {1}` and `oprfOMStep` -/

private noncomputable def elemUnit (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) : (ZMod (F.order d))ˣ :=
  letI := Classical.propDecidable
  if hex : ∃ u : (ZMod (F.order d))ˣ, h = u • F.generator d then hex.choose else 1

private theorem elemUnit_smul_gen (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) : elemUnit F d (u • F.generator d) = u := by
  have hex : ∃ u' : (ZMod (F.order d))ˣ, u • F.generator d = u' • F.generator d := ⟨u, rfl⟩
  simp only [elemUnit, dite_eq_left hex]
  exact Units.ext (F.smul_generator_injective d hex.choose_spec).symm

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
  ⟨rfl, rfl, Nat.zero_le 0, nofun, (fun _ _ _ h => nomatch h), List.nodup_nil, List.nodup_nil,
    fun _ => ⟨rfl, Nat.zero_le 0⟩, List.nodup_nil, nofun, nofun⟩

private theorem lookup_unique_of_idxs_nodup {h1 : List (List Bool × (ℕ × List Bool))}
    (hnodup : (h1.map fun e => e.2.1).Nodup) {x₁ x₂ : List Bool} {idx : ℕ} {w₁ w₂ : List Bool}
    (h₁ : h1.lookup x₁ = some (idx, w₁)) (h₂ : h1.lookup x₂ = some (idx, w₂)) : x₁ = x₂ :=
  congrArg Prod.fst ((List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnodup)).mp hnodup
    _ (mem_of_lookup_eq_some h₁) _ (mem_of_lookup_eq_some h₂) rfl)

private theorem lookup_isSome_cons_of_isSome {K V : Type} [BEq K] [LawfulBEq K]
    {l : List (K × V)} {k k' : K} {v : V} (h : (l.lookup k').isSome = true) :
    (((k, v) :: l).lookup k').isSome = true := by
  classical
  by_cases heq : k' = k
  · subst heq
    simp only [List.lookup, beq_self_eq_true, Option.isSome_some]
  · simp only [List.lookup, beq_false_of_ne heq, h]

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
  | some _ =>
    supp_cases hm [hlu, runWith_norm, Prod.mk.injEq] with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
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
    have hnext : st.nextIdx = om.challenges.length := hinv.nextIdx_eq
    have hget_last : (om.challenges ++ [u • F.generator d])[st.nextIdx]? =
        some (u • F.generator d) := by
      simp only [hnext, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    have hnotmem_key : x ∉ st.h1.map Prod.fst := fun hmem => by
      rcases List.mem_map.mp hmem with ⟨e, hm', rfl⟩
      simpa using List.lookup_eq_none_iff.mp hlu e hm'
    have hnotmem_idx : st.nextIdx ∉ st.h1.map (fun e => e.2.1) := fun hmem => by
      rcases List.mem_map.mp hmem with ⟨⟨x', idx', w'⟩, hm', hidx⟩
      have := (hinv.h1_valid x' idx' w' hm').1
      dsimp only at this hidx
      omega
    refine ⟨{ hinv with
        nextIdx_eq := by simp [hnext]
        challenges_unit := fun h hm' => (List.mem_append.mp hm').elim
          (hinv.challenges_unit h) (fun h1 => ⟨u, List.mem_singleton.mp h1⟩)
        h1_valid := fun x' idx' w' hm' => by
          rcases List.mem_cons.mp hm' with hEq | hm'
          · cases hEq
            exact ⟨by simp [hnext], by simp [hget_last]⟩
          · obtain ⟨hlt, hget⟩ := hinv.h1_valid x' idx' w' hm'
            exact ⟨by simpa only [List.length_append, List.length_singleton] using
                Nat.lt_succ_of_lt hlt,
              by rwa [List.getElem?_append_left hlt]⟩
        h1_keys_nodup := List.nodup_cons.mpr ⟨hnotmem_key, hinv.h1_keys_nodup⟩
        h1_idxs_nodup := List.nodup_cons.mpr ⟨hnotmem_idx, hinv.h1_idxs_nodup⟩
        solved_valid := fun c hc => by
          obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv.solved_valid c hc
          have hlt_c := (hinv.h1_valid xc c.challengeIndex wc (mem_of_lookup_eq_some hlu_c)).1
          have hne_x : xc ≠ x := fun hEq => by simp [hEq, hlu] at hlu_c
          exact ⟨xc, wc, hc', by simp [List.lookup, beq_false_of_ne hne_x, hlu_c],
            by rwa [List.getElem?_append_left hlt_c], hdh_c, hh2_c⟩
        won_accept := fun hwon => by
          have hacc := (F.oneMoreGapDHAccept_eq_true_iff d k om st.solved).mp (hinv.won_accept hwon)
          refine (F.oneMoreGapDHAccept_eq_true_iff d k _ st.solved).mpr
            ⟨hacc.1, hacc.2.1, fun c hc => ?_⟩
          obtain ⟨h, hget, hdh⟩ := hacc.2.2 c hc
          exact ⟨h, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1],
            hdh⟩ },
      by simp [List.lookup], u • F.generator d, hget_last, rfl, u, rfl⟩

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
    rw [RandomOracle.answer_of_some _ _ x (elemUnit F d om.challenges[p.1])
      (by simp only [hlu, Option.bind_some, hget, Option.map_some])]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hget, Option.getD_some]
  | none =>
    rw [RandomOracle.answer_of_none _ _ x (by simp only [hlu, Option.bind_none])]
    simp only [ProbOracleComp.runWith_bind, F.runWith_queryOMChallenge d k le_rfl,
      ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun u => congrArg PMF.pure ?_)
    have hnext : st.nextIdx = om.challenges.length := hinv.nextIdx_eq
    have hget_last : (om.challenges ++ [u • F.generator d])[st.nextIdx]? =
        some (u • F.generator d) := by
      simp only [hnext, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    refine Prod.ext (by
        dsimp only
        rw [hget_last, Option.getD_some, elemUnit_smul_gen])
      (funext fun x' => ?_)
    rcases eq_or_ne x' x with rfl | hx
    · simp only [List.lookup, beq_self_eq_true, Option.bind_some, hget_last, Option.map_some,
        elemUnit_smul_gen, Function.update_self]
    · simp only [List.lookup, beq_false_of_ne hx, Function.update_of_ne hx]
      cases hlu' : st.h1.lookup x' with
      | none => rfl
      | some q =>
        simp only [Option.bind_some,
          List.getElem?_append_left (hinv.h1_valid x' q.1 q.2 (mem_of_lookup_eq_some hlu')).1]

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
  | hashGroup _ m =>
    simp only [oprfOMROStep] at hx
    split_ifs at hx
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨_, _, _⟩, _⟩, hm, rfl⟩
      exact (omInv_after_ensureOMH1 hinv m hm).1
    · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨_, _⟩, -, rfl⟩
      exact { hinv with }
  | hashOut m u =>
    simp only [oprfOMROStep] at hx
    cases hlu : st.h2.lookup (m, u) with
    | some _ =>
      supp_cases hx [hlu, runWith_norm]
      exact hinv
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, F.runWith_queryOMDDH, PMF.pure_bind,
        PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨⟨p, _, h1'⟩, om1⟩, hm, hrest⟩
      obtain ⟨hinv1, hlu_m, h, hget_h, hp2, _, _⟩ := omInv_after_ensureOMH1 hinv m hm
      have hvalid_old (y : ℕ) (c : OneMoreGapDHClaim) (hc : c ∈ st.solved) :
          ∃ x w h, h1'.lookup x = some (c.challengeIndex, w) ∧
            om1.challenges[c.challengeIndex]? = some h ∧ c.dhWord = F.encode d (k • h) ∧
            ((((m, u), y) :: st.h2).lookup (x, c.dhWord)).isSome = true := by
        obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv1.solved_valid c hc
        exact ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, lookup_isSome_cons_of_isSome hh2_c⟩
      by_cases hcond : (F.ddhOraclePred d k p.2 u && F.isElem (d, u)) = true
      · have hu_eq : u = F.encode d (k • h) := by
          obtain ⟨U, hU1, hU2⟩ :=
            (F.ddhOraclePred_eq_true_iff d k p.2 u).mp ((Bool.and_eq_true _ _).mp hcond).1
          rw [hU2, ← F.encode_injective d (hp2.symm.trans hU1)]
        have hnot_solved : p.1 ∉ st.solved.map OneMoreGapDHClaim.challengeIndex := fun hmem => by
          rcases List.mem_map.mp hmem with ⟨c, hc, hidx⟩
          obtain ⟨xc, _, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv1.solved_valid c hc
          rw [hidx] at hlu_c hget_c
          simp [lookup_unique_of_idxs_nodup hinv1.h1_idxs_nodup hlu_c hlu_m, hdh_c,
            Option.some.inj (hget_c.symm.trans hget_h), ← hu_eq, hlu] at hh2_c
        have hnodup' := List.nodup_cons.mpr ⟨hnot_solved, hinv1.solved_nodup⟩
        have hvalid' (y : ℕ) (c : OneMoreGapDHClaim) (hc : c ∈ (⟨p.1, u⟩ :: st.solved)) :=
          (List.mem_cons.mp hc).elim
            (fun heq => heq ▸ ⟨m, p.2, h, hlu_m, hget_h, hu_eq, by simp [List.lookup]⟩)
            (hvalid_old y c)
        simp only [hcond, ↓reduceIte] at hrest
        by_cases hlt : st.used < st.allowed
        · supp_cases hrest [hlt, runWith_norm, pmf_norm] with ⟨⟨y, _⟩, -, rfl⟩
          exact { hinv1 with
            used_eq := fun _ =>
              ⟨by simpa only [List.length_cons] using congrArg Nat.succ (hinv1.used_eq hwon).1,
                hlt⟩
            solved_nodup := hnodup', solved_valid := hvalid' y
            won_accept := fun h => absurd (hwon ▸ h) Bool.false_ne_true }
        · supp_cases hrest [hlt, runWith_norm, pmf_norm] with ⟨y, -, rfl⟩
          exact { hinv1 with
            used_eq := fun h => absurd h Bool.false_ne_true.symm
            solved_nodup := hnodup', solved_valid := hvalid' y
            won_accept := fun _ => (F.oneMoreGapDHAccept_eq_true_iff d k om1 _).mpr ⟨hnodup', by
              have h1 := (hinv1.used_eq hwon).1
              have h2 := hinv1.serverUsed_le
              have h3 := hinv1.evalCount_eq
              simp only [List.length_cons] at h1 h2 h3 ⊢
              omega, fun c hc =>
                let ⟨_, _, h', _, hget', hdh', _⟩ := hvalid' y c hc
                ⟨h', hget', hdh'⟩⟩ }
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hrest
        supp_cases hrest [runWith_norm, pmf_norm] with ⟨y, -, rfl⟩
        exact { hinv1 with solved_valid := hvalid_old y }

private theorem omStepEval_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (state : OMRedState × F.OneMoreGapDHState d) (hinv : OMInv F d k state)
    {x : OPRFExecSpec F q × (OMRedState × F.OneMoreGapDHState d)}
    (hx : x ∈ (omStepEval F outBits κ d k q state).support) :
    OMInv F d k x.2 := by
  rcases state with ⟨st, om⟩
  supp_cases hx [omStepEval] with ⟨⟨⟨r, st'⟩, om'⟩, hrun, rfl⟩
  have hpure {r₀ : OPRFExecSpec F q} {st₀ : OMRedState}
      (h : ((r, st'), om') ∈ (ProbOracleComp.runWith (F.oneMoreGapDHOracle d k)
        (pure (r₀, st₀)) om).support) (h' : OMInv F d k (st₀, om)) : OMInv F d k (st', om') := by
    supp_cases h [runWith_norm]
    exact h'
  dsimp only [oprfOMStep] at hrun
  by_cases hwon : st.won = true
  · exact hpure (by simpa only [hwon, ↓reduceIte] using hrun) hinv
  · have hwf : st.won = false := Bool.eq_false_iff.mpr hwon
    simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrun
    rcases q with ⟨_, qi⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ)))
    · dsimp only at hrun
      split_ifs at hrun
      · exact hpure hrun hinv
      · cases qi with
        | allow =>
          exact hpure hrun { hinv with
            serverUsed_le := Nat.le_succ_of_le hinv.serverUsed_le
            used_eq := fun _ => ⟨(hinv.used_eq hwf).1, Nat.le_succ_of_le (hinv.used_eq hwf).2⟩
            won_accept := fun hw => absurd (hwf ▸ hw) Bool.false_ne_true }
        | serverEval msg =>
          supp_cases hrun [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.mk.injEq] with
            ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, _⟩, -, ⟨rfl, rfl⟩, rfl⟩
          exact { (omInv_after_ensureOMH1 hinv msg hm).1 with
            used_eq := fun _ => (omInv_after_ensureOMH1 hinv msg hm).1.used_eq hwf
            won_accept := fun hw => absurd (hwf ▸ hw) Bool.false_ne_true }
        | _ => exact hpure hrun hinv
    · exact hpure hrun hinv
    · cases nq with
      | deliverToServer a =>
        by_cases hall : (decide (st.serverUsed < st.allowed) && F.isElem (d, a)) = true
        · have ⟨hlt, ha⟩ := (Bool.and_eq_true _ _).mp hall
          supp_cases hrun [hall, ProbOracleComp.runWith_bind,
            F.runWith_queryOMDHEval_of_isElem d k le_rfl ha, ProbOracleComp.runWith_pure, pmf_norm]
          exact { hinv with
            evalCount_eq := by simpa only [Nat.add_right_cancel_iff] using hinv.evalCount_eq
            serverUsed_le := of_decide_eq_true hlt
            used_eq := fun _ => hinv.used_eq hwf
            won_accept := fun hw => absurd (hwf ▸ hw) Bool.false_ne_true }
        · exact hpure (by simpa only [hall, Bool.false_eq_true, ↓reduceIte] using hrun) hinv
      | _ => exact hpure hrun hinv
    · dsimp only at hrun
      split_ifs at hrun
      · supp_cases hrun [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq]
          with ⟨⟨⟨_, _⟩, _⟩, hro, ⟨rfl, rfl⟩, rfl⟩
        exact omROStep_inv F outBits κ d k roQ st om hinv hwf hro
      · exact hpure hrun hinv
    · supp_cases hrun [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq]
        with ⟨⟨⟨_, _⟩, _⟩, hro, ⟨rfl, rfl⟩, rfl⟩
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
      have hcl := (closeTo_stepH1OtherList F κ d' x st.h1Other).map
        (fun (w, ho') =>
          (OPRFROValue.groupElem w, ({ (omStateProj F d (st, om)).1 with h1Other := ho' }, false)))
      rw [PMF.map_comp] at hcl
      simpa only [← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq,
        omStateProj, hwon] using hcl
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
      by_cases hmatch : (u == F.encode d ((k * (u0 : ZMod (F.order d))) • F.generator d)) = true
      · simp only [hmatch, ↓reduceIte]
        by_cases hlt : st.used < st.allowed
        · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm]
          rw [← eval_stepTableList_map outBits κ x st.table, PMF.map_comp]
          simpa only [← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq, hwon,
            lookup_cons_eq_update] using (CloseTo.refl _).mono zero_le
        · simpa only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def,
            lookup_cons_eq_update] using (CloseTo.refl _).mono zero_le
      · simpa only [hmatch, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
          ← PMF.bind_pure_comp, Function.comp_def, hwon, lookup_cons_eq_update] using
          (CloseTo.refl _).mono zero_le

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
  simpa only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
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
  have hpure {r : OPRFExecSpec F q} {st' : OMRedState} {om' : F.OneMoreGapDHState d}
      {s₁ : UnifiedState F d × Bool} (h : s₁ = omStateProj F d (st', om')) :
      CloseTo (PMF.pure (r, s₁))
        (((ProbOracleComp.runWith (F.oneMoreGapDHOracle d k) (pure (r, st')) om').map
          fun ((r', st''), om'') => (r', (st'', om''))).map (Prod.map id (omStateProj F d)))
        ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [h, ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq] using
      (CloseTo.refl _).mono zero_le
  have hst0 : ((omStateProj F d (st, om)).1, false) = omStateProj F d (st, om) :=
    Prod.ext rfl hbad.symm
  rw [← hst0, OracleComp.withBadFlag_false]
  simp only [omStepEval, oprfOMStep, hwon, Bool.false_eq_true, ↓reduceIte]
  rcases q with ⟨i, qi⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
  · simp only [unifiedStep]
    by_cases hi : i = 1
    · subst hi
      simp only [h1, ↓reduceIte]
      exact hpure hst0
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h0, hi, ↓reduceIte]
      cases qi with
      | params | eval _ | poll => exact hpure hst0
      | allow => exact hpure (by simp only [omStateProj, hwon])
      | serverEval _ =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, pmf_norm]
        refine closeTo_stepH1Fn_ensureOMH1_bind F d k _ st om hinv
          fun _ _ _ _ _ _ _ _ _ _ => ?_
        dsimp only [omStateProj]
        rw [← eval_stepTableList_map outBits κ _ st.table, PMF.map_comp]
        simpa only [← PMF.bind_pure_comp, pmf_norm, Function.comp_def, Prod.map,
          id_eq, omStateProj, hwon] using (CloseTo.refl _).mono zero_le
  · exact hpure hst0
  · cases nq with
    | readParams | readResponse => exact hpure hst0
    | readBlinded | deliverToClient _ =>
      simp only [unifiedStep, omStateProj, Option.map_none]
      exact hpure (by simp only [omStateProj, hwon])
    | deliverToServer a =>
      simp only [unifiedStep, omStateProj, allowDeliverToServer, h0, h1, not_false_eq_true,
        decide_true, Bool.true_and, Bool.and_true, ↓reduceIte]
      by_cases hall : (decide (st.serverUsed < st.allowed) && F.isElem (d, a)) = true
      · have ha := ((Bool.and_eq_true _ _).mp hall).2
        simp only [hall, ↓reduceIte, ProbOracleComp.runWith_bind,
          F.runWith_queryOMDHEval_of_isElem d k le_rfl ha, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map, id_eq, omStateProj]
        exact (CloseTo.refl _).mono zero_le
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact hpure (by simp only [omStateProj, hwon])
  · by_cases hi : i = 1
    · subst hi
      simp only [unifiedStep, h1, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
      exact omStepEval_close_ro_wrap F outBits κ d k roQ st om hinv hwon
        (fun v => .inr (.inr (.inl (some v))))
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [unifiedStep, h0, hi, ↓reduceIte]
      exact hpure hst0
  · simp only [unifiedStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      pmf_norm, Prod.map, id_eq]
    exact omStepEval_close_ro_wrap F outBits κ d k roQ st om hinv hwon
      (fun v => .inr (.inr (.inr v)))

private theorem omStateProj_empty (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    omStateProj F d ({}, {}) = ({}, false) := by
  refine Prod.ext (UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_) rfl
  · funext q'
    cases q' <;> rfl
  · funext ⟨o, _⟩
    cases o <;> rfl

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
  simp only [oprfOMGapDHRed, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.bind_map, Function.comp_def]
  have hwin_le := Probability.PMF.map_true_mono
    (ProbOracleComp.runWith (omStepEval F outBits κ d k) (absorbAdversary {1} A Z κ z) ({}, {}))
    (E := fun x => x.2.1.won) (F := fun x => F.oneMoreGapDHAccept d k x.2.2 x.2.1.solved)
    fun x hx hw => (ProbOracleComp.runWith_invariant (omStepEval F outBits κ d k) (OMInv F d k)
      (fun r st h _ _ hy => omStepEval_inv F outBits κ d k r st h hy)
      _ ({}, {}) (omInv_empty F d k) x.1 x.2 hx).won_accept hw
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
  have hslack : (q : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      (((q : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    exact congrArg ENNReal.ofNNReal (by ring)
  rw [DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage]
  refine ENNReal.coe_le_coe.mp ?_
  simp only [Game.succProbability, ENNReal.coe_add,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), oprfBadGame,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHGame,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment]
  refine Probability.PMF.bind_apply_le_add_const_on_support (gen κ).eval true fun d hd =>
    Probability.PMF.bind_apply_le_add_const_on_support
      (PMF.uniformOfFintype (ZMod (F.order d))) true fun k _ => hslack ▸ hpt d hd k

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
