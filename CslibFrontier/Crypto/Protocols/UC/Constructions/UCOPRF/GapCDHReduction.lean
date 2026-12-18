/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Honest-Parties (`C = ∅`) Gap-CDH Reduction for `2HashDH` UC OPRF

Tight black-box Gap-CDH reduction for Karn Seth's `2HashDH` UC OPRF (`oprfReal` realizing `foprf`
with simulator `oprfSim`) when both server `0` and client `1` are honest (`C = ∅`), in this
library's local pull-based programmable-RO UC word model.

Given a Gap-CDH challenge `(1^κ, d, u = a • g, v = b • g)` and fixed-base DDH oracle `O_b`:

* Every same-group query `H₁(d, x)` samples a fresh nonzero exponent `r_x` via
  `F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d` and returns `r_x • u = (r_x * a) • g`, with no
  query-guessing loss.
* Every honest-client blinded message uses a fresh nonzero `r_sim`, and `deliverToServer` answers
  with `r_sim • v = (r_sim * b) • g`.
* Every fresh query `H₂(x, w)` queries the DDH oracle on `(r_x • u, w)`; on acceptance (and valid
  group membership `F.isElem (d, w)`), it recovers `r_x⁻¹ • w = (a * b) • g` via `powMod` Fermat
  inversion and freezes further state transitions.

The uniform strict oracle-PPT efficiency certificate (`isOraclePPTOn_oprfGapCDHRed`) and
asymptotic `GapCDH` theorem (`negligible_sampled_advantage_oprf_empty_of_gapCDH`) live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/GapCDHPPT.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.GapRedState`,
  `Cslib.Crypto.Protocols.UC.OPRF.ensureGapH1`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfGapROStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfGapStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfGapCDHRed`: explicit `C = ∅` Gap-CDH reduction.
* `Cslib.Crypto.Protocols.UC.OPRF.GapReplyInv`: reply-fit state invariant for `oprfGapStep`
  against arbitrary external oracles.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_oprfGapCDHRed`: every `q`-query-bounded absorbed
  execution yields a `q`-query `GapCDH` solver.
* `Cslib.Crypto.Protocols.UC.OPRF.succProbability_oprfBadGame_empty_le_gapCDH`,
  `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_empty_le_gapCDH`,
  `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_sampled_empty_le_gapCDH`: concrete `C = ∅`
  Gap-CDH bounds on `oprfBadGame` and real-vs-ideal UC distinguishing advantage.

All definitions and theorems here are original formalizations for this library's pull-based
programmable-RO UC word model (building on `RealUnified.lean`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### `C = ∅` Gap-CDH reduction -/

/-- State of the `C = ∅` Gap-CDH reduction handler `oprfGapStep`. -/
structure GapRedState : Type where
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Number of blinded requests answered by the honest server. -/
  serverUsed : ℕ := 0
  /-- Pending honest-client session `(input, r_sim)` where `1 ≤ r_sim < F.order d`. -/
  pending : Option (List Bool × ℕ) := none
  /-- Outgoing honest-server response `r_sim • v`. -/
  resp : Option (List Bool) := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Re-randomization exponent table `x ↦ r_x` (`H₁(d, x) = r_x • u`). -/
  h1 : List (List Bool × ℕ) := []
  /-- Lazy off-group `H₁(d', x)` cache (`(encDesc d', x) ↦ w`). -/
  h1Other : List ((List Bool × List Bool) × List Bool) := []
  /-- Direct `H₂(x, w)` digest cache. -/
  h2 : List ((List Bool × List Bool) × ℕ) := []
  /-- Extracted Gap-CDH solution `F.encode d ((a * b) • g)`, once found. -/
  solution : Option (List Bool) := none
  /-- Lazy honest-server `foprf` random-function table (`x ↦ y`). -/
  table : List (List Bool × ℕ) := []
  deriving DecidableEq, Repr

/-- Ensure `x` has a nonzero re-randomization exponent in `st.h1`. -/
@[expose] noncomputable def ensureGapH1 (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (x : List Bool) (h1 : List (List Bool × ℕ)) : ProbComp (ℕ × List (List Bool × ℕ)) :=
  match h1.lookup x with
  | some r => pure (r, h1)
  | none => do
    let r ← F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d
    return (r, (x, r) :: h1)

/-- Random-oracle transition step of the `C = ∅` Gap-CDH reduction. -/
@[expose] noncomputable def oprfGapROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (roQ : OPRFROQuery F) (st : GapRedState) :
    FunctionOracleComp Unit (OPRFROValue × GapRedState) :=
  let κ := inp.secParam
  let d := inp.groupParameters
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then do
      let (r, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d x st.h1)
      return (.groupElem (F.smul (d, r, inp.leftPublic)), { st with h1 := h1' })
    else do
      let (w, ho') ← ProbOracleComp.sample (stepH1OtherList F κ d' x st.h1Other)
      return (.groupElem w, { st with h1Other := ho' })
  | .hashOut x w =>
    match st.h2.lookup (x, w) with
    | some y => pure (.digest y, st)
    | none => do
      let (r, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d x st.h1)
      let isDH ← queryDDHWord (F.smul (d, r, inp.leftPublic)) w
      let y ← ProbOracleComp.sample (dyadicSample outBits κ)
      let sol := if isDH && F.isElem (d, w) then
          some (F.smul (d, powMod (F.order d) r (F.order d - 2), w))
        else none
      return (.digest y, { st with h1 := h1', h2 := ((x, w), y) :: st.h2, solution := sol })

/-- Full `OPRFExecSpec F` transition handler of the `C = ∅` Gap-CDH reduction. Once
`st.solution.isSome`, it freezes state and returns dummy replies without further oracle calls. -/
@[expose] noncomputable def oprfGapStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : GapRedState) :
    FunctionOracleComp Unit (OPRFExecSpec F q × GapRedState) :=
  let κ := inp.secParam
  let d := inp.groupParameters
  if st.solution.isSome then pure (oprfDummyReply F d q, st)
  else match q with
  | .inl (i, x) =>
    if i = 0 then match x with
      | .params => pure (some (.params d), st)
      | .allow => pure (none, { st with allowed := st.allowed + 1 })
      | .serverEval msg => do
        let (_, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d msg st.h1)
        let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
        return (some (.value y), { st with h1 := h1', table := tab' })
      | .eval _ | .poll => pure (none, st)
    else match x with
      | .params => pure (some (.params d), st)
      | .eval msg => match st.pending with
        | none => do
          let (_, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d msg st.h1)
          let rSim ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d)
          return (none, { st with h1 := h1', pending := some (msg, rSim), ready := none })
        | some _ => pure (none, st)
      | .poll => pure (st.ready.map .value, st)
      | .serverEval _ | .allow => pure (none, st)
  | .inr (.inl _) => pure (.inl none, st)
  | .inr (.inr (.inl netQ)) => match netQ with
    | .readParams => pure (.inr (.inl (.params d)), st)
    | .readBlinded =>
      pure (.inr (.inl (.msg (st.pending.map fun p =>
        F.smul (d, p.2, F.encode d (F.generator d))))), st)
    | .readResponse => pure (.inr (.inl (.msg st.resp)), st)
    | .deliverToServer a => match st.pending with
      | some (_, rSim) =>
        let blinded := F.smul (d, rSim, F.encode d (F.generator d))
        if allowDeliverToServer F ∅ d st.serverUsed st.allowed st.resp (some blinded) a then
          pure (.inr (.inl .ack), { st with
            resp := some (F.smul (d, rSim, inp.rightPublic)), serverUsed := st.serverUsed + 1 })
        else pure (.inr (.inl .ack), st)
      | none => pure (.inr (.inl .ack), st)
    | .deliverToClient b => match st.pending with
      | none => pure (.inr (.inl .ack), st)
      | some (msg, _) =>
        if allowDeliverToClient F ∅ d st.resp b then do
          let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
          return (.inr (.inl .ack), { st with
            pending := none, resp := none, ready := some y, table := tab' })
        else pure (.inr (.inl .ack), st)
  | .inr (.inr (.inr (.inl _))) => pure (.inr (.inr (.inl none)), st)
  | .inr (.inr (.inr (.inr roQ))) => do
    let (v, st') ← oprfGapROStep F outBits inp roQ st
    return (.inr (.inr (.inr v)), st')

/-- Tight `C = ∅` reduction from `(A, Z, draw)` to `DecodablePrimeOrderGroupFamily.GapCDH`. -/
@[expose] noncomputable def oprfGapCDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) : F.GapCDHAdversary := fun inp =>
  let d := inp.groupParameters
  if !(F.isElem (d, inp.leftPublic) && F.isElem (d, inp.rightPublic)) then
    pure []
  else if inp.leftPublic == F.encode d 0 then
    pure (F.encode d 0)
  else do
    let z ← ProbOracleComp.sample (draw inp.secParam)
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (oprfGapStep F outBits inp))
      (absorbAdversary ∅ A Z inp.secParam z)).run {}
    return res.2.solution.getD []

/-! ### Query bound -/

private theorem qb_sample_bind {α β : Type} {p : ProbComp α}
    {f : α → FunctionOracleComp Unit β} {n : ℕ}
    (hf : ∀ a, (f a).IsQueryBounded n) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded n := by
  rw [← Nat.zero_add n]
  exact (ProbOracleComp.IsQueryBounded.sample p).bind hf

private theorem isQueryBounded_oprfGapROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (roQ : OPRFROQuery F) (st : GapRedState) :
    (oprfGapROStep F outBits inp roQ st).IsQueryBounded 1 := by
  cases roQ with
  | hashGroup d' x =>
    dsimp only [oprfGapROStep]
    split_ifs <;> exact qb_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
  | hashOut x w =>
    dsimp only [oprfGapROStep]
    cases st.h2.lookup (x, w) with
    | some _ => exact OracleComp.IsCostBounded.pure _ 1
    | none =>
      refine qb_sample_bind fun _ => ?_
      rw [← Nat.add_zero 1]
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query ((), _))).bind fun _ =>
        qb_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_oprfGapStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : GapRedState) :
    (oprfGapStep F outBits inp q st).IsQueryBounded 1 := by
  dsimp only [oprfGapStep]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ 1
  · rcases q with ⟨i, x⟩ | (_ | (nq | (_ | roQ)))
    · dsimp only; split_ifs
      · cases x with
        | serverEval _ =>
          exact qb_sample_bind fun _ => qb_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
        | _ => exact OracleComp.IsCostBounded.pure _ 1
      · cases x with
        | eval _ =>
          cases st.pending with
          | none =>
            exact qb_sample_bind fun _ => qb_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
          | some _ => exact OracleComp.IsCostBounded.pure _ 1
        | _ => exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1
    · cases nq with
      | deliverToServer _ =>
        cases st.pending with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some _ => dsimp only; split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
      | deliverToClient _ =>
        cases st.pending with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some _ =>
          dsimp only; split_ifs
          · exact qb_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
      | _ => exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1
    · rw [← Nat.add_zero 1]
      exact (isQueryBounded_oprfGapROStep F outBits inp roQ st).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- Each UC query handled by `oprfGapCDHRed` issues at most `1` DDH oracle call, so a
`q`-query-bounded absorbed execution yields a `q`-query `GapCDH` adversary. -/
theorem isQueryBounded_oprfGapCDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : GapCDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary ∅ A Z inp.secParam z).IsQueryBounded q) :
    (oprfGapCDHRed F outBits A Z draw inp).IsQueryBounded q := by
  unfold oprfGapCDHRed; dsimp only
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ q
  · exact OracleComp.IsCostBounded.pure _ q
  · refine qb_sample_bind fun z => ?_
    have hrun := ProbOracleComp.IsCostBounded.run_interpret
      (cost := fun _ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) => 1)
      (cost' := fun _ : Unit × List Bool => 1)
      (fun req st => isQueryBounded_oprfGapStep F outBits inp req st)
      (hQ z) ({} : GapRedState)
    rw [← Nat.add_zero q]
    exact hrun.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-! ### Reply-fit invariant for `oprfGapStep` (arbitrary external oracle) -/

/-- Reply-fit invariant on `GapRedState` ensuring every reply produced by `oprfGapStep` against
any external oracle satisfies `OPRFReplyFits`. -/
structure GapReplyInv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (B : ℕ) (st : GapRedState) : Prop where
  /-- Any stored outgoing server response fits in `B` bits. -/
  resp : ∀ w, st.resp = some w → w.length ≤ B
  /-- Any ready client digest has binary length at most `outBits κ`. -/
  ready : ∀ y, st.ready = some y → (encNat y).length ≤ outBits κ
  /-- Any cached off-group `H₁(d', x)` image fits in `F.elemLenBound d'`. -/
  h1Other : ∀ d' x w, ((F.encDesc d', x), w) ∈ st.h1Other → w.length ≤ F.elemLenBound d'
  /-- Any cached `H₂(x, u)` digest has binary length at most `outBits κ`. -/
  h2 : ∀ p y, (p, y) ∈ st.h2 → (encNat y).length ≤ outBits κ
  /-- Any cached `foprf` table entry has binary length at most `outBits κ`. -/
  table : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits κ

/-- The initial empty `GapRedState` satisfies `GapReplyInv`. -/
theorem gapReplyInv_empty (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ B : ℕ) : GapReplyInv F outBits κ B {} :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h,
   fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

private theorem gapROStep_support_replyFits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ}
    {inp : GapCDHInput F.toPrimeOrderGroupFamily} {B : ℕ}
    (hB : F.elemLenBound inp.groupParameters ≤ B)
    (hl : F.isElem (inp.groupParameters, inp.leftPublic) = true)
    (roQ : OPRFROQuery F) (st : GapRedState) (hst : GapReplyInv F outBits inp.secParam B st)
    (hq : match roQ with | .hashGroup d' _ => F.elemLenBound d' ≤ B | .hashOut _ _ => True)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {x : (OPRFROValue × GapRedState) × ExtState}
    (hx : x ∈ (ProbOracleComp.runWith oracle
      (oprfGapROStep F outBits inp roQ st) ext).support) :
    (match x.1.1 with
      | .groupElem w => w.length ≤ B
      | .digest y => (encNat y).length ≤ outBits inp.secParam) ∧
      GapReplyInv F outBits inp.secParam B x.1.2 := by
  cases roQ with
  | hashGroup d' msg =>
    simp only [oprfGapROStep] at hx
    split_ifs at hx
    · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨r, h1'⟩, -, rfl⟩
      exact ⟨(length_smul_le_elemLenBound_of_isElem F hl).trans hB,
        ⟨hst.resp, hst.ready, hst.h1Other, hst.h2, hst.table⟩⟩
    · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨w, ho'⟩, hho, rfl⟩
      obtain ⟨hw, hho'⟩ := mem_support_stepH1OtherList_fits hst.h1Other hho
      exact ⟨hw.trans hq, ⟨hst.resp, hst.ready, hho', hst.h2, hst.table⟩⟩
  | hashOut msg w =>
    simp only [oprfGapROStep] at hx
    cases hlu : st.h2.lookup (msg, w) with
    | some y =>
      supp_cases hx [hlu, runWith_norm]
      exact ⟨hst.h2 (msg, w) y (mem_of_lookup_eq_some hlu), hst⟩
    | none =>
      supp_cases hx [hlu, runWith_norm, pmf_norm] with ⟨⟨r, h1'⟩, -, ⟨isDH, ext2⟩, -, y, hy, rfl⟩
      have hyl := mem_support_dyadicSample_length outBits inp.secParam hy
      exact ⟨hyl, ⟨hst.resp, hst.ready, hst.h1Other,
        fun p y' hm => (List.mem_cons.mp hm).elim (by rintro ⟨⟩; exact hyl) (hst.h2 p y'),
        hst.table⟩⟩

/-- Every supported transition of `oprfGapStep` against an arbitrary external oracle preserves
`GapReplyInv` and produces replies satisfying `OPRFReplyFits`. -/
theorem gapStep_support_replyFits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ}
    {inp : GapCDHInput F.toPrimeOrderGroupFamily} {B : ℕ}
    (hB : F.elemLenBound inp.groupParameters ≤ B)
    (hl : F.isElem (inp.groupParameters, inp.leftPublic) = true)
    (hr : F.isElem (inp.groupParameters, inp.rightPublic) = true)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : GapRedState) (hst : GapReplyInv F outBits inp.secParam B st)
    (hq : OPRFQueryElemBound F B q)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {rep : OPRFExecSpec F q} {st' : GapRedState} {ext' : ExtState}
    (hx : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle
      (oprfGapStep F outBits inp q st) ext).support) :
    OPRFReplyFits F inp.groupParameters B (outBits inp.secParam) q rep ∧
      GapReplyInv F outBits inp.secParam B st' := by
  suffices ∀ {x : (OPRFExecSpec F q × GapRedState) × ExtState},
      x ∈ (ProbOracleComp.runWith oracle (oprfGapStep F outBits inp q st) ext).support →
      OPRFReplyFits F inp.groupParameters B (outBits inp.secParam) q x.1.1 ∧
        GapReplyInv F outBits inp.secParam B x.1.2 from this hx
  intro x hx
  simp only [oprfGapStep] at hx
  split_ifs at hx
  · supp_cases hx [runWith_norm]
    exact ⟨oprfReplyFits_dummy F inp.groupParameters B (outBits inp.secParam) q, hst⟩
  · rcases q with ⟨i, xq⟩ | (_ | (nq | (_ | roQ)))
    · dsimp only at hx
      split_ifs at hx
      · cases xq with
        | serverEval msg =>
          supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨_, h1'⟩, -, ⟨y, tab'⟩, htab, rfl⟩
          obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst.table htab
          exact ⟨hy, ⟨hst.resp, hst.ready, hst.h1Other, hst.h2, htab'⟩⟩
        | _ =>
          supp_cases hx [runWith_norm]
          first | exact ⟨rfl, hst⟩ | exact ⟨trivial, { hst with }⟩
      · cases xq with
        | eval msg =>
          cases hp : st.pending with
          | some _ =>
            supp_cases hx [hp, runWith_norm]
            exact ⟨trivial, hst⟩
          | none =>
            supp_cases hx [hp, runWith_norm, pmf_norm] with ⟨⟨_, h1'⟩, -, rSim, -, rfl⟩
            exact ⟨trivial, ⟨hst.resp, fun _ h => by simp at h, hst.h1Other, hst.h2, hst.table⟩⟩
        | poll =>
          supp_cases hx [runWith_norm]
          exact ⟨by cases hry : st.ready with
            | none => simp [OPRFReplyFits]
            | some y => exact hst.ready y hry, hst⟩
        | _ =>
          supp_cases hx [runWith_norm]
          first | exact ⟨rfl, hst⟩ | exact ⟨trivial, { hst with }⟩
    · supp_cases hx [runWith_norm]
      exact ⟨trivial, hst⟩
    · cases nq with
      | readParams =>
        supp_cases hx [runWith_norm]
        exact ⟨rfl, hst⟩
      | readBlinded =>
        supp_cases hx [runWith_norm]
        exact ⟨by cases hp : st.pending with
          | none => simp [OPRFReplyFits]
          | some p => exact (F.length_smul_encode_le_elemLenBound _ p.2 (F.generator _)).trans hB,
          hst⟩
      | readResponse =>
        supp_cases hx [runWith_norm]
        exact ⟨by cases hrs : st.resp with
          | none => simp [OPRFReplyFits]
          | some w => exact hst.resp w hrs, hst⟩
      | deliverToServer a =>
        cases hp : st.pending with
        | none =>
          supp_cases hx [hp, runWith_norm]
          exact ⟨trivial, hst⟩
        | some p =>
          simp only [hp] at hx
          split_ifs at hx
          · supp_cases hx [runWith_norm]
            refine ⟨trivial, ⟨fun w hw => ?_, hst.ready, hst.h1Other, hst.h2, hst.table⟩⟩
            simp only [Option.some.injEq] at hw
            subst hw
            exact (length_smul_le_elemLenBound_of_isElem F hr).trans hB
          · supp_cases hx [runWith_norm]
            exact ⟨trivial, hst⟩
      | deliverToClient b =>
        cases hp : st.pending with
        | none =>
          supp_cases hx [hp, runWith_norm]
          exact ⟨trivial, hst⟩
        | some p =>
          simp only [hp] at hx
          split_ifs at hx
          · supp_cases hx [runWith_norm, pmf_norm] with ⟨⟨y, tab'⟩, htab, rfl⟩
            obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst.table htab
            refine ⟨trivial, ⟨fun _ h => by simp at h, fun _ hy' => ?_,
              hst.h1Other, hst.h2, htab'⟩⟩
            simp only [Option.some.injEq] at hy'
            exact hy' ▸ hy
          · supp_cases hx [runWith_norm]
            exact ⟨trivial, hst⟩
    · supp_cases hx [runWith_norm]
      exact ⟨trivial, hst⟩
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨v, st'⟩, ext'⟩, hv, rfl⟩
      have hro := gapROStep_support_replyFits hB hl roQ st hst
        (by cases roQ <;> exact hq) oracle ext hv
      cases v <;> exact hro

/-! ### Concrete `C = ∅` Gap-CDH coupling and bound -/

private def toUnitNZ (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (r : ℕ) :
    (ZMod (F.order d))ˣ :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  if h : (r : ZMod (F.order d)) = 0 then 1 else Units.mk0 (r : ZMod (F.order d)) h

private theorem toUnitNZ_val_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < F.order d) :
    ((toUnitNZ F d r : (ZMod (F.order d))ˣ) : ZMod (F.order d)) = (r : ZMod (F.order d)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hne : (r : ZMod (F.order d)) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r (F.order d)).mp h0)) (by omega)
  simp [toUnitNZ, hne]

private def gapStateProj (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : (ZMod (F.order d))ˣ) (st : GapRedState) : UnifiedState F d × Bool :=
  ({ allowed := st.allowed, used := 0, serverUsed := st.serverUsed,
     pending := st.pending.map fun p => (p.1, toUnitNZ F d p.2),
     resp := st.resp, ready := st.ready,
     h1 := fun x => (st.h1.lookup x).map fun r => toUnitNZ F d r * a,
     h1Other := lookupH1Other F st.h1Other,
     h2 := fun p => st.h2.lookup p, table := lookupTab st.table },
   st.solution.isSome)

private def GapInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d)) (st : GapRedState) : Prop :=
  (∀ x r, (x, r) ∈ st.h1 → 1 ≤ r ∧ r < F.order d) ∧
  (∀ x r, st.pending = some (x, r) → 1 ≤ r ∧ r < F.order d) ∧
  (∀ w, st.solution = some w → w = F.encode d (((a : ZMod (F.order d)) * b) • F.generator d))

private theorem mem_support_ensureGapH1 {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {x : List Bool} {h1 : List (List Bool × ℕ)}
    (hh1 : ∀ x' r', (x', r') ∈ h1 → 1 ≤ r' ∧ r' < F.order d)
    {r : ℕ} {h1' : List (List Bool × ℕ)} (hm : (r, h1') ∈ (ensureGapH1 F κ d x h1).eval.support) :
    (1 ≤ r ∧ r < F.order d) ∧ (∀ x' r', (x', r') ∈ h1' → 1 ≤ r' ∧ r' < F.order d) := by
  simp only [ensureGapH1] at hm
  cases hlu : h1.lookup x with
  | some r₀ =>
    simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hh1 x r (mem_of_lookup_eq_some hlu), hh1⟩
  | none =>
    simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨r₀, hr₀, rfl, rfl⟩
    have hb := F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr₀
    exact ⟨hb, fun x' r' hmem => (List.mem_cons.mp hmem).elim (by rintro ⟨⟩; exact hb) (hh1 x' r')⟩

private theorem closeTo_ensureGapH1 (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (a : (ZMod (F.order d))ˣ) (x : List Bool) (h1 : List (List Bool × ℕ)) :
    CloseTo (stepH1Fn F d x (fun x' => (h1.lookup x').map fun r => toUnitNZ F d r * a))
      ((ensureGapH1 F κ d x h1).eval.map fun (r, h1') =>
        (toUnitNZ F d r * a, fun x' => (h1'.lookup x').map fun r' => toUnitNZ F d r' * a))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  classical
  simp only [stepH1Fn, ensureGapH1]
  cases hlu : h1.lookup x with
  | some r =>
    have hlu' : (h1.lookup x).map (fun r => toUnitNZ F d r * a) = some (toUnitNZ F d r * a) := by
      simp [hlu]
    rw [RandomOracle.answer_of_some _ (fun x' => (h1.lookup x').map fun r => toUnitNZ F d r * a) x
      _ hlu']
    simpa [PMF.pure_map] using (CloseTo.refl _).mono zero_le
  | none =>
    have hlu' : (h1.lookup x).map (fun r => toUnitNZ F d r * a) = none := by simp [hlu]
    rw [RandomOracle.answer_of_none _ (fun x' => (h1.lookup x').map fun r => toUnitNZ F d r * a) x
      hlu']
    let f : (ZMod (F.order d))ˣ →
        (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) := fun t =>
      (t, Function.update (fun x' => (h1.lookup x').map fun r => toUnitNZ F d r * a) x (some t))
    have hL : (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map f =
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map (· * a)).map f := by
      change (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map f =
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map (Equiv.mulRight a)).map f
      rw [PMF.uniformOfFintype_map_equiv (Equiv.mulRight a)]
    have hR : ((F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d >>= fun r =>
          pure (r, (x, r) :: h1)).eval.map fun (r, h1') =>
            (toUnitNZ F d r * a, fun x' => (h1'.lookup x').map fun r' => toUnitNZ F d r' * a)) =
        ((F.toPrimeOrderGroupFamily.sampleNonzeroExpUnit κ d).eval.map (· * a)).map f := by
      simp only [PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg (fun g => (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval.map g) ?_
      funext r
      have hupd : (fun x' => (((x, r) :: h1).lookup x').map fun r' => toUnitNZ F d r' * a) =
          Function.update (fun x' => (h1.lookup x').map fun r => toUnitNZ F d r * a) x
            (some (toUnitNZ F d r * a)) := by
        funext x'; by_cases hx : x' = x
        · subst hx; simp [List.lookup]
        · simp [List.lookup, hx, beq_false_of_ne hx]
      simp only [f, hupd]; rfl
    rw [hL, hR]
    exact ((F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExpUnit κ d).map (· * a)).map f

private noncomputable def gapStepEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : GapRedState) :
    PMF (OPRFExecSpec F q × GapRedState) :=
  ((oprfGapStep F outBits ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩
    q st).run fun req => pure (F.ddhFunctionOracle d b req.2)).eval

private theorem gapInv_empty (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d)) : GapInv F d a b {} :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩

private theorem gapStepEval_freeze (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : GapRedState)
    (hw : st.solution.isSome = true) {x : OPRFExecSpec F q × GapRedState}
    (hx : x ∈ (gapStepEval F outBits κ d a b q st).support) :
    x.2.solution.isSome = true := by
  supp_cases hx [gapStepEval, oprfGapStep, hw, ProbOracleComp.run_pure]
  exact hw

private theorem ddhOraclePred_gap_eq_beq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d)) {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < F.order d)
    (w : List Bool) :
    (F.ddhOraclePred d b (F.smul (d, r, F.encode d (a • F.generator d))) w && F.isElem (d, w)) =
      (w == F.encode d ((b * ((toUnitNZ F d r * a : (ZMod (F.order d))ˣ) :
        ZMod (F.order d))) • F.generator d)) := by
  rw [F.smul_encode, Units.smul_def, smul_smul, Bool.eq_iff_iff, Bool.and_eq_true,
    F.ddhOraclePred_eq_true_iff, beq_iff_eq]
  refine ⟨fun ⟨⟨U, hU1, hU2⟩, _⟩ => ?_, fun hw =>
    ⟨⟨((r : ZMod (F.order d)) * a) • F.generator d, rfl, by
      rw [hw, smul_smul, Units.val_mul, toUnitNZ_val_eq F d hr1 hrlt]⟩,
     hw ▸ F.isElem_encode d _⟩⟩
  rw [hU2, F.encode_injective d hU1.symm, smul_smul, Units.val_mul, toUnitNZ_val_eq F d hr1 hrlt]

private theorem closeTo_stepH1Fn_ensureGapH1_bind (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (a : (ZMod (F.order d))ˣ) (x : List Bool) (h1 : List (List Bool × ℕ))
    (hh1 : ∀ x' r', (x', r') ∈ h1 → 1 ≤ r' ∧ r' < F.order d) {γ : Type*}
    {k₁ : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) → PMF γ}
    {k₂ : ℕ × List (List Bool × ℕ) → PMF γ} {ε : ℝ≥0∞}
    (hk : ∀ r h1', (r, h1') ∈ (ensureGapH1 F κ d x h1).eval.support → 1 ≤ r → r < F.order d →
      CloseTo (k₁ (toUnitNZ F d r * a, fun x' => (h1'.lookup x').map fun r' => toUnitNZ F d r' * a))
        (k₂ (r, h1')) ε) :
    CloseTo ((stepH1Fn F d x (fun x' => (h1.lookup x').map fun r => toUnitNZ F d r * a)).bind k₁)
      ((ensureGapH1 F κ d x h1).eval.bind k₂) (((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  refine ((closeTo_ensureGapH1 F κ d a x h1).bind_left k₁).trans ?_
  rw [PMF.bind_map]
  exact CloseTo.bind_right _ fun ⟨r, h1'⟩ hm =>
    have hr := (mem_support_ensureGapH1 hh1 hm).1
    hk r h1' hm hr.1 hr.2

private theorem gapStepEval_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : GapRedState)
    (hinv : GapInv F d a b st) {x : OPRFExecSpec F q × GapRedState}
    (hx : x ∈ (gapStepEval F outBits κ d a b q st).support) :
    GapInv F d a b x.2 := by
  simp only [gapStepEval, oprfGapStep] at hx
  split_ifs at hx
  · supp_cases hx [ProbOracleComp.run_pure]
    exact hinv
  · rcases q with ⟨i, inp⟩ | (_ | (nq | (_ | roQ)))
    · dsimp only at hx
      split_ifs at hx
      · cases inp with
        | serverEval msg =>
          supp_cases hx [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure] with ⟨⟨r, h1'⟩, hr, -, -, rfl⟩
          exact ⟨(mem_support_ensureGapH1 hinv.1 hr).2, hinv.2.1, hinv.2.2⟩
        | _ =>
          supp_cases hx [ProbOracleComp.run_pure]
          exact hinv
      · cases inp with
        | eval msg =>
          cases hp : st.pending with
          | some _ =>
            supp_cases hx [hp, ProbOracleComp.run_pure]
            exact hinv
          | none =>
            supp_cases hx [hp, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_pure] with ⟨⟨r, h1'⟩, hr, rSim, hrSim, rfl⟩
            refine ⟨(mem_support_ensureGapH1 hinv.1 hr).2, fun _ _ heq => ?_, hinv.2.2⟩
            cases heq
            exact F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hrSim
        | _ =>
          supp_cases hx [ProbOracleComp.run_pure]
          exact hinv
    · supp_cases hx [ProbOracleComp.run_pure]
      exact hinv
    · cases nq with
      | deliverToServer _ =>
        cases hp : st.pending with
        | none =>
          supp_cases hx [hp, ProbOracleComp.run_pure]
          exact hinv
        | some _ =>
          simp only [hp] at hx
          split_ifs at hx <;>
            (supp_cases hx [ProbOracleComp.run_pure]; simpa only [GapInv, hp] using hinv)
      | deliverToClient _ =>
        cases hp : st.pending with
        | none =>
          supp_cases hx [hp, ProbOracleComp.run_pure]
          exact hinv
        | some _ =>
          simp only [hp] at hx
          split_ifs at hx
          · supp_cases hx [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_pure] with ⟨⟨y, tab'⟩, -, rfl⟩
            exact ⟨hinv.1, fun _ _ h => by simp at h, hinv.2.2⟩
          · supp_cases hx [ProbOracleComp.run_pure]
            exact hinv
      | _ =>
        supp_cases hx [ProbOracleComp.run_pure]
        exact hinv
    · supp_cases hx [ProbOracleComp.run_pure]
      exact hinv
    · cases roQ with
      | hashGroup d' msg =>
        simp only [oprfGapROStep] at hx
        split_ifs at hx
        · supp_cases hx [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure] with ⟨⟨v, st'⟩, ⟨⟨r, h1'⟩, hr, he1⟩, rfl⟩
          cases he1
          exact ⟨(mem_support_ensureGapH1 hinv.1 hr).2, hinv.2.1, hinv.2.2⟩
        · supp_cases hx [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure] with ⟨⟨v, st'⟩, ⟨⟨w, ho'⟩, -, he1⟩, rfl⟩
          cases he1
          exact hinv
      | hashOut msg w =>
        simp only [oprfGapROStep] at hx
        cases hlu : st.h2.lookup (msg, w) with
        | some _ =>
          supp_cases hx [hlu, ProbOracleComp.run_bind, ProbOracleComp.run_pure]
          exact hinv
        | none =>
          supp_cases hx [hlu, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure, F.run_queryDDHWord] with
            ⟨⟨v, st'⟩, ⟨⟨r, h1'⟩, hr, y, -, he1⟩, rfl⟩
          cases he1
          obtain ⟨⟨hr1, hrlt⟩, hh1'⟩ := mem_support_ensureGapH1 hinv.1 hr
          refine ⟨hh1', hinv.2.1, fun w' hw' => ?_⟩
          by_cases hddh : (F.ddhOraclePred d b
              (F.smul (d, r, F.encode d (a • F.generator d))) w && F.isElem (d, w)) = true
          · simp only [hddh, ↓reduceIte, Option.some.injEq] at hw'
            subst hw'
            rw [ddhOraclePred_gap_eq_beq F d a b hr1 hrlt w, beq_iff_eq, Units.val_mul,
              toUnitNZ_val_eq F d hr1 hrlt] at hddh
            rw [hddh]
            exact smul_powMod_inv_eq F d hr1 hrlt (a : ZMod (F.order d)) b
          · simp [hddh] at hw'

private theorem gapStepEval_replyFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d)) (B : ℕ)
    (hB : F.elemLenBound d ≤ B)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : GapRedState)
    (hst : GapReplyInv F outBits κ B st) (hq : OPRFQueryElemBound F B q)
    {x : OPRFExecSpec F q × GapRedState}
    (hx : x ∈ (gapStepEval F outBits κ d a b q st).support) :
    OPRFReplyFits F d B (outBits κ) q x.1 ∧ GapReplyInv F outBits κ B x.2 := by
  rw [gapStepEval, ← runWith_unit_map_fst (fun req : Unit × List Bool =>
    F.ddhFunctionOracle d b req.2), PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨⟨rep, st'⟩, ⟨⟩⟩, hy, rfl⟩
  exact gapStep_support_replyFits hB (F.isElem_encode d _) (F.isElem_encode d _) q st hst hq
    (fun req () => PMF.pure (F.ddhFunctionOracle d b req.2, ())) () hy

private theorem gapStepEval_close_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d))
    (roQ : OPRFROQuery F) (st : GapRedState) (hinv : GapInv F d a b st)
    (hsol : st.solution = none) :
    CloseTo (unifiedROStep F outBits κ ∅ d b false roQ (gapStateProj F d a st).1)
      ((((oprfGapROStep F outBits
          ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩ roQ st).run
        fun req => pure (F.ddhFunctionOracle d b req.2)).eval).map
          (Prod.map id (gapStateProj F d a)))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  cases roQ with
  | hashGroup d' x =>
    simp only [unifiedROStep, oprfGapROStep]
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [hdd, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq]
      rw [← PMF.bind_pure_comp, ← add_zero ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)]
      refine closeTo_stepH1Fn_ensureGapH1_bind F κ d a x st.h1 hinv.1 fun r h1' _ hr1 hrlt => ?_
      simp only [Function.comp_def, gapStateProj, hsol, Option.isSome_none, F.smul_encode,
        Units.smul_def, Units.val_mul, smul_smul, toUnitNZ_val_eq F d hr1 hrlt]
      exact CloseTo.refl _
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq]
      let post : List Bool × (OPRFROQuery F → Option (List Bool)) →
          OPRFROValue × (UnifiedState F d × Bool) := fun (w, ho') =>
        (.groupElem w, ({ (gapStateProj F d a st).1 with h1Other := ho' }, false))
      have hR : ((stepH1OtherList F κ d' x st.h1Other).eval.bind fun p =>
            PMF.pure (OPRFROValue.groupElem p.1, gapStateProj F d a { st with h1Other := p.2 })) =
          ((stepH1OtherList F κ d' x st.h1Other).eval.map (Prod.map id (lookupH1Other F))).map
            post := by
        rw [PMF.map_comp, ← PMF.bind_pure_comp]
        simp only [Function.comp_def, Prod.map, id_eq, post, gapStateProj, hsol, Option.isSome_none]
      rw [hR]; exact (closeTo_stepH1OtherList F κ d' x st.h1Other).map post
  | hashOut x w =>
    simp only [unifiedROStep, oprfGapROStep]
    cases hlu : st.h2.lookup (x, w) with
    | some y =>
      simp only [hsol, Option.isSome_none, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq,
        gapStateProj, hlu]
      exact (CloseTo.refl _).mono zero_le
    | none =>
      have hlu' : (gapStateProj F d a st).1.h2 (x, w) = none := hlu
      simp only [hlu', Finset.notMem_empty, not_false_eq_true, false_and, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        F.run_queryDDHWord, pmf_norm]
      rw [← add_zero ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)]
      refine closeTo_stepH1Fn_ensureGapH1_bind F κ d a x st.h1 hinv.1 fun r h1' _ hr1 hrlt => ?_
      rw [ddhOraclePred_gap_eq_beq F d a b hr1 hrlt w]
      split_ifs with hw <;>
        (rw [← PMF.bind_pure_comp]
         simp only [Prod.map, id_eq, gapStateProj, Option.isSome_some, Option.isSome_none,
           lookup_cons_eq_update]
         exact CloseTo.refl _)

private theorem gapStepEval_close (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : GapRedState) (hinv : GapInv F d a b st) (hbad : (gapStateProj F d a st).2 = false) :
    CloseTo (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false) q (gapStateProj F d a st))
      ((gapStepEval F outBits κ d a b q st).map (Prod.map id (gapStateProj F d a)))
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have hsol : st.solution = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hbad)
  have h1le2 : ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) ≤ ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (show (1 : ℝ≥0) ≤ 2 by norm_num) zero_le)
  have hadd11 : ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; rw [← add_div, one_add_one_eq_two]
  have hwith : OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false) q
      (gapStateProj F d a st) =
      unifiedStep F outBits κ ∅ d b false q (gapStateProj F d a st).1 := by
    simp only [OracleComp.withBadFlag, hbad, Bool.false_or]
    have hid : Prod.map (id : OPRFExecSpec F q → OPRFExecSpec F q)
        (Prod.map (id : UnifiedState F d → UnifiedState F d) fun x : Bool => x) = id := by
      funext ⟨_, _, _⟩; rfl
    rw [hid, PMF.map_id]
  rw [hwith]
  simp only [gapStepEval, oprfGapStep, hsol, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases q with ⟨i, inp⟩ | (_ | (nq | (_ | roQ)))
  · simp only [unifiedStep, Finset.notMem_empty, ↓reduceIte]
    split_ifs
    · cases inp with
      | serverEval msg =>
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
          pmf_norm]
        refine (closeTo_stepH1Fn_ensureGapH1_bind F κ d a msg st.h1 hinv.1 (ε := 0)
          fun r h1' _ _ _ => ?_).mono (by rw [add_zero]; exact h1le2)
        dsimp only [gapStateProj]
        rw [← eval_stepTableList_map outBits κ msg st.table, PMF.map_comp, ← PMF.bind_pure_comp]
        simp only [Function.comp_def, Prod.map, id_eq]
        exact CloseTo.refl _
      | _ =>
        simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj, hsol,
          Option.isSome_none]
        exact (CloseTo.refl _).mono zero_le
    · cases inp with
      | eval msg =>
        cases hp : st.pending with
        | some p =>
          simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj, hp,
            Option.map_some, hsol, Option.isSome_none]
          exact (CloseTo.refl _).mono zero_le
        | none =>
          have hp' : (gapStateProj F d a st).1.pending = none := by simp [gapStateProj, hp]
          simp only [hp', ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure, pmf_norm]
          rw [← hadd11]
          refine closeTo_stepH1Fn_ensureGapH1_bind F κ d a msg st.h1 hinv.1
            (ε := ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) fun r h1' _ _ _ => ?_
          dsimp only
          simp only [Prod.map, id_eq]
          let post : (ZMod (F.order d))ˣ →
              Option (OPRFOutput F.Desc) × (UnifiedState F d × Bool) := fun rSim =>
            (none, ({ (gapStateProj F d a st).1 with
              h1 := fun x' => (h1'.lookup x').map fun r' => toUnitNZ F d r' * a,
              pending := some (msg, rSim), ready := none }, false))
          have hR : ((F.toPrimeOrderGroupFamily.sampleNonzeroExpUnit κ d).eval).map post =
              (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval.bind fun rSim =>
                PMF.pure (none, gapStateProj F d a { st with
                  h1 := h1', pending := some (msg, rSim), ready := none, solution := none }) := by
            simp only [PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_map, PMF.map_comp]
            rw [← PMF.bind_pure_comp]
            simp only [Function.comp_def, post, gapStateProj, Option.isSome_none,
              Option.map_some, toUnitNZ]
          rw [← hR]
          exact (F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExpUnit κ d).map post
      | _ =>
        simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj, hsol,
          Option.isSome_none]
        exact (CloseTo.refl _).mono zero_le
  · simp only [unifiedStep, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj,
      hsol, Option.isSome_none]
    exact (CloseTo.refl _).mono zero_le
  · cases nq with
    | readParams | readResponse =>
      simp only [unifiedStep, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj,
        hsol, Option.isSome_none]
      exact (CloseTo.refl _).mono zero_le
    | readBlinded =>
      simp only [unifiedStep, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj,
        hsol, Option.isSome_none]
      have hbl : Option.map (fun p => F.encode d (p.2 • F.generator d))
            (Option.map (fun p => (p.1, toUnitNZ F d p.2)) st.pending) =
          Option.map (fun p => F.smul (d, p.2, F.encode d (F.generator d))) st.pending := by
        cases hp : st.pending with
        | none => rfl
        | some p =>
          obtain ⟨hr1, hrlt⟩ := hinv.2.1 p.1 p.2 hp
          simp [F.smul_encode, Units.smul_def, toUnitNZ_val_eq F d hr1 hrlt]
      rw [hbl]; exact (CloseTo.refl _).mono zero_le
    | deliverToServer msg =>
      cases hp : st.pending with
      | none =>
        have hnone : ((none : Option (List Bool)) == some msg) = false := rfl
        simp only [unifiedStep, gapStateProj, hp, Option.map_none, allowDeliverToServer,
          Finset.notMem_empty, ↓reduceIte, hnone, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, hsol,
          Option.isSome_none]
        exact (CloseTo.refl _).mono zero_le
      | some p =>
        obtain ⟨hr1, hrlt⟩ := hinv.2.1 p.1 p.2 hp
        have hbl : F.encode d (toUnitNZ F d p.2 • F.generator d) =
            F.smul (d, p.2, F.encode d (F.generator d)) := by
          rw [F.smul_encode, Units.smul_def, toUnitNZ_val_eq F d hr1 hrlt]
        simp only [unifiedStep, gapStateProj, hp, Option.map_some, hbl]
        by_cases hall : allowDeliverToServer F ∅ d st.serverUsed st.allowed st.resp
            (some (F.smul (d, p.2, F.encode d (F.generator d)))) msg = true
        · have hmsg : msg = F.smul (d, p.2, F.encode d (F.generator d)) := by
            simp only [allowDeliverToServer, Finset.notMem_empty, ↓reduceIte, Bool.and_eq_true,
              beq_iff_eq, Option.some.injEq] at hall
            exact hall.1.2.2.symm
          have hresp : F.smul (d, b.val, msg) =
              F.smul (d, p.2, F.encode d (b • F.generator d)) := by
            rw [hmsg, F.smul_encode, F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val,
              smul_smul, smul_smul, mul_comm b (p.2 : ZMod (F.order d))]
          simp only [hall, ↓reduceIte, hresp, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq]
          exact (CloseTo.refl _).mono zero_le
        · simp only [hall, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm,
            Prod.map, id_eq, gapStateProj, hp, Option.map_some, hsol, Option.isSome_none]
          exact (CloseTo.refl _).mono zero_le
    | deliverToClient msg =>
      cases hp : st.pending with
      | none =>
        simp only [unifiedStep, gapStateProj, hp, Option.map_none, ProbOracleComp.run_pure,
          pmf_norm, Prod.map, id_eq, hsol, Option.isSome_none]
        exact (CloseTo.refl _).mono zero_le
      | some p =>
        simp only [unifiedStep, gapStateProj, hp, Option.map_some, Finset.notMem_empty, ↓reduceIte]
        by_cases hall : allowDeliverToClient F ∅ d st.resp msg = true
        · simp only [hall, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq, gapStateProj, Option.map_none,
            Option.isSome_none]
          rw [← eval_stepTableList_map outBits κ p.1 st.table, PMF.map_comp, ← PMF.bind_pure_comp]
          simp only [Function.comp_def, Prod.map, id_eq]
          exact (CloseTo.refl _).mono zero_le
        · simp only [hall, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm,
            Prod.map, id_eq, gapStateProj, hp, Option.map_some, hsol, Option.isSome_none]
          exact (CloseTo.refl _).mono zero_le
  · simp only [unifiedStep, Finset.notMem_empty, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm,
      Prod.map, id_eq, gapStateProj, hsol, Option.isSome_none]
    exact (CloseTo.refl _).mono zero_le
  · simp only [unifiedStep, ProbOracleComp.run_bind, ProbOracleComp.run_pure, pmf_norm, Prod.map,
      id_eq]
    have hmap := (gapStepEval_close_ro F outBits κ d a b roQ st hinv hsol).map
      (fun x : OPRFROValue × (UnifiedState F d × Bool) =>
        ((Sum.inr (Sum.inr (Sum.inr x.1)) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)), x.2))
    rw [PMF.map_comp] at hmap
    simpa only [← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq] using hmap.mono h1le2

private theorem eval_run_gapStep_eq_runWith (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a : (ZMod (F.order d))ˣ) (b : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (OPRFExecSpec F) α) :
    (ProbOracleComp.run
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (oprfGapStep F outBits
            ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩))
        P).run {})
      fun req => pure (F.ddhFunctionOracle d b req.2)).eval =
    ProbOracleComp.runWith (gapStepEval F outBits κ d a b) P {} := by
  let inp : GapCDHInput F.toPrimeOrderGroupFamily :=
    ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩
  let ddhO : Unit × List Bool → StateT Unit PMF (List Bool) :=
    fun req () => PMF.pure (F.ddhFunctionOracle d b req.2, ())
  rw [← runWith_unit_map_fst (fun req : Unit × List Bool => F.ddhFunctionOracle d b req.2),
    ProbOracleComp.runWith_run_interpret (oprfGapStep F outBits inp) ddhO P {} (), PMF.map_comp]
  have hstep : (fun q (state : GapRedState × Unit) =>
      (ProbOracleComp.runWith ddhO (StateT.run (oprfGapStep F outBits inp q) state.1) state.2).map
        fun ((a, b), c) => (a, b, c)) =
      (fun q (state : GapRedState × Unit) =>
        (gapStepEval F outBits κ d a b q state.1).map fun (r, s') => (r, s', ())) := by
    funext q ⟨st, ⟨⟩⟩
    rw [gapStepEval, ← runWith_unit_map_fst (fun req : Unit × List Bool =>
      F.ddhFunctionOracle d b req.2), PMF.map_comp]
    rfl
  rw [hstep]
  simpa only [Function.comp_def, Prod.map, id_eq] using
    ProbOracleComp.runWith_map_state
      (fun q (state : GapRedState × Unit) =>
        (gapStepEval F outBits κ d a b q state.1).map fun (r, s') => (r, s', ()))
      (gapStepEval F outBits κ d a b) Prod.fst
      (fun q ⟨st, ⟨⟩⟩ => by
        simp only [PMF.map_comp, Function.comp_def]
        exact PMF.map_id _) P ({}, ())

private theorem gapStateProj_empty (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : (ZMod (F.order d))ˣ) : gapStateProj F d a {} = ({}, false) := by
  refine Prod.ext (UnifiedState.ext rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_) rfl
  · rfl
  · funext q'; cases q' <;> rfl
  · rfl
  · funext ⟨o, x⟩; cases o <;> simp [gapStateProj, lookupTab]

private theorem bad_empty_le_gapCDH_from_step_bound (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (d : F.Desc) (a b : ZMod (F.order d)) (q : ℕ)
    (hstep : ∀ (au : (ZMod (F.order d))ˣ),
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
          (absorbAdversary ∅ A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true ≤
        ((ProbOracleComp.runWith (gapStepEval F outBits κ d au b)
          (absorbAdversary ∅ A Z κ z) {}).map fun x => x.2.solution.isSome) true +
          (q : ℝ≥0∞) * ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
        (absorbAdversary ∅ A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true ≤
      ((oprfGapCDHRed F outBits A Z (fun _ => pure z)
          ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          (fun req => pure (F.ddhFunctionOracle d b req.2))).eval.bind
          (fun guess => PMF.pure (decide (guess = F.encode d ((a * b) • F.generator d)))) true +
        (q : ℝ≥0∞) * ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  by_cases ha : a = 0
  · subst ha
    simp only [oprfGapCDHRed, zero_smul, zero_mul, F.isElem_encode, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_apply, decide_true]
    exact (PMF.coe_le_one _ _).trans le_self_add
  · let au : (ZMod (F.order d))ˣ := Units.mk0 a ha
    have hne0 : (F.encode d (a • F.generator d) == F.encode d 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      exact (smul_eq_zero.mp (F.encode_injective d h0)).elim ha (F.generator_ne_zero d)
    have hred_eq :
        ((oprfGapCDHRed F outBits A Z (fun _ => pure z)
          ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          (fun req => pure (F.ddhFunctionOracle d b req.2))).eval.bind
          (fun guess => PMF.pure (decide (guess = F.encode d ((a * b) • F.generator d)))) true =
        ((ProbOracleComp.runWith (gapStepEval F outBits κ d au b)
          (absorbAdversary ∅ A Z κ z) {}).map fun x =>
            decide (x.2.solution.getD [] = F.encode d ((a * b) • F.generator d))) true := by
      simp only [oprfGapCDHRed, F.isElem_encode, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        hne0, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_pure, pmf_norm]
      rw [show a • F.generator d = au • F.generator d from rfl,
        eval_run_gapStep_eq_runWith F outBits κ d au b, ← PMF.bind_pure_comp]
      rfl
    have hwin_le :
        ((ProbOracleComp.runWith (gapStepEval F outBits κ d au b)
          (absorbAdversary ∅ A Z κ z) {}).map fun x => x.2.solution.isSome) true ≤
        ((ProbOracleComp.runWith (gapStepEval F outBits κ d au b)
          (absorbAdversary ∅ A Z κ z) {}).map fun x =>
            decide (x.2.solution.getD [] = F.encode d ((a * b) • F.generator d))) true := by
      have hinvAll := ProbOracleComp.runWith_invariant (gapStepEval F outBits κ d au b)
        (GapInv F d au b)
        (fun r st hinv res st' hy => gapStepEval_inv F outBits κ d au b r st hinv hy)
        (absorbAdversary ∅ A Z κ z) {} (gapInv_empty F d au b)
      simp only [PMF.map_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (ProbOracleComp.runWith (gapStepEval F outBits κ d au b)
          (absorbAdversary ∅ A Z κ z) {}).support
      · cases hsol : x.2.solution with
        | none => simp
        | some w =>
          have hw := (hinvAll x.1 x.2 hx).2.2 w hsol
          simp [hw, au]
      · rw [PMF.mem_support_iff, not_not] at hx
        simp [hx]
    rw [hred_eq]
    exact (hstep au).trans (add_le_add hwin_le le_rfl)

private theorem succProbability_oprfBadGame_empty_le_gapCDH_of_pointwise
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hpt : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
          (absorbAdversary ∅ A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true ≤
        ((oprfGapCDHRed F outBits A Z (fun _ => pure z)
            ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
            (fun req => pure (F.ddhFunctionOracle d b req.2))).eval.bind
            (fun guess => PMF.pure (decide (guess = F.encode d ((a * b) • F.generator d)))) true +
          (q : ℝ≥0∞) * ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) :
    Game.succProbability (oprfBadGame F gen outBits A ⟨∅, Z, z⟩ κ) ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ := by
  let δ : ℝ≥0∞ := (((2 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)
  have hslack : (q : ℝ≥0∞) * ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) = δ := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1; ring
  have henn : oprfBadGame F gen outBits A ⟨∅, Z, z⟩ κ true ≤
      F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ true + δ := by
    simp only [oprfBadGame, DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_apply, PMF.bind_apply, tsum_pmf_mul_add]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (gen κ).eval.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))),
        PMF.bind_apply, PMF.bind_apply, tsum_pmf_mul_add]
      refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, tsum_pmf_mul_add]
      calc ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
              (absorbAdversary ∅ A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true
          = ∑' a : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) a *
              ((ProbOracleComp.runWith
                (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
                (absorbAdversary ∅ A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) true := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hslack ▸ hpt d hd a b) zero_le
    · rw [PMF.mem_support_iff, not_not] at hd; simp [hd]
  have hne : F.gapCDHWordGame (fun n => (gen n).eval)
      (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ true + δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩
  simpa only [Game.succProbability, δ, ENNReal.toNNReal_coe] using
    (ENNReal.toNNReal_mono hne henn).trans_eq
      (ENNReal.toNNReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top)

/-- Tight concrete `C = ∅` Gap-CDH bound on `oprfBadGame`. -/
theorem succProbability_oprfBadGame_empty_le_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    Game.succProbability (oprfBadGame F gen outBits A ⟨∅, Z, z⟩ κ) ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ := by
  refine succProbability_oprfBadGame_empty_le_gapCDH_of_pointwise F gen outBits A Z κ z q
    fun d _ a b => bad_empty_le_gapCDH_from_step_bound F outBits A Z κ z d a b q fun au => ?_
  have hrun := runWith_bad_le_win_of_closeTo
    (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
    (gapStepEval F outBits κ d au b) (gapStateProj F d au) (GapInv F d au b)
    Prod.snd (fun st => st.solution.isSome) ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)
    (fun _ _ hb => hb)
    (fun r st _ hw _ hx => gapStepEval_freeze F outBits κ d au b r st hw hx)
    (fun r st hinv _ hx => gapStepEval_inv F outBits κ d au b r st hinv hx)
    (fun r st hinv hb => gapStepEval_close F outBits κ d au b r st hinv hb)
    hQ (gapInv_empty F d au b)
  rwa [gapStateProj_empty] at hrun

/-- Concrete `C = ∅` UC advantage bound for `oprfReal` vs `(foprf, oprfSim)` under `GapCDH`. -/
theorem advantage_oprf_empty_le_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol A
        (compSim (oprfSim F outBits) A) ∅ Z κ z ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ :=
  (advantage_oprf_le_bad F gen outBits A ∅ Z κ z).trans
    (succProbability_oprfBadGame_empty_le_gapCDH F gen outBits A Z κ z hQ)

private theorem gapCDHWordGame_draw_eq_bind (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    F.gapCDHWordGame (fun n => (gen n).eval) (oprfGapCDHRed F outBits A Z draw) κ =
      (draw κ).eval.bind fun z =>
        F.gapCDHWordGame (fun n => (gen n).eval)
          (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ := by
  have hinner : ∀ (d : F.Desc) (a b : ZMod (F.order d)),
      ((oprfGapCDHRed F outBits A Z draw
        ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
        fun req => pure (F.ddhFunctionOracle d b req.2)).eval.bind
        (fun guess => PMF.pure (decide (guess = F.encode d ((a * b) • F.generator d)))) =
      (draw κ).eval.bind fun z =>
        ((oprfGapCDHRed F outBits A Z (fun _ => pure z)
          ⟨κ, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          fun req => pure (F.ddhFunctionOracle d b req.2)).eval.bind
          (fun guess => PMF.pure (decide (guess = F.encode d ((a * b) • F.generator d)))) := by
    intro d a b
    simp only [oprfGapCDHRed, F.isElem_encode, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    by_cases h0 : (F.encode d (a • F.generator d) == F.encode d 0) = true
    · simp only [h0, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, PMF.bind_const]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, pmf_norm]
  simp only [DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simp_rw [hinner, PMF.bind_comm (PMF.uniformOfFintype _) (draw κ).eval]
  exact PMF.bind_comm (gen κ).eval (draw κ).eval _

/-- Concrete sampled `C = ∅` UC advantage bound using lowered query bounds and
`OPRFElemBoundedAt`. -/
theorem advantage_oprf_sampled_empty_le_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (κ q : ℕ)
    (hboundCap : ∀ d ∈ (gen κ).eval.support, F.elemLenBound d ≤ elemCap κ d)
    (helem : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      ((absorbAdversary ∅ A Z κ z).lowerWith (oprfExecWire F descDecoder)
        (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    Game.advantage
        (Computational.sampled (exec (oprfReal F gen outBits) A ∅ Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) ∅ Z) draw κ) ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z draw) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ := by
  rw [gapCDHWordGame_draw_eq_bind]
  refine advantage_bind_le_succProbability_bind_add (draw κ).eval _ _ _ ((2 * q : ℝ≥0) / 2 ^ κ)
    fun z hz => (advantage_oprf_le_bad F gen outBits A ∅ Z κ z).trans ?_
  refine succProbability_oprfBadGame_empty_le_gapCDH_of_pointwise F gen outBits A Z κ z q
    fun d hd a b => bad_empty_le_gapCDH_from_step_bound F outBits A Z κ z d a b q fun au => ?_
  have hrun := runWith_bad_le_win_of_lowered_closeTo descDecoder outBits elemCap κ d
    (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d b false))
    (gapStepEval F outBits κ d au b) (gapStateProj F d au)
    (fun s => UnifiedFits F outBits κ d (elemCap κ d) s.1)
    (GapReplyInv F outBits κ (elemCap κ d)) (GapInv F d au b)
    Prod.snd (fun st => st.solution.isSome) ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)
    (fun r s hs hq' ⟨rep, s', b'⟩ hx =>
      withBadFlag_unifiedStep_replyFits F outBits κ ∅ d b false (elemCap κ d) (hboundCap d hd)
        r s hs hq' hx)
    (fun r st hst hq' x hx =>
      gapStepEval_replyFits F outBits κ d au b (elemCap κ d) (hboundCap d hd) r st hst hq' hx)
    (fun _ _ hb => hb)
    (fun r st _ hw _ hx => gapStepEval_freeze F outBits κ d au b r st hw hx)
    (fun r st hst _ hx => gapStepEval_inv F outBits κ d au b r st hst hx)
    (fun r st hst hb => gapStepEval_close F outBits κ d au b r st hst hb)
    (helem d hd z hz) (hQ d hd z hz)
    (by rw [gapStateProj_empty]; exact unifiedFits_empty F outBits κ d (elemCap κ d))
    (gapReplyInv_empty F outBits κ (elemCap κ d)) (gapInv_empty F d au b)
  rwa [gapStateProj_empty] at hrun

end Cslib.Crypto.Protocols.UC.OPRF

end
