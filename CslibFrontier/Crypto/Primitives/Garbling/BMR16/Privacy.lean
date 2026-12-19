/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.BMR16.Sim
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified oracle-PPT CCR reduction and asymptotic privacy for BMR16 garbling

This module lifts the fixed-instance mixed-modulus CCR reduction `BMR16.reduction`
(`CslibFrontier.Crypto.Primitives.Garbling.BMR16`) to an asymptotic uniform strict oracle-PPT
word-level reduction `bmr16Reduction`, proves its legality under `codec` (`isLegal_bmr16Reduction`),
establishes exact `PMF` law equality against `BMR16.reduction` for every deterministic oracle
(`eval_run_bmr16Reduction`, covering both `ccrRealGame` and `ccrIdealGame`), and derives asymptotic
simulation-based garbling privacy (`BMR16PrvSimSecure`, `MixedModulusCCR.bmr16PrvSimSecure`) from
`MixedModulusCCR` (novel strengthening of [BallMalkinRosulek2016], §4.3, Definition 1, p. 7).

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.BMRAdversary`: two-stage privacy adversary choosing a `BMRChallenge`
  and guessing from `Option BMRView`.
* `Cslib.Crypto.Garbling.BMR16.bmr16RealExperiment`,
  `Cslib.Crypto.Garbling.BMR16.bmr16SimExperiment`,
  `Cslib.Crypto.Garbling.BMR16.BMR16PrvSimSecure`: asymptotic word-level simulation privacy.
* `Cslib.Crypto.Garbling.BMR16.bmr16Reduction`: uniform strict oracle-PPT word-level CCR reduction.

## Main results

* `Cslib.Crypto.Garbling.BMR16.isOraclePPT_bmr16Reduction`: `bmr16Reduction` is uniform strict
  oracle PPT whenever `ms`, `ks`, `hash`, and the two-stage adversary `B` are PPT.
* `Cslib.Crypto.Garbling.BMR16.isLegal_bmr16Reduction`: the `codec`-adapted `bmr16Reduction` is
  legal on every execution path.
* `Cslib.Crypto.Garbling.BMR16.eval_run_bmr16Reduction`: exact `PMF` law equality linking the
  `codec`-adapted `bmr16Reduction` to `BMR16.reduction` (with `sampleTypedInputLabels`) for every
  deterministic CCR oracle `O`.
* `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR.negligible_bmr16PrvSimAdvantage`,
  `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR.bmr16PrvSimSecure`: asymptotic simulation-based
  privacy under `MixedModulusCCR`.

## References

* [M. Ball, T. Malkin, M. Rosulek, *Garbling Gadgets for Boolean and Arithmetic
  Circuits*][BallMalkinRosulek2016], §4.1–§4.3.
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Garbling.MixedModulus
open _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Asymptotic simulation-based privacy experiments -/

/-- A two-stage adversary against BMR16 simulation-based garbling privacy: selects a
`BMRChallenge` `(C, x)` with saved state `σ`, then receives `some V` when admissible (`none`
otherwise) and outputs a guess bit. -/
abbrev BMRAdversary (σ : Type) : Type :=
  TwoStage Unit BMRChallenge (Option BMRView) Bool σ

/-- Real experiment for word-level BMR16 simulation-based privacy at security parameter `k`:
`B` chooses a challenge; if `admissibleBMR k (ms k) ch` holds, `garbleWord` garbles `(C, x)` and
feeds `some V` to `B.guess`, otherwise `none`. -/
@[expose] noncomputable def bmr16RealExperiment (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, state) ← (B k).choose ()
    if admissibleBMR k (ms k) ch then
      let V ← garbleWord hash k (ms k) (ks k) ch
      (B k).guess state (some V)
    else
      (B k).guess state none

/-- Simulated experiment for word-level BMR16 privacy using simulator `sim`: on an admissible
challenge, passes `(ch.circuit.shape, evalOutputsWord (ms k) ch)` to `sim k`. -/
@[expose] noncomputable def bmr16SimExperiment (ms : ℕ → List ℕ)
    (sim : ℕ → BMRSimInput → ProbComp BMRView) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, state) ← (B k).choose ()
    if admissibleBMR k (ms k) ch then
      let V ← sim k ⟨ch.circuit.shape, evalOutputsWord (ms k) ch⟩
      (B k).guess state (some V)
    else
      (B k).guess state none

/-- Asymptotic simulation-based privacy for word-level BMR16 garbling: there exists a uniform strict
PPT simulator `sim` indistinguishable from `garbleWord` against every uniform strict two-stage PPT
adversary `B`. -/
@[expose] def BMR16PrvSimSecure (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop :=
  ∃ sim : ℕ → BMRSimInput → ProbComp BMRView,
    IsPPTOn (encProd encUnary encBMRSimInput) encBMRView (fun p => sim p.1 p.2) ∧
    ∀ {σ : Type} {encσ : σ ↪ List Bool} (B : ℕ → BMRAdversary σ),
      TwoStage.IsPPT encUnit encBMRChallenge (encSilentOption encBMRView) encBool encσ B →
      Negligible fun k =>
        Game.advantage (bmr16RealExperiment ms ks hash B k) (bmr16SimExperiment ms sim B k)

/-! ### Word-level adaptive CCR reduction -/

private abbrev WordSpec : OracleSpec (Unit × List Bool) := fun _ => List Bool

private structure ProjRowCtx where
  secParam : ℕ
  ms : List ℕ
  ks : List ℕ
  gateIdx : ℕ
  srcSort : ℕ
  tgtSort : ℕ
  label : List ℕ
  val : ℕ
  projTable : List ℕ
  deriving DecidableEq

private enc_structure encProjRowCtx : ProjRowCtx where
  secParam : encUnary, ms : (encList encUnary), ks : (encList encUnary),
  gateIdx : encUnary, srcSort : encUnary, tgtSort : encUnary,
  label : (encList encUnary), val : encUnary, projTable : (encList encUnary)

private structure ProjRowState where
  x : ℕ
  rowsRev : List (List ℕ)
  deriving DecidableEq

private enc_structure encProjRowState : ProjRowState where
  x : encUnary, rowsRev : (encList (encList encUnary))

private noncomputable def projRowStep (hash : List Bool → List Bool → List Bool)
    (ctx : ProjRowCtx) (st : ProjRowState) : ProbOracleComp WordSpec ProjRowState :=
  let mᵢ := sortModAt ctx.ms ctx.srcSort
  let mⱼ := sortModAt ctx.ms ctx.tgtSort
  let lenⱼ := sortKeyLenAt ctx.ks ctx.tgtSort
  let x := st.x
  let v := ctx.val % mᵢ
  if x = v then
    pure ⟨x + 1, hashWordAt hash ctx.secParam ctx.ms ctx.ks
      (BitString.lowBits ctx.secParam ctx.gateIdx) ctx.srcSort ctx.label ctx.tgtSort :: st.rowsRev⟩
  else do
    let a := (x + (mᵢ - v)) % mᵢ
    let b := (ctx.projTable.getD x 0 % mⱼ + (mⱼ - ctx.projTable.getD v 0 % mⱼ)) % mⱼ
    let qWord := encWordCCRQuery
      ⟨BitString.lowBits ctx.secParam ctx.gateIdx, ctx.srcSort, ctx.tgtSort, ctx.label, a, b⟩
    let cap := (lenⱼ + 1) * (2 * mⱼ + 1)
    let raw ← List.take cap <$> ProbOracleComp.query (spec := WordSpec) ((), qWord)
    let row := addModVec mⱼ lenⱼ (Decoder.unary.list.decode raw) (zeroModVec lenⱼ)
    return ⟨x + 1, row :: st.rowsRev⟩

private noncomputable def projRowLoop (hash : List Bool → List Bool → List Bool)
    (ctx : ProjRowCtx) : ProbOracleComp WordSpec (List (List ℕ)) := do
  let st ← OracleComp.iterate (sortModAt ctx.ms ctx.srcSort) (projRowStep hash ctx) ⟨0, []⟩
  return st.rowsRev.reverse

private structure BMRReduceCtx where
  secParam : ℕ
  ms : List ℕ
  ks : List ℕ
  challenge : BMRChallenge
  deriving DecidableEq

private enc_structure encBMRReduceCtx : BMRReduceCtx where
  secParam : encUnary, ms : (encList encUnary), ks : (encList encUnary),
  challenge : encBMRChallenge

private structure BMRReduceState where
  gateIdx : ℕ
  remGates : List WordBMRGate
  sorts : List ℕ
  vals : List ℕ
  labels : List (List ℕ)
  tablesRev : List (List (List ℕ))
  deriving DecidableEq

private enc_structure encBMRReduceState : BMRReduceState where
  gateIdx : encUnary, remGates : (encList encWordBMRGate),
  sorts : (encList encUnary), vals : (encList encUnary),
  labels : (encList (encList encUnary)),
  tablesRev : (encList (encList (encList encUnary)))

private def finishProjGate (ms ks : List ℕ) (i j : ℕ) (W : List ℕ) (v : ℕ)
    (rows : List (List ℕ)) : List (List ℕ) × List ℕ :=
  let mᵢ := sortModAt ms i
  let mⱼ := sortModAt ms j
  let lenⱼ := sortKeyLenAt ks j
  let negTau := (v % mᵢ + (mᵢ - W.getD (sortKeyLenAt ks i) 0 % mᵢ)) % mᵢ
  let u0 := rows.getD negTau []
  let tbl := (List.range (mᵢ - 1)).map fun r =>
    subModVec mⱼ lenⱼ (rows.getD ((r + 1 + negTau) % mᵢ) []) u0
  (tbl, negModVec mⱼ lenⱼ u0)

private noncomputable def bmrReduceGateStep (hash : List Bool → List Bool → List Bool)
    (ctx : BMRReduceCtx) (st : BMRReduceState) : ProbOracleComp WordSpec BMRReduceState :=
  if st.remGates.isEmpty then
    pure st
  else
    let g := st.remGates.headD ⟨0, 0, [], 0, 0, []⟩
    let gs := st.remGates.tail
    let sorts' := stepGateSorts st.sorts g
    let val' := evalGateVal ctx.ms st.sorts st.vals g
    if g.kind = 0 then
      let m := sortModAt ctx.ms g.targetSort
      let len := sortKeyLenAt ctx.ks g.targetSort
      let lbl := sumModVec m len (g.args.map fun r => st.labels.getD r [])
      pure ⟨st.gateIdx + 1, gs, sorts', val' :: st.vals, lbl :: st.labels, st.tablesRev⟩
    else if g.kind = 1 then
      let i := st.sorts.getD g.arg 0
      let lbl := smulModVec (sortModAt ctx.ms i) (sortKeyLenAt ctx.ks i) g.coeff
        (st.labels.getD g.arg [])
      pure ⟨st.gateIdx + 1, gs, sorts', val' :: st.vals, lbl :: st.labels, st.tablesRev⟩
    else do
      let i := st.sorts.getD g.arg 0
      let j := g.targetSort
      let W := st.labels.getD g.arg []
      let v := st.vals.getD g.arg 0
      let rows ← projRowLoop hash ⟨ctx.secParam, ctx.ms, ctx.ks, st.gateIdx, i, j, W, v,
        g.projTable⟩
      let res := finishProjGate ctx.ms ctx.ks i j W v rows
      return ⟨st.gateIdx + 1, gs, sorts', val' :: st.vals, res.2 :: st.labels,
        res.1 :: st.tablesRev⟩

private noncomputable def bmrReduceLoop (hash : List Bool → List Bool → List Bool)
    (ctx : BMRReduceCtx) (inputLabels : List (List ℕ)) : ProbOracleComp WordSpec BMRView := do
  let st ← OracleComp.iterate ctx.challenge.circuit.gates.length (bmrReduceGateStep hash ctx)
    ⟨0, ctx.challenge.circuit.gates, ctx.challenge.circuit.inputSorts, ctx.challenge.input,
      inputLabels, []⟩
  let outSorts := ctx.challenge.circuit.outputs.map fun r => st.sorts.getD r 0
  let outLabels := ctx.challenge.circuit.outputs.map fun r => st.labels.getD r []
  let outVals := ctx.challenge.circuit.outputs.map fun r => st.vals.getD r 0
  return ⟨st.tablesRev.reverse, inputLabels, decodeWord ctx.ms ctx.ks outSorts outLabels outVals⟩

/-- Uniform strict oracle-PPT word-level mixed-modulus CCR reduction built from a two-stage BMR16
privacy adversary `B`: draws `(ch, state)` from `(B k).choose ()`; if `admissibleBMR k (ms k) ch`
holds, samples active input labels with `sampleInputLabels`, walks the circuit gate-by-gate making
projection-gate queries through `encWordCCRQuery`, and returns `(B k).guess state (some V)`;
otherwise returns `(B k).guess state none`. -/
noncomputable def bmr16Reduction (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) : OracleDistinguisher := fun k _ => do
  let (ch, state) ← ProbOracleComp.sample ((B k).choose ())
  if admissibleBMR k (ms k) ch then
    let A ← ProbOracleComp.sample (sampleInputLabels k (ms k) (ks k) ch.circuit.inputSorts)
    let V ← bmrReduceLoop hash ⟨k, ms k, ks k, ch⟩ A
    ProbOracleComp.sample ((B k).guess state (some V))
  else
    ProbOracleComp.sample ((B k).guess state none)

/-! ### Uniform strict oracle-PPT certificate for `bmr16Reduction` -/

private theorem encList_unary_le_of_isNormWord {m len : ℕ} {w : List ℕ} (h : IsNormWord m len w) :
    (encList encUnary w).length ≤ (len + 1) * (2 * m + 1) :=
  length_encList_unary_le h.1.le fun v hv => (h.2 v hv).le

@[local fun_prop]
private theorem evalGateVal_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms sorts vals : γ → List ℕ} {g : γ → WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary))
    (hvals : ComputableInPolyTime vals encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn encWordBMRGate) :
    ComputableInPolyTime (fun x => evalGateVal (ms x) (sorts x) (vals x) (g x)) encIn encUnary := by
  have _ : ComputableInPolyTime
      (fun x => (g x).args.foldl (fun acc r => acc + (vals x).getD r 0) 0) encIn encUnary := by
    let vmax (x : γ) : ℕ := (encList encUnary (vals x)).length
    have hvLe (x : γ) (r : ℕ) : (vals x).getD r 0 ≤ vmax x := by
      refine List.getD_le_of_forall_le (fun v hv => ?_) r
      have h := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        (vals x) v hv
      enc_len [vmax] at h ⊢
    exact (ComputableInPolyTime.foldlWith_spec (step := fun v acc r => acc + v.getD r 0)
      hvals (by realize_ppt) (by realize_ppt)
      (by realize_ppt : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2 + p.1.1.getD p.2 0)
        (encProd (encProd (encList encUnary) encUnary) encUnary) encUnary)
      (fun x consumed acc => acc ≤ consumed.length * vmax x)
      (fun _ => Nat.zero_le _)
      (fun x consumed acc r _ hle => by
        rw [List.length_append, List.length_singleton]
        calc acc + (vals x).getD r 0 ≤ consumed.length * vmax x + vmax x :=
            add_le_add hle (hvLe x r)
          _ = (consumed.length + 1) * vmax x := by ring)
      (size := fun x => (g x).args.length * vmax x) (by growth_poly [vmax])
      fun x consumed acc hpre hle => by
        simpa only [encUnary_apply, List.length_replicate] using
          hle.trans (Nat.mul_le_mul_right _ hpre.length_le)).1
  realize_ppt [evalGateVal, sortModAt]

@[local fun_prop]
private theorem admissibleGates_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms inputSorts : γ → List ℕ} {gates : γ → List WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hins : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hgates : ComputableInPolyTime gates encIn (encList encWordBMRGate)) :
    ComputableInPolyTime (fun x => admissibleGates (ms x) (inputSorts x) (gates x)) encIn
      (encProd encBool (encList encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × (Bool × List ℕ)) × WordBMRGate => admissibleGateStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encUnary) (encProd encBool (encList encUnary))) encWordBMRGate)
      (encProd encBool (encList encUnary)) := by
    realize_ppt [admissibleGateStep, admissibleGate, stepGateSorts, gateOutSort, sortModAt]
  let smax (x : γ) : ℕ :=
    (encList encUnary (inputSorts x)).length + (encList encWordBMRGate (gates x)).length
  exact (ComputableInPolyTime.foldlWith_spec (step := fun m st g => admissibleGateStep m st g)
    hms hgates (by realize_ppt) hstep
    (fun x consumed st => st.2.length ≤ (inputSorts x).length + consumed.length ∧
      ∀ s ∈ st.2, s ≤ smax x)
    (fun x => ⟨le_rfl, fun s hs => by
      have h := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        (inputSorts x) s hs
      enc_len [smax] at h ⊢⟩)
    (fun x consumed st g hpre ⟨hlen, hle⟩ => by
      have hmem : g ∈ gates x := hpre.subset (by simp)
      rw [List.length_append, List.length_singleton]
      dsimp only [admissibleGateStep]
      split_ifs
      · refine ⟨by simp [stepGateSorts]; omega, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · unfold gateOutSort
          split_ifs
          · exact List.getD_le_of_forall_le hle g.arg
          · have h := SizedListEncoding.length_elem_le (encA := encWordBMRGate)
              (encL := encList encWordBMRGate) (gates x) g hmem
            enc_len [smax, encWordBMRGate_apply] at h ⊢
        · exact hle s hs
      · exact ⟨hlen.trans (Nat.le_succ _), hle⟩)
    (size := fun x => 4 + ((inputSorts x).length + (gates x).length) * (2 * smax x + 1))
    (by growth_poly [smax])
    fun x consumed st hpre ⟨hlen, hle⟩ => by
      have hb : (encList encUnary st.2).length ≤
          ((inputSorts x).length + (gates x).length) * (2 * smax x + 1) :=
        length_encList_unary_le (hlen.trans (Nat.add_le_add_left hpre.length_le _)) hle
      have hbool : (encBool st.1).length = 1 := by cases st.1 <;> rfl
      enc_len at hb ⊢).1

@[local fun_prop]
private theorem admissibleBMR_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms : γ → List ℕ} {ch : γ → BMRChallenge}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hch : ComputableInPolyTime ch encIn encBMRChallenge) :
    ComputableInPolyTime (fun x => admissibleBMR (k x) (ms x) (ch x)) encIn encBool := by
  realize_ppt [admissibleBMR, admissibleCircuit, admissibleInput, sortModAt]

private theorem projRowLoop_isOraclePPT {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (Operation := Unit) encProjRowCtx (encList (encList encUnary))
      (projRowLoop hash) := by
  have hstep : IsOraclePPTOn (Operation := Unit) (encProd encProjRowCtx encProjRowState)
      encProjRowState (fun p => projRowStep hash p.1 p.2) := by
    have _ : ComputableInPolyTime (fun p : ProjRowCtx × ProjRowState =>
        hashWordAt hash p.1.secParam p.1.ms p.1.ks
          (BitString.lowBits p.1.secParam p.1.gateIdx) p.1.srcSort p.1.label p.1.tgtSort)
        (encProd encProjRowCtx encProjRowState) (encList encUnary) :=
      hashWordAt_polyTime hhash (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt)
    realize_ppt [projRowStep, sortModAt, sortKeyLenAt, addModVec, zeroModVec]
  let rowMax (c : ProjRowCtx) : ℕ :=
    (sortKeyLenAt c.ks c.tgtSort + 1) * (2 * sortModAt c.ms c.tgtSort + 1)
  let sBound (c : ProjRowCtx) : ℕ :=
    2 * sortModAt c.ms c.srcSort + 2 * (sortModAt c.ms c.srcSort * (2 * rowMax c + 1)) + 8
  have hiter : IsOraclePPTOn (Operation := Unit) encProjRowCtx encProjRowState
      (fun c => OracleComp.iterate (sortModAt c.ms c.srcSort) (projRowStep hash c) ⟨0, []⟩) := by
    refine (IsOraclePPTOn.iterateWith_spec (count := fun c => sortModAt c.ms c.srcSort)
      (initial := fun _ => ⟨0, []⟩) (by realize_ppt [sortModAt]) (by realize_ppt) hstep
      (fun c i st => st.x = i ∧ st.rowsRev.length = i ∧
        ∀ r ∈ st.rowsRev, IsNormWord (sortModAt c.ms c.tgtSort) (sortKeyLenAt c.ks c.tgtSort) r)
      (fun _ => ⟨rfl, rfl, fun _ h => by cases h⟩) ?_ (size := sBound)
      (by
        simpa only [encUnary_apply, List.length_replicate] using
          (show ComputableInPolyTime sBound encProjRowCtx encUnary by
            realize_ppt [sBound, rowMax, sortModAt, sortKeyLenAt]).polyBounded_length)
      fun c i st hi ⟨hx, hl, hnorm⟩ => by
        have hr : (encList (encList encUnary) st.rowsRev).length ≤
            sortModAt c.ms c.srcSort * (2 * rowMax c + 1) :=
          length_encList_le_mul (encList encUnary) (hl.le.trans hi) fun r hr =>
            encList_unary_le_of_isNormWord (hnorm r hr)
        have hxu : (encUnary st.x).length ≤ sortModAt c.ms c.srcSort := by enc_len
        enc_len [sBound, encProjRowState_apply]).1
    intro c i st _ ⟨hx, hl, hnorm⟩ next hnext
    dsimp only [projRowStep] at hnext
    split_ifs at hnext <;> supp_cases hnext <;>
      exact ⟨by subst hx; rfl, by simp [hl], fun r hr => (List.mem_cons.mp hr).elim
        (· ▸ isNormWord_map_range (sortModAt_pos _ _) _) (hnorm r)⟩
  realize_ppt [projRowLoop]

@[local fun_prop]
private theorem finishProjGate_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks W : γ → List ℕ} {i j v : γ → ℕ} {rows : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => finishProjGate (ms x) (ks x) (i x) (j x) (W x) (v x) (rows x))
      encIn (encProd (encList (encList encUnary)) (encList encUnary)) := by
  realize_ppt [finishProjGate, subModVec, negModVec, sortModAt, sortKeyLenAt]

private theorem bmrReduceGateStep_isOraclePPT {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (Operation := Unit) (encProd encBMRReduceCtx encBMRReduceState)
      encBMRReduceState (fun p => bmrReduceGateStep hash p.1 p.2) := by
  have _ := projRowLoop_isOraclePPT hhash
  have _ : ComputableInPolyTime (fun p : BMRReduceCtx × BMRReduceState =>
      sumModVec
        (max 2 (p.1.ms.getD (p.2.remGates.headD ⟨0, 0, [], 0, 0, []⟩).targetSort 2))
        (p.1.ks.getD (p.2.remGates.headD ⟨0, 0, [], 0, 0, []⟩).targetSort 0)
        ((p.2.remGates.headD ⟨0, 0, [], 0, 0, []⟩).args.map fun r => p.2.labels.getD r []))
      (encProd encBMRReduceCtx encBMRReduceState) (encList encUnary) :=
    sumModVec_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt) fun _ => sortModAt_pos _ _
  realize_ppt [bmrReduceGateStep, stepGateSorts, gateOutSort, smulModVec, sortModAt, sortKeyLenAt]

private theorem bmrReduceLoop_isOraclePPT {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (Operation := Unit) (encProd encBMRReduceCtx (encList (encList encUnary)))
      encBMRView (fun p => bmrReduceLoop hash p.1 p.2) := by
  let P := BMRReduceCtx × List (List ℕ)
  let encIn := encProd encBMRReduceCtx (encList (encList encUnary))
  let nG (p : P) : ℕ := p.1.challenge.circuit.gates.length
  let modMax (p : P) : ℕ := 2 + (encList encUnary p.1.ms).length
  let sortMax (p : P) : ℕ := (encBMRChallenge p.1.challenge).length
  let valMax (p : P) : ℕ := modMax p + (encList encUnary p.1.challenge.input).length
  let lblMax (p : P) : ℕ :=
    ((encList encUnary p.1.ks).length + 1) * (2 * modMax p + 1) +
      (encList (encList encUnary) p.2).length
  let tblMax (p : P) : ℕ := modMax p * (2 * lblMax p + 1)
  let sBound (p : P) : ℕ :=
    2 * nG p + 2 * (encList encWordBMRGate p.1.challenge.circuit.gates).length +
      2 * ((p.1.challenge.circuit.inputSorts.length + nG p) * (2 * sortMax p + 1)) +
      2 * ((p.1.challenge.input.length + nG p) * (2 * valMax p + 1)) +
      2 * ((p.2.length + nG p) * (2 * lblMax p + 1)) + 2 * (nG p * (2 * tblMax p + 1)) + 32
  let Inv (p : P) (i : ℕ) (st : BMRReduceState) : Prop :=
    st.gateIdx ≤ i ∧ st.tablesRev.length ≤ i ∧
      (encList encWordBMRGate st.remGates).length ≤
        (encList encWordBMRGate p.1.challenge.circuit.gates).length ∧
      (∀ g ∈ st.remGates, g.targetSort ≤ sortMax p) ∧
      st.sorts.length ≤ p.1.challenge.circuit.inputSorts.length + i ∧
      (∀ s ∈ st.sorts, s ≤ sortMax p) ∧ st.vals.length ≤ p.1.challenge.input.length + i ∧
      (∀ v ∈ st.vals, v ≤ valMax p) ∧ st.labels.length ≤ p.2.length + i ∧
      (∀ l ∈ st.labels, (encList encUnary l).length ≤ lblMax p) ∧
      ∀ tbl ∈ st.tablesRev, (encList (encList encUnary) tbl).length ≤ tblMax p
  have hiter := (IsOraclePPTOn.iterateWith_spec
      (input := encIn) (stateEncoding := encBMRReduceState) (count := nG)
      (initial := fun p : P => (⟨0, p.1.challenge.circuit.gates,
        p.1.challenge.circuit.inputSorts, p.1.challenge.input, p.2, []⟩ : BMRReduceState))
      (step := fun p st => bmrReduceGateStep hash p.1 st)
      (by realize_ppt [nG]) (by realize_ppt)
      ((bmrReduceGateStep_isOraclePPT hhash).preprocess (by realize_ppt : ComputableInPolyTime
        (fun q : P × BMRReduceState => (q.1.1, q.2))
        (encProd encIn encBMRReduceState) (encProd encBMRReduceCtx encBMRReduceState))) Inv
      (fun p => ⟨le_rfl, le_rfl, le_rfl, (fun _ hg => by
          have h := length_le_encList_of_mem encWordBMRGate hg
          enc_len [sortMax, encBMRChallenge_apply, encWordBMRCircuit_apply,
            encWordBMRGate_apply] at h ⊢), le_rfl, (fun _ hs => by
          have h := length_le_encList_of_mem encUnary hs
          enc_len [sortMax, encBMRChallenge_apply, encWordBMRCircuit_apply] at h ⊢), le_rfl,
        (fun _ hv => (List.length_replicate ▸ length_le_encList_of_mem encUnary hv).trans
          (Nat.le_add_left _ _)), le_rfl,
        (fun _ hl => (length_le_encList_of_mem (encList encUnary) hl).trans (Nat.le_add_left _ _)),
        by simp⟩) ?_ (size := sBound)
      (by simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime sBound encIn encUnary by
          realize_ppt [sBound, tblMax, lblMax, valMax, sortMax, modMax, nG]).polyBounded_length)
      fun p i st hi ⟨hgi, htL, hrem, _, hsL, hsM, hvL, hvM, hlL, hlM, htM⟩ => by
        have _ : (encUnary st.gateIdx).length ≤ nG p := List.length_replicate ▸ hgi.trans hi
        have _ := length_encList_unary_le (hsL.trans (Nat.add_le_add_left hi _)) hsM
        have _ := length_encList_unary_le (hvL.trans (Nat.add_le_add_left hi _)) hvM
        have _ := length_encList_le_mul _ (hlL.trans (Nat.add_le_add_left hi _)) hlM
        have _ := length_encList_le_mul (encList (encList encUnary)) (htL.trans hi) htM
        enc_len [sBound, encBMRReduceState_apply]).1
  · realize_ppt [bmrReduceLoop, decodeWord, sortModAt, sortKeyLenAt]
  · intro p i st _ ⟨hgi, htL, hrem, hgM, hsL, hsM, hvL, hvM, hlL, hlM, htM⟩ next hnext
    cases hr : st.remGates with
    | nil =>
        simp only [bmrReduceGateStep, hr, List.isEmpty_nil, ↓reduceIte] at hnext
        supp_cases hnext
        refine ⟨?_, ?_, hrem, hgM, ?_, hsM, ?_, hvM, ?_, hlM, htM⟩ <;> omega
    | cons g gs =>
        have hnormLe {s w} (hw : IsNormWord (sortModAt p.1.ms s) (sortKeyLenAt p.1.ks s) w) :
            (encList encUnary w).length ≤ lblMax p := (encList_unary_le_of_isNormWord hw).trans <|
          (Nat.mul_le_mul (Nat.add_le_add_right (sortKeyLenAt_le_length_encList _ _) 1)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (sortModAt_le_length_encList _ _)) 1)
          ).trans (Nat.le_add_right _ _)
        have hstepInv {s lbl ts} (hl : IsNormWord (sortModAt p.1.ms s) (sortKeyLenAt p.1.ks s) lbl)
            (htL' : ts.length ≤ i + 1)
            (htM' : ∀ t ∈ ts, (encList (encList encUnary) t).length ≤ tblMax p) :
            Inv p (i + 1) ⟨st.gateIdx + 1, gs, stepGateSorts st.sorts g,
              evalGateVal p.1.ms st.sorts st.vals g :: st.vals, lbl :: st.labels, ts⟩ :=
          ⟨Nat.succ_le_succ hgi, htL', (length_encList_sublist encWordBMRGate
              (hr ▸ List.sublist_cons_self g gs)).trans hrem,
            fun g' hg' => hgM g' (hr ▸ List.mem_cons_of_mem g hg'), Nat.succ_le_succ hsL,
            fun s' hs => (List.mem_cons.mp hs).elim (fun h => h ▸ by
              unfold gateOutSort
              split_ifs
              · exact List.getD_le_of_forall_le hsM g.arg
              · exact hgM g (hr ▸ List.mem_cons_self ..)) (hsM s'),
            Nat.succ_le_succ hvL, fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ by
              unfold evalGateVal
              split_ifs <;> exact (Nat.mod_lt _ (sortModAt_pos _ _)).le.trans
                ((sortModAt_le_length_encList _ _).trans (Nat.le_add_right _ _))) (hvM v),
            Nat.succ_le_succ hlL, fun l hl' => (List.mem_cons.mp hl').elim
              (· ▸ hnormLe hl) (hlM l), htM'⟩
        simp only [bmrReduceGateStep, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons] at hnext
        have htL1 := htL.trans (Nat.le_succ _)
        split_ifs at hnext <;> supp_cases hnext
        · exact hstepInv (isNormWord_sumModVec (sortModAt_pos _ _) _ _) htL1 htM
        · exact hstepInv (isNormWord_smulModVec (sortModAt_pos _ _) _ _ _) htL1 htM
        · exact hstepInv (isNormWord_map_range (sortModAt_pos _ _) _) (Nat.succ_le_succ htL)
            fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸
              length_encList_le_mul (encList encUnary)
                (by simp only [finishProjGate, List.length_map, List.length_range]
                    exact (Nat.sub_le _ _).trans (sortModAt_le_length_encList _ _))
                fun _ hw => (List.mem_map.mp hw).elim fun _ ⟨_, h'⟩ =>
                  h' ▸ hnormLe (isNormWord_subModVec (sortModAt_pos _ _) _ _ _)) (htM t)

/-- `bmr16Reduction` is uniform strict oracle PPT whenever `ms`, `ks`, `hash`, and `B` are PPT. -/
theorem isOraclePPT_bmr16Reduction {ms ks : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} {σ : Type} {encσ : σ ↪ List Bool}
    (hms : ComputableInPolyTime ms encUnary (encList encUnary))
    (hks : ComputableInPolyTime ks encUnary (encList encUnary))
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {B : ℕ → BMRAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBMRChallenge (encSilentOption encBMRView) encBool encσ B) :
    IsOraclePPT encBool (bmr16Reduction ms ks hash B) := by
  have _ := hB.choose
  have _ := hB.guess
  have _ := bmrReduceLoop_isOraclePPT hhash
  have _ : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBMRChallenge encσ))
      (encList (encList encUnary))
      (fun p => sampleInputLabels p.1.1 (ms p.1.1) (ks p.1.1) p.2.1.circuit.inputSorts) :=
    isPPTOn_sampleInputLabels (by realize_ppt) (hms.comp (by realize_ppt))
      (hks.comp (by realize_ppt)) (by realize_ppt)
  realize_ppt [bmr16Reduction]

/-! ### Legality of the `codec`-adapted reduction -/

private theorem mem_filterMap_getRight_projRowStep (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (ctx : ProjRowCtx) (hk : ctx.secParam = k) (hms : ctx.ms = ms)
    (hks : ctx.ks = ks) (st : ProjRowState) (hx : st.x < sortModAt ms ctx.srcSort)
    {reqs : List (ℕ ⊕ (BitString k × CCRInput (sortMod ms) (sortKeyLen ks)))}
    {st' : ProjRowState}
    (h : IsRun ((codec k ms ks).adapt (projRowStep hash ctx st)) reqs st') :
    st'.x = st.x + 1 ∧
      ∀ q ∈ reqs.filterMap Sum.getRight?,
        q.1 = tweakAt k ctx.gateIdx ∧ q.2.a ≠ 0 ∧
          q.2.source.val = ctx.srcSort ∧ q.2.target.val = ctx.tgtSort ∧
          q.2.b.val = (ctx.projTable.getD ((q.2.a.val + ctx.val % sortModAt ms ctx.srcSort) %
              sortModAt ms ctx.srcSort) 0 % sortModAt ms ctx.tgtSort +
            (sortModAt ms ctx.tgtSort - ctx.projTable.getD (ctx.val % sortModAt ms ctx.srcSort) 0 %
              sortModAt ms ctx.tgtSort)) % sortModAt ms ctx.tgtSort := by
  subst hk hms hks
  dsimp only [projRowStep] at h
  split_ifs at h with hxv
  · rw [OracleCodec.adapt_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hq => by simp at hq⟩
  · simp only [OracleCodec.adapt_bind, OracleCodec.adapt_query, OracleCodec.adapt_pure,
      map_eq_bind_pure_comp, Function.comp_def] at h
    obtain ⟨r₁, raw, r₂, hqRun, hp₁, rfl⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := hp₁
    obtain ⟨r₃, raw', r₄, hqRun', hp₂, rfl⟩ := hqRun.bind
    obtain ⟨rfl, rfl⟩ := hp₂
    refine ⟨rfl, fun q hq => ?_⟩
    simp only [List.append_nil] at hq
    unfold OracleCodec.functionOracle at hqRun'
    cases hdec : (codec ctx.secParam ctx.ms ctx.ks).decodeQuery _ with
    | none =>
        rw [hdec] at hqRun'
        obtain ⟨rfl, -⟩ := hqRun'
        simp at hq
    | some q₀ =>
        rw [hdec] at hqRun'
        obtain ⟨_, rest, rfl, ⟨rfl, -⟩⟩ := hqRun'
        simp only [List.filterMap_cons, Sum.getRight?_inr, List.filterMap_nil, List.mem_singleton]
          at hq
        subst hq
        have hEq := ((codec ctx.secParam ctx.ms ctx.ks).decodeQuery_eq_some_iff _ q).mp hdec
        simp only [codec_encodeQuery, Prod.mk.injEq, true_and] at hEq
        have hw := encWordCCRQuery.injective hEq
        have ht : q.1 = tweakAt ctx.secParam ctx.gateIdx := by
          have := congrArg WordCCRQuery.tweak hw
          dsimp only [encodeCCRQueryWord] at this
          rw [← BitString.ofList_ofFn q.1, this]
          rfl
        have hsrc : q.2.source.val = ctx.srcSort := congrArg WordCCRQuery.source hw
        have htgt : q.2.target.val = ctx.tgtSort := congrArg WordCCRQuery.target hw
        have ha : q.2.a.val =
            (st.x + (sortModAt ctx.ms ctx.srcSort - ctx.val % sortModAt ctx.ms ctx.srcSort)) %
              sortModAt ctx.ms ctx.srcSort := congrArg WordCCRQuery.a hw
        have hb : q.2.b.val =
            (ctx.projTable.getD st.x 0 % sortModAt ctx.ms ctx.tgtSort +
              (sortModAt ctx.ms ctx.tgtSort -
                ctx.projTable.getD (ctx.val % sortModAt ctx.ms ctx.srcSort) 0 %
                  sortModAt ctx.ms ctx.tgtSort)) % sortModAt ctx.ms ctx.tgtSort :=
          congrArg WordCCRQuery.b hw
        have hm := sortModAt_pos ctx.ms ctx.srcSort
        have hv : ctx.val % sortModAt ctx.ms ctx.srcSort < sortModAt ctx.ms ctx.srcSort :=
          Nat.mod_lt _ hm
        have hxRec : (q.2.a.val + ctx.val % sortModAt ctx.ms ctx.srcSort) %
            sortModAt ctx.ms ctx.srcSort = st.x := by
          rw [ha, Nat.mod_add_mod,
            show st.x + (sortModAt ctx.ms ctx.srcSort - ctx.val % sortModAt ctx.ms ctx.srcSort) +
              ctx.val % sortModAt ctx.ms ctx.srcSort = st.x + sortModAt ctx.ms ctx.srcSort by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have haNe : q.2.a ≠ 0 := fun h0 => hxv (by
          rw [h0, ZMod.val_zero, zero_add, Nat.mod_eq_of_lt hv] at hxRec
          exact hxRec.symm)
        exact ⟨ht, haNe, hsrc, htgt, by rw [hxRec, hb]⟩

private theorem mem_filterMap_getRight_projRowLoop (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (ctx : ProjRowCtx) (hk : ctx.secParam = k) (hms : ctx.ms = ms)
    (hks : ctx.ks = ks) {reqs : List (ℕ ⊕ (BitString k × CCRInput (sortMod ms) (sortKeyLen ks)))}
    {rows : List (List ℕ)}
    (h : IsRun ((codec k ms ks).adapt (projRowLoop hash ctx)) reqs rows) :
    (∀ q ∈ reqs.filterMap Sum.getRight?, q.1 = tweakAt k ctx.gateIdx ∧ q.2.a ≠ 0) ∧
      ∀ q ∈ reqs.filterMap Sum.getRight?, ∀ q' ∈ reqs.filterMap Sum.getRight?,
        ccrKey q = ccrKey q' → q = q' := by
  have hiter : ∀ (n : ℕ) (hn : n ≤ sortModAt ms ctx.srcSort) (st : ProjRowState)
      (hst : st.x + n ≤ sortModAt ms ctx.srcSort)
      {r : List (ℕ ⊕ (BitString k × CCRInput (sortMod ms) (sortKeyLen ks)))} {st' : ProjRowState},
      IsRun ((codec k ms ks).adapt (OracleComp.iterate n (projRowStep hash ctx) st)) r st' →
      ∀ q ∈ r.filterMap Sum.getRight?,
        q.1 = tweakAt k ctx.gateIdx ∧ q.2.a ≠ 0 ∧
          q.2.source.val = ctx.srcSort ∧ q.2.target.val = ctx.tgtSort ∧
          q.2.b.val = (ctx.projTable.getD ((q.2.a.val + ctx.val % sortModAt ms ctx.srcSort) %
              sortModAt ms ctx.srcSort) 0 % sortModAt ms ctx.tgtSort +
            (sortModAt ms ctx.tgtSort - ctx.projTable.getD (ctx.val % sortModAt ms ctx.srcSort) 0 %
              sortModAt ms ctx.tgtSort)) % sortModAt ms ctx.tgtSort := by
    intro n
    induction n with
    | zero =>
        intro _ st _ r st' hr q hq
        simp only [OracleComp.iterate_zero, OracleCodec.adapt_pure] at hr
        obtain ⟨rfl, -⟩ := hr; simp at hq
    | succ n ih =>
        intro hn st hst r st' hr q hq
        rw [OracleComp.iterate_succ_bind, OracleCodec.adapt_bind] at hr
        obtain ⟨r₁, st₁, r₂, h₁, h₂, rfl⟩ := hr.bind
        obtain ⟨hx₁, hq₁⟩ := mem_filterMap_getRight_projRowStep hash k ms ks ctx hk hms hks st
          (by omega) h₁
        simp only [List.filterMap_append, List.mem_append] at hq
        exact hq.elim (hq₁ q) (ih (by omega) st₁ (by omega) h₂ q)
  simp only [projRowLoop, OracleCodec.adapt_bind, OracleCodec.adapt_pure] at h
  obtain ⟨st', hrun⟩ := isRun_bind_pure h
  have hall := hiter (sortModAt ctx.ms ctx.srcSort) (by rw [hms]) ⟨0, []⟩ (by simp [hms]) hrun
  refine ⟨fun q hq => ⟨(hall q hq).1, (hall q hq).2.1⟩, fun q hq q' hq' hkey => ?_⟩
  have h1 := hall q hq
  have h2 := hall q' hq'
  rcases q with ⟨t, ⟨i, j, L, a, b⟩⟩
  rcases q' with ⟨t', ⟨i', j', L', a', b'⟩⟩
  dsimp only [ccrKey] at hkey
  obtain ⟨rfl, hsig⟩ := Prod.mk.inj hkey
  obtain ⟨rfl, hLa⟩ := Sigma.mk.inj hsig
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hLa)
  have hj : j = j' := Fin.ext (h1.2.2.2.1.trans h2.2.2.2.1.symm)
  subst hj
  have hb : b = b' := ZMod.val_injective _ (h1.2.2.2.2.trans h2.2.2.2.2.symm)
  subst hb
  rfl

private theorem isLegal_bmrReduceGateStep_iter (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (ctx : BMRReduceCtx) (hk : ctx.secParam = k) (hms : ctx.ms = ms)
    (hks : ctx.ks = ks) :
    ∀ (n : ℕ) (st : BMRReduceState), st.gateIdx + n ≤ 2 ^ k →
      ∀ {reqs : List (ℕ ⊕ (BitString k × CCRInput (sortMod ms) (sortKeyLen ks)))}
        {st' : BMRReduceState},
      IsRun ((codec k ms ks).adapt (OracleComp.iterate n (bmrReduceGateStep hash ctx) st))
        reqs st' →
      (∀ q ∈ reqs.filterMap Sum.getRight?,
        q.2.a ≠ 0 ∧ ∃ m, st.gateIdx ≤ m ∧ m < st.gateIdx + n ∧ q.1 = tweakAt k m) ∧
      ∀ q ∈ reqs.filterMap Sum.getRight?, ∀ q' ∈ reqs.filterMap Sum.getRight?,
        ccrKey q = ccrKey q' → q = q' := by
  intro n
  induction n with
  | zero =>
      intro st _ reqs st' hr
      simp only [OracleComp.iterate_zero, OracleCodec.adapt_pure] at hr
      obtain ⟨rfl, -⟩ := hr; exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ n ih =>
      intro st hbound reqs st' hr
      rw [OracleComp.iterate_succ_bind, OracleCodec.adapt_bind] at hr
      obtain ⟨r₁, st₁, r₂, h₁, h₂, rfl⟩ := hr.bind
      cases hrem : st.remGates with
      | nil =>
          simp only [bmrReduceGateStep, hrem, List.isEmpty_nil, ↓reduceIte,
            OracleCodec.adapt_pure] at h₁
          obtain ⟨rfl, hst⟩ := h₁; cases hst
          obtain ⟨hA, hB⟩ := ih st (by omega) h₂
          refine ⟨fun q hq => ?_, hB⟩
          obtain ⟨ha, m, hm1, hm2, ht⟩ := hA q hq
          exact ⟨ha, m, hm1, by omega, ht⟩
      | cons g gs =>
          have hPure {st₁ : BMRReduceState} (hgi : st₁.gateIdx = st.gateIdx + 1)
              (h₂' : IsRun ((codec k ms ks).adapt
                (OracleComp.iterate n (bmrReduceGateStep hash ctx) st₁)) r₂ st') :
              (∀ q ∈ ([] ++ r₂).filterMap Sum.getRight?,
                q.2.a ≠ 0 ∧ ∃ m, st.gateIdx ≤ m ∧ m < st.gateIdx + (n + 1) ∧ q.1 = tweakAt k m) ∧
              ∀ q ∈ ([] ++ r₂).filterMap Sum.getRight?, ∀ q' ∈ ([] ++ r₂).filterMap Sum.getRight?,
                ccrKey q = ccrKey q' → q = q' := by
            obtain ⟨hA, hB⟩ := ih st₁ (by omega) h₂'
            refine ⟨fun q hq => ?_, hB⟩
            obtain ⟨ha, m, hm1, hm2, ht⟩ := hA q hq
            exact ⟨ha, m, by omega, by omega, ht⟩
          simp only [bmrReduceGateStep, hrem, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons] at h₁
          split_ifs at h₁
          · rw [OracleCodec.adapt_pure] at h₁; obtain ⟨rfl, rfl⟩ := h₁; exact hPure rfl h₂
          · rw [OracleCodec.adapt_pure] at h₁; obtain ⟨rfl, rfl⟩ := h₁; exact hPure rfl h₂
          · simp only [OracleCodec.adapt_bind, OracleCodec.adapt_pure] at h₁
            obtain ⟨r₁', rows, r₁'', hrows, ⟨rfl, rfl⟩, rfl⟩ := h₁.bind
            simp only [List.append_nil]
            obtain ⟨hP1, hP2⟩ := mem_filterMap_getRight_projRowLoop hash k ms ks _ hk hms hks hrows
            obtain ⟨hA, hB⟩ := ih _ (by dsimp only; omega) h₂
            dsimp only at hA
            have hsep (q) (hq : q ∈ r₁'.filterMap Sum.getRight?)
                (q') (hq' : q' ∈ r₂.filterMap Sum.getRight?) (heq : q.1 = q'.1) : False := by
              obtain ⟨-, m, hm1, hm2, ht2⟩ := hA q' hq'
              have hEq := injOn_tweakAt k (2 ^ k) le_rfl (by simp only [Set.mem_Iio]; omega)
                (by simp only [Set.mem_Iio]; omega) ((hP1 q hq).1.symm.trans (heq.trans ht2))
              dsimp only at hEq
              omega
            refine ⟨fun q hq => ?_, fun q hq q' hq' hkey => ?_⟩
            · simp only [List.filterMap_append, List.mem_append] at hq
              rcases hq with hq | hq
              · exact ⟨(hP1 q hq).2, st.gateIdx, le_rfl, by omega, (hP1 q hq).1⟩
              · obtain ⟨ha, m, hm1, hm2, ht⟩ := hA q hq
                exact ⟨ha, m, by omega, by omega, ht⟩
            · simp only [List.filterMap_append, List.mem_append] at hq hq'
              have htEq : q.1 = q'.1 := (Prod.mk.inj hkey).1
              rcases hq with hq | hq <;> rcases hq' with hq' | hq'
              · exact hP2 q hq q' hq' hkey
              · exact False.elim (hsep q hq q' hq' htEq)
              · exact False.elim (hsep q' hq' q hq htEq.symm)
              · exact hB q hq q' hq' hkey

/-- The `codec`-adapted `bmr16Reduction` is legal on every execution path. -/
theorem isLegal_bmr16Reduction (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k : ℕ) :
    CCRAdversary.IsLegal ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k [])) := by
  intro reqs b hrun
  simp only [bmr16Reduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample] at hrun
  obtain ⟨r₁, ⟨ch, state⟩, r₂, h₁, h₂, rfl⟩ := hrun.bind
  rw [List.filterMap_append, filterMap_getRight_of_isRun_sample _ h₁, List.nil_append]
  dsimp only at h₂
  split_ifs at h₂ with hadm
  · have hlt : ch.circuit.gates.length < 2 ^ k := by
      simp only [admissibleBMR, admissibleCircuit, Bool.and_eq_true, decide_eq_true_eq] at hadm
      exact hadm.1.1.2
    simp only [OracleCodec.adapt_bind, OracleCodec.adapt_sample] at h₂
    obtain ⟨rA, A, r₃, hA, h₃, rfl⟩ := h₂.bind
    obtain ⟨rL, V, rG, hL, hG, rfl⟩ := h₃.bind
    rw [List.filterMap_append, List.filterMap_append, filterMap_getRight_of_isRun_sample _ hA,
      filterMap_getRight_of_isRun_sample _ hG, List.nil_append, List.append_nil]
    simp only [bmrReduceLoop, OracleCodec.adapt_bind, OracleCodec.adapt_pure] at hL
    obtain ⟨st', hiter⟩ := isRun_bind_pure hL
    obtain ⟨h1, h2⟩ := isLegal_bmrReduceGateStep_iter hash k (ms k) (ks k) ⟨k, ms k, ks k, ch⟩
      rfl rfl rfl ch.circuit.gates.length _ (by simp; omega) hiter
    exact ⟨fun q hq => (h1 q hq).1, h2⟩
  · rw [OracleCodec.adapt_sample] at h₂
    rw [filterMap_getRight_of_isRun_sample _ h₂]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-! ### Exact `PMF` law equality with `BMR16.reduction` for every deterministic oracle -/

private theorem addModVec_labelToWord_zero (ms ks : List ℕ) {j : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) j) :
    addModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
      (labelToWord ms ks L) (zeroModVec (sortKeyLenAt ks j.val)) = labelToWord ms ks L := by
  rw [← labelToWord_zero ms ks j, ← labelToWord_add, add_zero]

private theorem eval_run_projRowLoop (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ)
    (O : (q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks)) →
      Label (sortMod ms) (sortKeyLen ks) q.2.target)
    (gateIdx : ℕ) {i j : Fin ms.length} (W : Label (sortMod ms) (sortKeyLen ks) i)
    (v : ZMod (sortMod ms i)) (projTable : List ℕ) :
    let φ : Projection (sortMod ms) i j := fun x => (projTable.getD x.val 0 : ZMod (sortMod ms j))
    ProbComp.eval (((codec k ms ks).adapt
        (projRowLoop hash ⟨k, ms, ks, gateIdx, i.val, j.val, labelToWord ms ks W, v.val,
          projTable⟩)).run (fun q => pure (O q))) =
      PMF.pure (List.ofFn fun x : Fin (sortModAt ms i.val) =>
        labelToWord ms ks (rowsWith O (hashAt hash k ms ks) (tweakAt k gateIdx) W v φ
          (x.val : ZMod (sortMod ms i)))) := by
  intro φ
  let f (x : ℕ) : List ℕ :=
    labelToWord ms ks (rowsWith O (hashAt hash k ms ks) (tweakAt k gateIdx) W v φ
      (x : ZMod (sortMod ms i)))
  have hstep (x : ℕ) (hx : x < sortModAt ms i.val) (acc : List (List ℕ)) :
      ProbComp.eval (((codec k ms ks).adapt
          (projRowStep hash ⟨k, ms, ks, gateIdx, i.val, j.val, labelToWord ms ks W, v.val,
            projTable⟩ ⟨x, acc⟩)).run (fun q => pure (O q))) =
        PMF.pure ⟨x + 1, f x :: acc⟩ := by
    have hxCast : ((x : ZMod (sortMod ms i)) = v) ↔ x = v.val :=
      ⟨fun h => by rw [← h, ZMod.val_natCast_of_lt hx], fun h => h ▸ ZMod.natCast_zmod_val v⟩
    dsimp only [projRowStep]
    rw [Nat.mod_eq_of_lt v.val_lt]
    split_ifs with hxv
    · simp only [OracleCodec.adapt_pure, ProbOracleComp.run_pure, ProbComp.eval_pure,
        f, rowsWith, ite_eq_left (hxCast.mpr hxv), labelToWord_hashAt, ofFn_tweakAt]
    · let q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks) :=
        (tweakAt k gateIdx,
          { source := i, target := j, label := W,
            a := (x : ZMod (sortMod ms i)) - v, b := φ (x : ZMod (sortMod ms i)) - φ v })
      have haVal : q.2.a.val = (x + (sortModAt ms i.val - v.val)) % sortModAt ms i.val := by
        have hcast : (((x + (sortModAt ms i.val - v.val)) % sortModAt ms i.val : ℕ) :
            ZMod (sortMod ms i)) = (x : ZMod (sortMod ms i)) - v := by
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub v.val_lt.le, ZMod.natCast_self,
            zero_sub, ZMod.natCast_zmod_val, sub_eq_add_neg]
        change ((x : ZMod (sortMod ms i)) - v).val = _
        rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (sortModAt_pos ms i.val))]
      have hbVal : q.2.b.val =
          (projTable.getD x 0 % sortModAt ms j.val +
            (sortModAt ms j.val - projTable.getD v.val 0 % sortModAt ms j.val)) %
              sortModAt ms j.val := by
        have hcast : (((projTable.getD x 0 % sortModAt ms j.val +
            (sortModAt ms j.val - projTable.getD v.val 0 % sortModAt ms j.val)) %
              sortModAt ms j.val : ℕ) : ZMod (sortMod ms j)) =
            φ (x : ZMod (sortMod ms i)) - φ v := by
          simp only [φ, ZMod.val_natCast_of_lt hx, ZMod.natCast_mod, Nat.cast_add,
            ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg]
        change (φ (x : ZMod (sortMod ms i)) - φ v).val = _
        rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (sortModAt_pos ms j.val))]
      have hqWord : ((), encWordCCRQuery
          ⟨BitString.lowBits k gateIdx, i.val, j.val, labelToWord ms ks W,
            (x + (sortModAt ms i.val - v.val)) % sortModAt ms i.val,
            (projTable.getD x 0 % sortModAt ms j.val +
              (sortModAt ms j.val - projTable.getD v.val 0 % sortModAt ms j.val)) %
                sortModAt ms j.val⟩) = (codec k ms ks).encodeQuery q := by
        simp only [codec_encodeQuery, encodeCCRQueryWord, ofFn_tweakAt, haVal, hbVal, q]
      have htake : List.take ((sortKeyLenAt ks j.val + 1) * (2 * sortModAt ms j.val + 1))
          (encList encUnary (labelToWord ms ks (O q))) =
          encList encUnary (labelToWord ms ks (O q)) :=
        List.take_of_length_le (encList_unary_le_of_isNormWord
          ⟨length_labelToWord ms ks (O q), fun _ hy => mem_labelToWord_lt ms ks (O q) hy⟩)
      rw [OracleCodec.run_adapt]
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, hqWord, OracleCodec.functionOracle_encodeQuery, codec_encodeReply,
        map_pure, pure_bind, htake, Decoder.decode_enc, addModVec_labelToWord_zero,
        ProbComp.eval_pure, f, rowsWith, ite_eq_right (mt hxCast.mp hxv), q]
  have hiter : ∀ (n start : ℕ) (acc : List (List ℕ)), start + n ≤ sortModAt ms i.val →
      ProbComp.eval (((codec k ms ks).adapt (OracleComp.iterate n
          (projRowStep hash ⟨k, ms, ks, gateIdx, i.val, j.val, labelToWord ms ks W, v.val,
            projTable⟩) ⟨start, acc⟩)).run (fun q => pure (O q))) =
        PMF.pure ⟨start + n, ((List.range n).map fun r => f (start + r)).reverse ++ acc⟩ := by
    intro n
    induction n with
    | zero =>
        intro start acc _
        simp [OracleComp.iterate_zero, OracleCodec.adapt_pure, ProbOracleComp.run_pure,
          ProbComp.eval_pure]
    | succ n ih =>
        intro start acc hn
        rw [OracleComp.iterate_succ_bind, OracleCodec.adapt_bind, ProbOracleComp.run_bind,
          ProbComp.eval_bind, hstep start (by omega) acc, PMF.pure_bind,
          ih (start + 1) (f start :: acc) (by omega)]
        refine congrArg PMF.pure ?_
        have h1 : start + 1 + n = start + (n + 1) := by omega
        have h2 : ((List.range n).map fun r => f (start + 1 + r)).reverse ++ f start :: acc =
            ((List.range (n + 1)).map fun r => f (start + r)).reverse ++ acc := by
          rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.map_map]
          simp only [Nat.add_zero]
          congr 2
          exact List.map_congr_left fun r _ => congrArg f (by omega)
        rw [h1, h2]
  simp only [projRowLoop, OracleCodec.adapt_bind, OracleCodec.adapt_pure, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hiter (sortModAt ms i.val) 0 [] (by omega), PMF.pure_bind]
  refine congrArg PMF.pure ?_
  rw [List.append_nil, List.reverse_reverse]
  exact List.ext_getElem (by simp) fun idx hi _ => by simp [f]

private theorem finishProjGate_eq (ms ks : List ℕ) {i j : Fin ms.length}
    (u : ZMod (sortMod ms i) → Label (sortMod ms) (sortKeyLen ks) j)
    (W : Label (sortMod ms) (sortKeyLen ks) i) (v : ZMod (sortMod ms i)) :
    let rows := List.ofFn fun x : Fin (sortModAt ms i.val) =>
      labelToWord ms ks (u (x.val : ZMod (sortMod ms i)))
    let G := reduceRows u (W.2 - v)
    finishProjGate ms ks i.val j.val (labelToWord ms ks W) v.val rows =
      (projTableToWord ms ks G.1, labelToWord ms ks G.2) := by
  intro rows G
  have hm := sortModAt_pos ms i.val
  have hnegTau :
      ((v.val % sortModAt ms i.val + (sortModAt ms i.val -
        (labelToWord ms ks W).getD (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val)) %
        sortModAt ms i.val : ℕ) = (-(W.2 - v)).val := by
    have hcast : (((v.val % sortModAt ms i.val + (sortModAt ms i.val -
        (labelToWord ms ks W).getD (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val)) %
        sortModAt ms i.val : ℕ) : ZMod (sortMod ms i)) = -(W.2 - v) := by
      rw [getD_labelToWord_colour, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod,
        ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sub,
        sub_eq_add_neg]
    rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hm)]
  have hget (c : ZMod (sortMod ms i)) : rows.getD c.val [] = labelToWord ms ks (u c) := by
    simp only [rows, List.getD_eq_getElem?_getD, List.getElem?_ofFn, c.val_lt, ↓reduceDIte,
      Option.getD_some, ZMod.natCast_zmod_val]
  dsimp only [finishProjGate]
  rw [hnegTau, hget (-(W.2 - v))]
  refine Prod.ext ?_ (labelToWord_neg ms ks (u (-(W.2 - v)))).symm
  refine List.ext_getElem (by simp [projTableToWord]) fun r hr _ => ?_
  have hrlt : r < sortModAt ms i.val - 1 := by simpa using hr
  have hcast : (((r + 1 + (-(W.2 - v)).val) % sortModAt ms i.val : ℕ) : ZMod (sortMod ms i)) =
      ((r + 1 : ℕ) : ZMod (sortMod ms i)) - (W.2 - v) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, sub_eq_add_neg]
    push_cast
    ring
  have hidx : (r + 1 + (-(W.2 - v)).val) % sortModAt ms i.val =
      (((r + 1 : ℕ) : ZMod (sortMod ms i)) - (W.2 - v)).val := by
    rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hm)]
  simp only [projTableToWord, List.getElem_map, List.getElem_range, hrlt, ↓reduceDIte, hidx, hget,
    ← labelToWord_sub, G, reduceRows]

private theorem eval_run_bmrReduceGateStep_buildGates (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ)
    (O : (q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks)) →
      Label (sortMod ms) (sortKeyLen ks) q.2.target)
    (ch : BMRChallenge) :
    ∀ (gs : List WordBMRGate) (gateIdx : ℕ) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true)
      (A : Env (Label (sortMod ms) (sortKeyLen ks)) Γ)
      (V : Env (Residue (sortMod ms)) Γ) (tablesRev : List (List (List ℕ))),
      let built := buildGates ms gs Γ outs hadm houts
      let R := reduceWith O (hashAt hash k ms ks) (tweakAt k) gateIdx built.2 A V
      ∃ stF : BMRReduceState,
        ProbComp.eval (((codec k ms ks).adapt
            (OracleComp.iterate gs.length (bmrReduceGateStep hash ⟨k, ms, ks, ch⟩)
              ⟨gateIdx, gs, sortsOf Γ, envResiduesToWord ms V, envLabelsToWord ms ks A,
                tablesRev⟩)).run (fun q => pure (O q))) =
          PMF.pure stF ∧
        stF.tablesRev.reverse = tablesRev.reverse ++ tablesToWord ms ks built.2 R.1 ∧
        (outs.map fun r => stF.sorts.getD r 0) = sortsOf built.1 ∧
        (outs.map fun r => stF.labels.getD r []) = envLabelsToWord ms ks R.2 ∧
        (outs.map fun r => stF.vals.getD r 0) = envResiduesToWord ms (built.2.eval V) := by
  intro gs
  induction gs with
  | nil =>
      intro gateIdx Γ outs _ _ A V tablesRev
      exact ⟨⟨gateIdx, [], sortsOf Γ, envResiduesToWord ms V, envLabelsToWord ms ks A, tablesRev⟩,
        by simp [OracleComp.iterate_zero, OracleCodec.adapt_pure, ProbOracleComp.run_pure,
          ProbComp.eval_pure],
        by simp [buildGates, tablesToWord],
        (sortsOf_buildOuts Γ outs _).symm,
        (envLabelsToWord_gather_buildOuts ms ks A outs _).symm,
        (envResiduesToWord_gather_buildOuts ms V outs _).symm⟩
  | cons g gs ih =>
      intro gateIdx Γ outs hadm houts A V tablesRev
      have hg := admissibleGate_of_foldl_cons ms Γ g gs hadm
      rw [List.length_cons, OracleComp.iterate_succ_bind, OracleCodec.adapt_bind,
        ProbOracleComp.run_bind, ProbComp.eval_bind]
      dsimp only
      rw [buildGates]
      by_cases h0 : g.kind = 0
      · have hgi := admissibleGate_add_parts ms Γ g hg h0
        rw [dite_eq_left h0]
        let i : Fin ms.length := ⟨g.targetSort, hgi.1⟩
        have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (i :: Γ) := by
          simp [stepGateSorts, gateOutSort, h0, sortsOf, i]
        have hval : evalGateVal ms (sortsOf Γ) (envResiduesToWord ms V) g =
            ((buildAddArgs Γ i g.args hgi.2).map V.get).sum.val := by
          simp only [evalGateVal, h0, ↓reduceIte]
          exact (sum_map_buildAddArgs_vals ms V i g.args hgi.2).symm
        have hlbl : sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
            (g.args.map fun r => (envLabelsToWord ms ks A).getD r []) =
            labelToWord ms ks ((buildAddArgs Γ i g.args hgi.2).map A.get).sum := by
          rw [labelToWord_sum, map_labelToWord_buildAddArgs]
        simp only [bmrReduceGateStep, List.isEmpty_cons, Bool.false_eq_true, List.headD_cons,
          List.tail_cons, h0, ↓reduceIte, OracleCodec.adapt_pure, ProbOracleComp.run_pure,
          ProbComp.eval_pure, hstepSorts, hval, hlbl, PMF.pure_bind]
        exact ih (gateIdx + 1) (i :: Γ) outs _ _
          (Env.cons ((buildAddArgs Γ i g.args hgi.2).map A.get).sum A)
          (Env.cons ((buildAddArgs Γ i g.args hgi.2).map V.get).sum V) tablesRev
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · obtain ⟨harg, hcoeff⟩ := admissibleGate_mul_parts ms Γ g hg h1
          rw [dite_eq_left h1]
          let i : Fin ms.length := Γ[g.arg]
          have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (i :: Γ) := by
            simp only [stepGateSorts, gateOutSort, h1, ↓reduceIte, sortsOf_getD Γ g.arg harg]; rfl
          have hval : evalGateVal ms (sortsOf Γ) (envResiduesToWord ms V) g =
              ((g.coeff : ZMod (sortMod ms i)) * V.get (refOfNat Γ g.arg harg)).val := by
            simp only [evalGateVal, h1, one_ne_zero, ↓reduceIte, sortsOf_getD Γ g.arg harg,
              getD_envResiduesToWord ms V g.arg harg, ← ZMod.val_natCast, Nat.cast_mul,
              ZMod.natCast_zmod_val, i]
          have hlbl : smulModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val) g.coeff
              ((envLabelsToWord ms ks A).getD g.arg []) =
              labelToWord ms ks ((g.coeff : ZMod (sortMod ms i)) •
                A.get (refOfNat Γ g.arg harg)) := by
            rw [getD_envLabelsToWord ms ks A g.arg harg, labelToWord_smul,
              ZMod.val_natCast_of_lt (hcoeff harg)]
          dsimp only [i] at hval hlbl
          simp only [bmrReduceGateStep, List.isEmpty_cons, Bool.false_eq_true, List.headD_cons,
            List.tail_cons, h1, one_ne_zero, ↓reduceIte, OracleCodec.adapt_pure,
            ProbOracleComp.run_pure, ProbComp.eval_pure, hstepSorts, sortsOf_getD Γ g.arg harg,
            hval, hlbl, PMF.pure_bind]
          exact ih (gateIdx + 1) (i :: Γ) outs _ _
            (Env.cons ((g.coeff : ZMod (sortMod ms i)) • A.get (refOfNat Γ g.arg harg)) A)
            (Env.cons ((g.coeff : ZMod (sortMod ms i)) * V.get (refOfNat Γ g.arg harg)) V) tablesRev
        · have h2 := admissibleGate_proj_parts ms Γ g hg h0 h1
          rw [dite_eq_right h1]
          let i : Fin ms.length := Γ[g.arg]'(h2.2.1)
          let j : Fin ms.length := ⟨g.targetSort, h2.2.2⟩
          let φ : Projection (sortMod ms) i j :=
            fun x => (g.projTable.getD x.val 0 : ZMod (sortMod ms j))
          have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (j :: Γ) := by
            simp [stepGateSorts, gateOutSort, h1, sortsOf, j]
          have hval : evalGateVal ms (sortsOf Γ) (envResiduesToWord ms V) g =
              (φ (V.get (refOfNat Γ g.arg h2.2.1))).val := by
            simp only [evalGateVal, h0, h1, ↓reduceIte, getD_envResiduesToWord ms V g.arg h2.2.1, φ]
            rw [ZMod.val_natCast]
          let G := reduceRows (rowsWith O (hashAt hash k ms ks) (tweakAt k gateIdx)
            (A.get (refOfNat Γ g.arg h2.2.1)) (V.get (refOfNat Γ g.arg h2.2.1)) φ)
            ((A.get (refOfNat Γ g.arg h2.2.1)).2 - V.get (refOfNat Γ g.arg h2.2.1))
          have hloop := eval_run_projRowLoop hash k ms ks O gateIdx (j := j)
            (A.get (refOfNat Γ g.arg h2.2.1)) (V.get (refOfNat Γ g.arg h2.2.1)) g.projTable
          have hfin := finishProjGate_eq ms ks
            (rowsWith O (hashAt hash k ms ks) (tweakAt k gateIdx)
              (A.get (refOfNat Γ g.arg h2.2.1)) (V.get (refOfNat Γ g.arg h2.2.1)) φ)
            (A.get (refOfNat Γ g.arg h2.2.1)) (V.get (refOfNat Γ g.arg h2.2.1))
          dsimp only [j] at hloop hfin
          simp only [bmrReduceGateStep, List.isEmpty_cons, Bool.false_eq_true, List.headD_cons,
            List.tail_cons, h0, h1, ↓reduceIte, OracleCodec.adapt_bind, OracleCodec.adapt_pure,
            ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, sortsOf_getD Γ g.arg h2.2.1,
            getD_envLabelsToWord ms ks A g.arg h2.2.1, getD_envResiduesToWord ms V g.arg h2.2.1]
          rw [hloop, PMF.pure_bind, hfin, hstepSorts, hval, PMF.pure_bind]
          obtain ⟨stF, hrunF, htblF, hsoF, hlbF, hvaF⟩ := ih (gateIdx + 1) (j :: Γ) outs _ _
            (Env.cons G.2 A) (Env.cons (φ (V.get (refOfNat Γ g.arg h2.2.1))) V)
            (projTableToWord ms ks G.1 :: tablesRev)
          refine ⟨stF, hrunF, ?_, hsoF, hlbF, hvaF⟩
          simp only [htblF, List.reverse_cons, List.append_assoc, List.singleton_append,
            reduceWith, tablesToWord]
          rfl

/-- Exact `PMF` law equality linking the `codec`-adapted `bmr16Reduction` to `BMR16.reduction`
(with `sampleTypedInputLabels`) for every deterministic CCR oracle `O`, covering both
`ccrRealGame` (`O = ccrOracle (hashAt ...) δ`) and `ccrIdealGame` (`O q = f q.1 q.2`). -/
theorem eval_run_bmr16Reduction (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k : ℕ)
    (O : (q : BitString k × CCRInput (sortMod (ms k)) (sortKeyLen (ks k))) →
      Label (sortMod (ms k)) (sortKeyLen (ks k)) q.2.target) :
    ProbComp.eval (((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k [])).run
        (fun q => pure (O q))) =
      ProbComp.eval (do
        let (ch, state) ← (B k).choose ()
        if hadm : admissibleBMR k (ms k) ch = true then
          let T := toTypedChallenge k (ms k) ch hadm
          (BMR16.reduction (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
            (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V)))
            (sampleTypedInputLabels k (ms k) (ks k) T.inSorts)).run (fun q => pure (O q))
        else
          (B k).guess state none) := by
  simp only [bmr16Reduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleBMR k (ms k) ch = true
  · simp only [hadm, ↓reduceIte, ↓reduceDIte, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, BMR16.reduction]
    let T := toTypedChallenge k (ms k) ch hadm
    have hΓ : ch.circuit.inputSorts = sortsOf T.inSorts :=
      (sortsOf_toTypedChallenge_inSorts k (ms k) ch hadm).symm
    have hin : ch.input = envResiduesToWord (ms k) T.input :=
      (envResiduesToWord_toTypedChallenge_input k (ms k) ch hadm).symm
    rw [hΓ, ← eval_map_envLabelsToWord_sampleTypedInputLabels k (ms k) (ks k) T.inSorts,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
    dsimp only [Function.comp_def, bmrReduceLoop]
    simp only [OracleCodec.adapt_bind, OracleCodec.adapt_pure, ProbOracleComp.run_bind,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
    obtain ⟨hadmG, houtsG⟩ := admissibleGates_of_admissibleBMR k (ms k) ch hadm
    rw [hΓ, hin]
    obtain ⟨stF, hrunF, htblF, hsoF, hlbF, hvaF⟩ := eval_run_bmrReduceGateStep_buildGates hash k
      (ms k) (ks k) O ch ch.circuit.gates 0 T.inSorts ch.circuit.outputs hadmG houtsG A T.input []
    rw [hrunF, PMF.pure_bind, PMF.pure_bind]
    have hred : ProbComp.eval ((reduceM (hashAt hash k (ms k) (ks k)) (tweakAt k) 0 T.circuit A
        T.input).run fun q => pure (O q)) =
        PMF.pure (reduceWith O (hashAt hash k (ms k) (ks k)) (tweakAt k) 0
          T.circuit A T.input) := by
      rw [← ProbComp.eval_pure]
      exact congrArg ProbComp.eval
        (BMR16.interpret_reduceM O (hashAt hash k (ms k) (ks k)) (tweakAt k) 0
          T.circuit A T.input)
    rw [hred, PMF.pure_bind]
    simp only [List.reverse_nil, List.nil_append] at htblF
    have hV : (⟨stF.tablesRev.reverse, envLabelsToWord (ms k) (ks k) A,
        decodeWord (ms k) (ks k) (ch.circuit.outputs.map fun r => stF.sorts.getD r 0)
          (ch.circuit.outputs.map fun r => stF.labels.getD r [])
          (ch.circuit.outputs.map fun r => stF.vals.getD r 0)⟩ : BMRView) =
        viewToWord (ms k) (ks k)
          ⟨(reduceWith O (hashAt hash k (ms k) (ks k)) (tweakAt k) 0 T.circuit A T.input).1, A,
            BMR16.decode (T.circuit.eval T.input)
              (reduceWith O (hashAt hash k (ms k) (ks k)) (tweakAt k) 0
                T.circuit A T.input).2⟩ := by
      dsimp only [T, toTypedChallenge] at htblF hsoF hlbF hvaF ⊢
      simp only [viewToWord, htblF, hsoF, hlbF, hvaF, decodeWord_eq_envResiduesToWord]
    rw [hV]
  · simp [hadm]

/-! ### Asymptotic BMR16 simulation-based privacy from `MixedModulusCCR` -/

private theorem offsetSampleCount_le (ms ks : List ℕ) :
    offsetSampleCount ms ks ≤ (encList encUnary ms).length * (encList encUnary ks).length := by
  unfold offsetSampleCount
  have h1 : ((List.range ms.length).map (sortKeyLenAt ks)).sum ≤
      ms.length * (encList encUnary ks).length :=
    (List.sum_le_sum fun r _ => sortKeyLenAt_le_length_encList ks r).trans_eq (by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range])
  exact h1.trans (Nat.mul_le_mul_right _ (length_le_length_encList encUnary ms))

private theorem inputLabelSampleCount_le (ks : List ℕ) {n : ℕ} (Γ : List (Fin n)) :
    inputLabelSampleCount ks Γ ≤ Γ.length * ((encList encUnary ks).length + 1) := by
  induction Γ with
  | nil => simp [inputLabelSampleCount]
  | cons i Γ ih =>
      simp only [inputLabelSampleCount, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_one_mul] at ih ⊢
      have h := sortKeyLenAt_le_length_encList ks i.val
      omega

private theorem simTablesSampleCount_le (ms ks : List ℕ)
    {P : Fin ms.length → Fin ms.length → Type} {Γ Θ : List (Fin ms.length)}
    (C : MixedModulusCircuit (sortMod ms) P Γ Θ) :
    simTablesSampleCount ms ks C ≤
      C.size * ((2 + (encList encUnary ms).length) * ((encList encUnary ks).length + 1)) := by
  induction C with
  | output _ => simp [simTablesSampleCount]
  | add _ _ ih | mul _ _ _ ih =>
      simp only [simTablesSampleCount, MixedModulusCircuit.size, Nat.add_one_mul]
      exact ih.trans (Nat.le_add_right _ _)
  | @proj _ _ i j _ _ _ ih =>
      simp only [simTablesSampleCount, MixedModulusCircuit.size, Nat.add_one_mul]
      have hterm : (sortModAt ms i.val - 1) * (sortKeyLenAt ks j.val + 1) ≤
          (2 + (encList encUnary ms).length) * ((encList encUnary ks).length + 1) :=
        Nat.mul_le_mul ((Nat.sub_le _ _).trans (sortModAt_le_length_encList ms i.val))
          (Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks j.val) 1)
      omega

private theorem bind_eval_run_bmr16Reduction (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k : ℕ) {α : Type} (μ : PMF α)
    (O : α → (q : BitString k × CCRInput (sortMod (ms k)) (sortKeyLen (ks k))) →
      Label (sortMod (ms k)) (sortKeyLen (ks k)) q.2.target) :
    μ.bind (fun a => ProbComp.eval (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => pure (O a q))
        ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k [])))) =
      (ProbComp.eval ((B k).choose ())).bind fun ⟨ch, state⟩ =>
        if hadm : admissibleBMR k (ms k) ch = true then
          let T := toTypedChallenge k (ms k) ch hadm
          μ.bind fun a => ProbComp.eval (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin fun q => pure (O a q))
            (BMR16.reduction (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
              (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V)))
              (sampleTypedInputLabels k (ms k) (ks k) T.inSorts)))
        else ProbComp.eval ((B k).guess state none) := by
  have hrun (a : α) : ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun q => pure (O a q))
      ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k []))) =
      ProbComp.eval (((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k [])).run
        (fun q => pure (O a q))) := rfl
  simp_rw [hrun, eval_run_bmr16Reduction, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleBMR k (ms k) ch = true
  · simp only [hadm, ↓reduceDIte]; rfl
  · simp [hadm, PMF.bind_const]

private theorem closeTo_bmr16Real_ccrReal (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k M : ℕ)
    (hM : ∀ ch state, (ch, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      ch.circuit.inputSorts.length ≤ M) :
    CloseTo (bmr16RealExperiment ms ks hash B k)
      (ccrRealGame (hashAt hash k (ms k) (ks k))
        ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k [])))
      ((((encList encUnary (ms k)).length * (encList encUnary (ks k)).length +
        2 * (M * ((encList encUnary (ks k)).length + 1)) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  have hccr := bind_eval_run_bmr16Reduction ms ks hash B k
    (PMF.uniformOfFintype (∀ i : Fin (ms k).length,
      Fin (sortKeyLen (ks k) i) → ZMod (sortMod (ms k) i)))
    (fun δ => ccrOracle (hashAt hash k (ms k) (ks k)) δ)
  rw [ccrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform, hccr, bmr16RealExperiment,
    ProbComp.eval_bind]
  refine CloseTo.bind_right _ fun ⟨ch, state⟩ hmem => ?_
  by_cases hadm : admissibleBMR k (ms k) ch = true
  · simp only [hadm, ↓reduceIte, ↓reduceDIte, ProbComp.eval_bind]
    let T := toTypedChallenge k (ms k) ch hadm
    have hreal1 : CloseTo
        ((ProbComp.eval (garbleWord hash k (ms k) (ks k) ch)).bind
          fun V => ProbComp.eval ((B k).guess state (some V)))
        (BMR16.realGame (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
          (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V))))
        (((offsetSampleCount (ms k) (ks k) + inputLabelSampleCount (ks k) T.inSorts : ℕ) : ℝ≥0∞) /
          2 ^ k) := by
      have h := (closeTo_garbleWord_garble hash k (ms k) (ks k) ch hadm).symm.bind_left
        fun V => ProbComp.eval ((B k).guess state (some V))
      simpa only [BMR16.realGame, ProbComp.eval_bind, PMF.bind_map, Function.comp_def] using h
    have hreal2 : CloseTo
        (BMR16.realGame (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
          (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V))))
        ((PMF.uniformOfFintype (∀ i : Fin (ms k).length,
            Fin (sortKeyLen (ks k) i) → ZMod (sortMod (ms k) i))).bind fun δ =>
          ProbComp.eval (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin fun q =>
              pure (ccrOracle (hashAt hash k (ms k) (ks k)) δ q))
            (BMR16.reduction (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
              (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V)))
              (sampleTypedInputLabels k (ms k) (ks k) T.inSorts))))
        ((inputLabelSampleCount (ks k) T.inSorts : ℝ≥0∞) / 2 ^ k) := by
      rw [BMR16.realGame_eq_ccrRealGame]
      simp only [ccrRealGame, BMR16.reduction, OracleComp.interpret_bind,
        ProbOracleComp.interpret_sample, ProbComp.interpret_unifFin, BMR16.interpret_reduceM,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact CloseTo.bind_right _ fun δ _ =>
        (closeTo_sampleTypedInputLabels k (ms k) (ks k) T.inSorts).bind_left _
    refine (hreal1.trans hreal2).mono ?_
    rw [← ENNReal.add_div, ← Nat.cast_add]
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    have hlenT : T.inSorts.length ≤ M := by
      have hs := congrArg List.length (sortsOf_toTypedChallenge_inSorts k (ms k) ch hadm)
      simp only [sortsOf, List.length_map] at hs
      rw [hs]
      exact hM ch state hmem
    have h1 := offsetSampleCount_le (ms k) (ks k)
    have h2 := (inputLabelSampleCount_le (ks k) T.inSorts).trans (Nat.mul_le_mul_right _ hlenT)
    omega
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact (CloseTo.refl _).mono bot_le

private theorem closeTo_bmr16Sim_ccrIdeal (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → BMRAdversary σ) (k M : ℕ)
    (hM : ∀ ch state, (ch, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      ch.circuit.inputSorts.length ≤ M ∧ ch.circuit.gates.length ≤ M) :
    CloseTo (bmr16SimExperiment ms (simWord ms ks hash) B k)
      (ccrIdealGame ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k [])))
      (((2 * (M * ((encList encUnary (ks k)).length + 1)) +
        M * ((2 + (encList encUnary (ms k)).length) *
          ((encList encUnary (ks k)).length + 1)) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  have hccr := bind_eval_run_bmr16Reduction ms ks hash B k
    (PMF.uniformOfFintype (BitString k → CCRTable (sortMod (ms k)) (sortKeyLen (ks k))))
    (fun f q => f q.1 q.2)
  rw [ccrIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, hccr, bmr16SimExperiment,
    ProbComp.eval_bind]
  refine CloseTo.bind_right _ fun ⟨ch, state⟩ hmem => ?_
  by_cases hadm : admissibleBMR k (ms k) ch = true
  · simp only [hadm, ↓reduceIte, ↓reduceDIte, ProbComp.eval_bind]
    let T := toTypedChallenge k (ms k) ch hadm
    have hsim1 : CloseTo
        ((ProbComp.eval (simWord ms ks hash k ⟨ch.circuit.shape, evalOutputsWord (ms k) ch⟩)).bind
          fun V => ProbComp.eval ((B k).guess state (some V)))
        (BMR16.simGame (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
          (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V))))
        (((inputLabelSampleCount (ks k) T.inSorts +
            simTablesSampleCount (ms k) (ks k) T.circuit : ℕ) : ℝ≥0∞) / 2 ^ k) := by
      have h := (closeTo_simWord_simulate ms ks hash k ch hadm).symm.bind_left
        fun V => ProbComp.eval ((B k).guess state (some V))
      simpa only [BMR16.simGame, ProbComp.eval_bind, PMF.bind_map, Function.comp_def] using h
    have hsim2 : CloseTo
        (BMR16.simGame (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
          (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V))))
        ((PMF.uniformOfFintype (BitString k → CCRTable (sortMod (ms k)) (sortKeyLen (ks k)))).bind
          fun f => ProbComp.eval (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin
              fun q : BitString k × CCRInput (sortMod (ms k)) (sortKeyLen (ks k)) =>
                pure (f q.1 q.2))
            (BMR16.reduction (hashAt hash k (ms k) (ks k)) (tweakAt k) T.circuit T.input
              (fun V => (B k).guess state (some (viewToWord (ms k) (ks k) V)))
              (sampleTypedInputLabels k (ms k) (ks k) T.inSorts))))
        ((inputLabelSampleCount (ks k) T.inSorts : ℝ≥0∞) / 2 ^ k) := by
      rw [BMR16.simGame_eq_ccrIdealGame _ _ _ _ _ (injOn_tweakAt_toTypedChallenge k (ms k) ch hadm)]
      simp only [ccrIdealGame, BMR16.reduction, OracleComp.interpret_bind,
        ProbOracleComp.interpret_sample, ProbComp.interpret_unifFin, BMR16.interpret_reduceM,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact CloseTo.bind_right _ fun f _ =>
        (closeTo_sampleTypedInputLabels k (ms k) (ks k) T.inSorts).bind_left _
    refine (hsim1.trans hsim2).mono ?_
    rw [← ENNReal.add_div, ← Nat.cast_add]
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    have hlenT : T.inSorts.length ≤ M := by
      have hs := congrArg List.length (sortsOf_toTypedChallenge_inSorts k (ms k) ch hadm)
      simp only [sortsOf, List.length_map] at hs
      rw [hs]
      exact (hM ch state hmem).1
    have hsizeT : T.circuit.size ≤ M := by
      rw [size_toTypedChallenge]
      exact (hM ch state hmem).2
    have h1 := (inputLabelSampleCount_le (ks k) T.inSorts).trans (Nat.mul_le_mul_right _ hlenT)
    have h2 := (simTablesSampleCount_le (ms k) (ks k) T.circuit).trans
      (Nat.mul_le_mul_right _ hsizeT)
    omega
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact (CloseTo.refl _).mono bot_le

/-- Step toward asymptotic BMR16 mixed-modulus garbling privacy under `MixedModulusCCR`: for any
two-stage PPT adversary `B`, the distinguishing advantage between `bmr16RealExperiment` and
`simWord` is negligible whenever `MixedModulusCCR ms ks hash` holds. -/
theorem MixedModulusCCR.negligible_bmr16PrvSimAdvantage {ms ks : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} (h : MixedModulusCCR ms ks hash)
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBMRChallenge (encSilentOption encBMRView) encBool encσ B) :
    Negligible fun k =>
      Game.advantage (bmr16RealExperiment ms ks hash B k)
        (bmr16SimExperiment ms (simWord ms ks hash) B k) := by
  let R (k : ℕ) := ccrRealGame (hashAt hash k (ms k) (ks k))
    ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k []))
  let I (k : ℕ) := ccrIdealGame ((codec k (ms k) (ks k)).adapt (bmr16Reduction ms ks hash B k []))
  have hccr : Negligible fun k => Game.advantage (R k) (I k) :=
    h.secure _ ⟨isOraclePPT_bmr16Reduction h.ms_polyTime h.ks_polyTime h.hash_polyTime hB,
      fun k => isLegal_bmr16Reduction ms ks hash B k⟩
  obtain ⟨cB, dB, hlenB⟩ := hB.choose.length_le
  obtain ⟨cM, dM, hlenM⟩ := h.ms_polyTime.isPPTOn.length_le
  obtain ⟨cK, dK, hlenK⟩ := h.ks_polyTime.isPPTOn.length_le
  let M (k : ℕ) : ℕ := cB * (2 * k + 4) ^ dB
  let Lms (k : ℕ) : ℕ := cM * (k + 1) ^ dM
  let Lks (k : ℕ) : ℕ := cK * (k + 1) ^ dK
  have hmsLe (k : ℕ) : (encList encUnary (ms k)).length ≤ Lms k := by
    simpa only [encUnary_apply, List.length_replicate] using hlenM k (ms k) (by simp)
  have hksLe (k : ℕ) : (encList encUnary (ks k)).length ≤ Lks k := by
    simpa only [encUnary_apply, List.length_replicate] using hlenK k (ks k) (by simp)
  have hBLe (k : ℕ) (ch : BMRChallenge) (state : σ)
      (hmem : (ch, state) ∈ (ProbComp.eval ((B k).choose ())).support) :
      ch.circuit.inputSorts.length ≤ M k ∧ ch.circuit.gates.length ≤ M k := by
    have h1 := hlenB (k, ()) (ch, state) hmem
    have hinLen : (encProd encUnary encUnit (k, ())).length + 1 ≤ 2 * k + 4 := by
      enc_len [encUnit_apply]
    have hch : (encBMRChallenge ch).length ≤ M k :=
      (by enc_len : (encBMRChallenge ch).length ≤
          (encProd encBMRChallenge encσ (ch, state)).length).trans
        (h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hinLen dB)))
    have hIn : ch.circuit.inputSorts.length ≤ (encBMRChallenge ch).length := by
      have h' := length_le_length_encList encUnary ch.circuit.inputSorts
      enc_len [encBMRChallenge_apply, encWordBMRCircuit_apply] at h' ⊢
    have hG : ch.circuit.gates.length ≤ (encBMRChallenge ch).length := by
      have h' := length_le_length_encList encWordBMRGate ch.circuit.gates
      enc_len [encBMRChallenge_apply, encWordBMRCircuit_apply] at h' ⊢
    exact ⟨hIn.trans hch, hG.trans hch⟩
  have hle (k : ℕ) :
      (Game.advantage (bmr16RealExperiment ms ks hash B k)
        (bmr16SimExperiment ms (simWord ms ks hash) B k) : ℝ) ≤
      (Game.advantage (R k) (I k) : ℝ) +
      ((Lms k * Lks k + 4 * (M k * (Lks k + 1)) +
        M k * ((2 + Lms k) * (Lks k + 1)) : ℕ) : ℝ) / 2 ^ k := by
    have h1 : (Game.advantage (bmr16RealExperiment ms ks hash B k) (R k) : ℝ≥0∞) ≤
        (((Lms k * Lks k + 2 * (M k * (Lks k + 1)) : ℕ) : ℝ≥0∞) / 2 ^ k) :=
      (Game.closeTo_iff_coe_advantage_le.mp (closeTo_bmr16Real_ccrReal ms ks hash B k (M k)
        fun ch st hm => (hBLe k ch st hm).1)).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.add_le_add
          (Nat.mul_le_mul (hmsLe k) (hksLe k))
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (M k)
            (Nat.add_le_add_right (hksLe k) 1))))) _)
    have h2 : (Game.advantage (I k) (bmr16SimExperiment ms (simWord ms ks hash) B k) : ℝ≥0∞) ≤
        (((2 * (M k * (Lks k + 1)) + M k * ((2 + Lms k) * (Lks k + 1)) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
      rw [Game.advantage_comm]
      exact (Game.closeTo_iff_coe_advantage_le.mp (closeTo_bmr16Sim_ccrIdeal ms ks hash B k (M k)
        fun ch st hm => hBLe k ch st hm)).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.add_le_add
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (M k) (Nat.add_le_add_right (hksLe k) 1)))
          (Nat.mul_le_mul_left (M k) (Nat.mul_le_mul
            (Nat.add_le_add_left (hmsLe k) 2) (Nat.add_le_add_right (hksLe k) 1))))) _)
    ennreal_to_real at h1 h2
    game_trans [R k, I k] using [h1, le_rfl, h2]
  negligible using hle

/-- Step toward asymptotic BMR16 mixed-modulus garbling privacy under `MixedModulusCCR`: `simWord`
is a uniform strict PPT simulator witnessing `BMR16PrvSimSecure ms ks hash` whenever
`MixedModulusCCR ms ks hash` holds. -/
theorem MixedModulusCCR.bmr16PrvSimSecure {ms ks : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} (h : MixedModulusCCR ms ks hash) :
    BMR16PrvSimSecure ms ks hash :=
  ⟨simWord ms ks hash,
    isPPTOn_simWord h.ms_polyTime h.ks_polyTime h.hash_polyTime,
    fun _ hB => h.negligible_bmr16PrvSimAdvantage hB⟩

end Cslib.Crypto.Garbling.BMR16
