/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.GeneralLoop
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatWalkMachine
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Oracle
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSQuery
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# KMPS Theorem 7 Streaming Oracle Driver (`kmpsThm7Machine`)

Constructs and verifies the catalytic oracle step machine `kmpsThm7Machine` underlying Theorem 7
and the §3 single-query universally restoring remark of Koucký–Mertz–Pyne–Sami
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3): extending the `GeneralLoop` shell
(`modes 0..24, 33..35, 40..56`) with a 4-mode query-streaming oracle driver (`modes 27, 36, 37,
39`) that streams `encMatWalkQuery tag K iStart A` bit-by-bit onto the write-only oracle query
tape via `reaches_queryEntry_gen` (`mode 18 → 27`) while storing row/column loop counters in
`(pow.u, pow.v)`. Downstream `Theorem7.lean` packages these runs into the nine Theorem 7 and
single-query complexity-class inclusions.

## Main definitions

* `Cslib.Complexity.CatalyticStep.kmpsThm7Base`,
  `Cslib.Complexity.CatalyticStep.kmpsThm7Machine`: non-oracle base shell and full catalytic
  oracle step machine (`2`-query general mode for `sInit = none` and `1`-query direct-`s(n)`
  mode for `sInit = some sFn`).
* `Cslib.Complexity.CatalyticStep.toOracleCfg`,
  `Cslib.Complexity.CatalyticStep.OracleKMPSReaches`: bounded oracle macro-step reachability.
* `Cslib.Complexity.CatalyticStep.ptmTreeMatFin3`: `Fin 3`-valued view of `ptmTreeMatrix`.

## Main results

* `Cslib.Complexity.CatalyticStep.isKMPSGenLoopMachine_kmpsThm7Base`,
  `Cslib.Complexity.CatalyticStep.kmpsThm7Machine_inSpace`,
  `Cslib.Complexity.CatalyticStep.OracleKMPSReaches.ofGen`: base loop compatibility, linear-space
  step certificate, and zero-query lifting of `KMPSGenReaches` into `OracleKMPSReaches`.
* `Cslib.Complexity.CatalyticStep.reaches_thm7_twoQuery`: 2-query escape-then-decision protocol
  from `mode 36` to `mode 51`.
* `Cslib.Complexity.CatalyticStep.reaches_thm7_singleQuery_run`: end-to-end 1-query universally
  restoring execution from `initCfg` to halt.
* `Cslib.Complexity.CatalyticStep.exists_thm7_bounds`: uniform `O(s(n))` clean-state bit-length
  and `2 ^ (O(s(n)))` query-length ceilings.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3–§4, Theorem 7 and §3 remark, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### KMPS Theorem 7 catalytic oracle step machine (`modes 27, 36, 37, 39`) -/

/-- Non-oracle base transition function underlying `kmpsThm7Machine`: implements the full
`IsKMPSGenLoopMachine` shell (`modes 0..24, 33..35, 40..56`, parameterized by `sInit`) and makes
every aligned oracle mode (`27, 36..39`) a fixed point so minimal `KMPSGenReaches` paths avoid
them. -/
private def kmpsThm7BaseStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (sInit : Option (ℕ → ℕ)) (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let D_c := kmpsGenCatFactor k (Fintype.card State)
  if st.head.mode = 0 then kmpsGenStepInit M eS D_c sInit x
  else if st.head.inPos < st.head.tgtIn then
    .cont { st with head := { st.head with inPos := st.head.inPos + 1 } } .right false .stay
  else if st.head.tgtIn < st.head.inPos then
    .cont { st with head := { st.head with inPos := st.head.inPos - 1 } } .left false .stay
  else if st.head.catPos < st.head.tgtCat then
    .cont { st with head := { st.head with catPos := st.head.catPos + 1 } } .stay false .right
  else if st.head.tgtCat < st.head.catPos then
    .cont { st with head := { st.head with catPos := st.head.catPos - 1 } } .stay false .left
  else if st.head.mode ≤ 4 then kmpsGenStepInit M eS D_c sInit x
  else if st.head.mode ≤ 13 then kmpsStepTour M eS x
  else if st.head.mode ≤ 17 then kmpsStepBits x
  else if st.head.mode ≤ 24 then kmpsStepQuery M eS x
  else if st.head.mode ≤ 32 then .cont st .stay false .stay
  else if st.head.mode ≤ 35 then kmpsGenStepLocate x
  else if st.head.mode ≤ 39 then .cont st .stay false .stay
  else kmpsGenStepComp x

/-- Non-oracle base `CatalyticStepMachine` corresponding to `kmpsThm7BaseStep`. -/
def kmpsThm7Base {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (sInit : Option (ℕ → ℕ)) : CatalyticStepMachine KMPSState where
  init := kmpsInitState
  step := kmpsThm7BaseStep M eS sInit

/-- Predicate identifying the aligned oracle-streaming modes (`27` and `36..39`). -/
private def isThm7OracleMode (st : KMPSState) : Bool :=
  decide (st.head.inPos = st.head.tgtIn ∧ st.head.catPos = st.head.tgtCat ∧
    (st.head.mode = 27 ∨ (36 ≤ st.head.mode ∧ st.head.mode ≤ 39)))

/-- Oracle-streaming transitions on aligned `modes 27, 36, 37, 39`:
- `mode 36`: emit query `tag` (`false` in 2-query mode, `true` in single-query mode) → `mode 37`.
- `mode 37`: emit the `kThr` unary start-rank bits `decide (jBit < iStart)`, then start matrix
  streaming at `(pow.u, pow.v) = (0, 0)` → `mode 18`.
- `mode 27`: emit the two LSB-first bits of `query.val` returned by `reaches_queryEntry_gen`,
  advancing `(pow.u, pow.v)` over `[0..kThr] × [0..kThr]` → `mode 18` or `mode 39`.
- `mode 39`: submit query (first visit), then branch on `ansSym` (second visit): in 2-query mode
  after Query 1 (`!passSign`), if `ans = safeReply` loop to Query 2 (`tag = true`), else abort to
  `mode 51` with `tBit = false`; after Query 2 (`passSign = true`), exit to `mode 51` with
  `tBit = true, ans = ansBit`. -/
private def kmpsThm7OracleStep (safeReply singleQuery : Bool) (x : OracleStepInput KMPSState) :
    OracleStepAction KMPSState :=
  let st := x.state
  let p := st.params
  let sr := st.stream
  let pw := st.pow
  let q := st.query
  if st.head.mode = 36 then
    .emitQueryBit
      { st with
        head := { st.head with mode := 37 },
        stream := { sr with jBit := 0, passSign := singleQuery, bitThr := false, seenLo := false } }
      singleQuery
  else if st.head.mode = 37 then
    if sr.jBit < p.kThr then
      .emitQueryBit { st with stream := { sr with jBit := sr.jBit + 1 } }
        (decide (sr.jBit < sr.iStart))
    else
      .cont { st with
        head := { st.head with mode := 18 },
        pow := { pw with u := 0, v := 0 },
        query := { q with u := 0, v := 0 },
        stream := { sr with seenLo := false } } .stay false .stay
  else if st.head.mode = 27 then
    if !sr.seenLo then
      .emitQueryBit { st with stream := { sr with seenLo := true } } (decide (q.val % 2 = 1))
    else
      let nextSt : KMPSState :=
        if pw.v < p.kThr then
          { st with
            head := { st.head with mode := 18 },
            pow := { pw with v := pw.v + 1 },
            query := { q with u := pw.u, v := pw.v + 1 },
            stream := { sr with seenLo := false } }
        else if pw.u < p.kThr then
          { st with
            head := { st.head with mode := 18 },
            pow := { pw with u := pw.u + 1, v := 0 },
            query := { q with u := pw.u + 1, v := 0 },
            stream := { sr with seenLo := false } }
        else
          { st with
            head := { st.head with mode := 39 },
            stream := { sr with bitThr := false, seenLo := false } }
      .emitQueryBit nextSt (decide (q.val / 2 = 1))
  else
    if !sr.bitThr then
      .submitQuery { st with stream := { sr with bitThr := true } }
    else
      let ansBit := x.ansSym.getD false
      if !sr.passSign then
        if ansBit = safeReply then
          .emitQueryBit
            { st with
              head := { st.head with mode := 37 },
              stream := { sr with jBit := 0, passSign := true, bitThr := false, seenLo := false } }
            true
        else
          .cont { st with
            head := { st.head with mode := 51 },
            stream := { sr with tBit := false },
            comp := { st.comp with ans := false } } .stay false .stay
      else
        .cont { st with
          head := { st.head with mode := 51 },
          stream := { sr with tBit := true },
          comp := { st.comp with ans := ansBit } } .stay false .stay

/-- Full KMPS Theorem 7 catalytic oracle step machine. -/
def kmpsThm7Machine {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (safeReply : Bool) (sInit : Option (ℕ → ℕ)) : CatalyticOracleStepMachine KMPSState where
  init := kmpsInitState
  step x :=
    if isThm7OracleMode x.state then kmpsThm7OracleStep safeReply sInit.isSome x
    else OracleStepAction.ofStepAction
      (kmpsThm7BaseStep M eS sInit ⟨x.state, x.inSym, x.catSym⟩)

/-- `kmpsThm7Base` satisfies `IsKMPSGenLoopMachine`. -/
theorem isKMPSGenLoopMachine_kmpsThm7Base {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (sInit : Option (ℕ → ℕ)) :
    IsKMPSGenLoopMachine M eS (kmpsGenCatFactor k (Fintype.card State))
      (kmpsThm7Base M eS sInit) sInit where
  align_in_right x hm0 hlt := by simp [kmpsThm7Base, kmpsThm7BaseStep, hm0, hlt]
  align_in_left x hm0 hlt := by simp [kmpsThm7Base, kmpsThm7BaseStep, hm0, hlt, not_lt.mpr hlt.le]
  align_cat_right x hm0 hi hlt := by simp [kmpsThm7Base, kmpsThm7BaseStep, hm0, hi, hlt]
  align_cat_left x hm0 hi hlt := by
    simp [kmpsThm7Base, kmpsThm7BaseStep, hm0, hi, hlt, not_lt.mpr hlt.le]
  tour_eq x h5 h13 hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    have h4 : ¬ x.state.head.mode ≤ 4 := by omega
    simp [kmpsThm7Base, kmpsThm7BaseStep, h0, hi, hc, h4, h13]
  bits_eq x h14 h17 hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    have h4 : ¬ x.state.head.mode ≤ 4 := by omega
    have h13 : ¬ x.state.head.mode ≤ 13 := by omega
    simp [kmpsThm7Base, kmpsThm7BaseStep, h0, hi, hc, h4, h13, h17]
  query_eq x h18 h24 hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    have h4 : ¬ x.state.head.mode ≤ 4 := by omega
    have h13 : ¬ x.state.head.mode ≤ 13 := by omega
    have h17 : ¬ x.state.head.mode ≤ 17 := by omega
    simp [kmpsThm7Base, kmpsThm7BaseStep, h0, hi, hc, h4, h13, h17, h24]
  comp_eq x h40 h54 hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    have h4 : ¬ x.state.head.mode ≤ 4 := by omega
    have h13 : ¬ x.state.head.mode ≤ 13 := by omega
    have h17 : ¬ x.state.head.mode ≤ 17 := by omega
    have h24 : ¬ x.state.head.mode ≤ 24 := by omega
    have h32 : ¬ x.state.head.mode ≤ 32 := by omega
    have h35 : ¬ x.state.head.mode ≤ 35 := by omega
    have h39 : ¬ x.state.head.mode ≤ 39 := by omega
    have hnot54 : ¬ (x.state.head.mode = 54 ∧ x.state.comp.compT = 0) := fun ⟨h1, h2⟩ =>
      by have := h54 h1; omega
    simp [kmpsThm7Base, kmpsThm7BaseStep, kmpsGenStepComp, h0, hi, hc, h4, h13, h17, h24,
      h32, h35, h39, hnot54]
  init_eq := rfl
  init_mode0_eq x h0 := by simp [kmpsThm7Base, kmpsThm7BaseStep, h0]
  init_aligned_eq x h1 h4 hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    simp [kmpsThm7Base, kmpsThm7BaseStep, h0, hi, hc, h4]
  locate_eq x h33 h35 hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    have h4 : ¬ x.state.head.mode ≤ 4 := by omega
    have h13 : ¬ x.state.head.mode ≤ 13 := by omega
    have h17 : ¬ x.state.head.mode ≤ 17 := by omega
    have h24 : ¬ x.state.head.mode ≤ 24 := by omega
    have h32 : ¬ x.state.head.mode ≤ 32 := by omega
    simp [kmpsThm7Base, kmpsThm7BaseStep, h0, hi, hc, h4, h13, h17, h24, h32, h35]
  comp54_zero_eq x h54 _ hi hc := by
    simp [kmpsThm7Base, kmpsThm7BaseStep, h54, hi, hc]

/-! ### Linear-space transition certificates -/

private theorem kmpsThm7BaseStep_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (sInit : Option (ℕ → ℕ))
    (hsInit : ∀ f, sInit = some f →
      ComputableInSpaceWithOutput f encNat encNat fun n => (encNat n).length) :
    ComputableInSpaceWithOutput (kmpsThm7BaseStep M eS sInit) (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  have hst := computableInSpace_stepInput_state eKMPSState
  have := kmpsGenStepInit_inSpace M eS (kmpsGenCatFactor k (Fintype.card State)) sInit hsInit
  have := kmpsStepTour_inSpace M eS
  have := kmpsStepBits_inSpace
  have := kmpsStepQuery_inSpace M eS
  have := kmpsGenStepLocate_inSpace
  have := kmpsGenStepComp_inSpace
  have hcont (id cd : StepDir) {f : StepInput KMPSState → KMPSState}
      (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState
        fun x => (encStepInput eKMPSState x).length) :
      ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) id false cd)
        (encStepInput eKMPSState) (encStepAction eKMPSState)
        fun x => (encStepInput eKMPSState x).length :=
    computableInSpace_stepAction_cont_const eKMPSState hf id false cd
  space [kmpsThm7BaseStep]

private theorem kmpsThm7OracleStep_inSpace (safeReply singleQuery : Bool) :
    ComputableInSpaceWithOutput (kmpsThm7OracleStep safeReply singleQuery)
      (encOracleStepInput eKMPSState) (encOracleStepAction eKMPSState)
      fun x => (encOracleStepInput eKMPSState x).length := by
  let Bs : OracleStepInput KMPSState → ℕ := fun x => (encOracleStepInput eKMPSState x).length
  have hst := computableInSpace_oracleStepInput_state eKMPSState
  have hans := computableInSpace_oracleStepInput_ansSym eKMPSState
  have hemit {fs : OracleStepInput KMPSState → KMPSState} {fb : OracleStepInput KMPSState → Bool}
      (hfs : ComputableInSpaceWithOutput fs (encOracleStepInput eKMPSState) eKMPSState Bs)
      (hfb : ComputableInSpaceWithOutput fb (encOracleStepInput eKMPSState) encBool Bs) :
      ComputableInSpaceWithOutput (fun x => OracleStepAction.emitQueryBit (fs x) (fb x))
        (encOracleStepInput eKMPSState) (encOracleStepAction eKMPSState) Bs :=
    computableInSpace_oracleStepAction_emit hfs hfb
  have hsub {fs : OracleStepInput KMPSState → KMPSState}
      (hfs : ComputableInSpaceWithOutput fs (encOracleStepInput eKMPSState) eKMPSState Bs) :
      ComputableInSpaceWithOutput (fun x => OracleStepAction.submitQuery (fs x))
        (encOracleStepInput eKMPSState) (encOracleStepAction eKMPSState) Bs :=
    computableInSpace_oracleStepAction_submit hfs
  have hcont {fs : OracleStepInput KMPSState → KMPSState}
      (hfs : ComputableInSpaceWithOutput fs (encOracleStepInput eKMPSState) eKMPSState Bs) :
      ComputableInSpaceWithOutput (fun x => OracleStepAction.cont (fs x) .stay false .stay)
        (encOracleStepInput eKMPSState) (encOracleStepAction eKMPSState) Bs :=
    computableInSpace_oracleStepAction_cont hfs (by space) (by space) (by space) (by space)
      (by space)
  space [kmpsThm7OracleStep]

/-- Linear-space transition certificate for `kmpsThm7Machine`. -/
theorem kmpsThm7Machine_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (safeReply : Bool) (sInit : Option (ℕ → ℕ))
    (hsInit : ∀ f, sInit = some f →
      ComputableInSpaceWithOutput f encNat encNat fun n => (encNat n).length) :
    ComputableInSpaceWithOutput (kmpsThm7Machine M eS safeReply sInit).step
      (encOracleStepInput eKMPSState) (encOracleStepAction eKMPSState)
      fun x => (encOracleStepInput eKMPSState x).length := by
  have hst := computableInSpace_oracleStepInput_state eKMPSState
  have hbase := computableInSpace_oracleStepAction_ofStepAction
    (ComputableInSpaceWithOutput.budget_comp_linear (kmpsThm7BaseStep_inSpace M eS sInit hsInit)
      (computableInSpace_oracleStepInput_toStepInput eKMPSState))
  have hor := kmpsThm7OracleStep_inSpace safeReply sInit.isSome
  space [kmpsThm7Machine, isThm7OracleMode]

/-! ### Oracle macro-step reachability and zero-query lifting from `KMPSGenReaches` -/

/-- Lift a plain `CatalyticStepCfg KMPSState` into a `CatalyticOracleStepCfg KMPSState` with
given query buffer `qBuf`, answer tape `ans`, and query count `q`. -/
@[expose] def toOracleCfg {w : List Bool} (c : CatalyticStepCfg KMPSState w)
    (qBuf ans : List Bool) (q : ℕ) : CatalyticOracleStepCfg KMPSState w where
  state := c.state
  out := c.out
  inPos := c.inPos
  catTape := c.catTape
  catPos := c.catPos
  qBuf := qBuf
  ans := ans
  queriesMade := q

/-- On `sInit = none`, lifting `(kmpsThm7Base M eS none).initCfg w τ` with empty oracle channels
equals `(kmpsThm7Machine M eS safeReply none).initCfg w τ`. -/
theorem kmpsThm7Machine_initCfg_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (safeReply : Bool) (w τ : List Bool) :
    toOracleCfg ((kmpsThm7Base M eS none).initCfg w τ) [] [] 0 =
      (kmpsThm7Machine M eS safeReply none).initCfg w τ := by rfl

/-- Bounded macro-step reachability for `CatalyticOracleStepMachine KMPSState`, tracking clean
register bound `B`, catalytic head range `[0, cTot]`, and query buffer length `≤ qLen`. -/
@[expose] def OracleKMPSReaches (M : CatalyticOracleStepMachine KMPSState) (w : List Bool)
    (oracle : List Bool → Bool) (B cTot qLen : ℕ)
    (c₁ c₂ : CatalyticOracleStepCfg KMPSState w) : Prop :=
  ∃ T : ℕ,
    (M.macroStep w oracle)^[T] c₁ = c₂ ∧
    (∀ t < T, ∃ st, ((M.macroStep w oracle)^[t] c₁).state = some st ∧
      ((M.macroStep w oracle)^[t] c₁).out = none ∧ st.Bounded B) ∧
    (∀ t ≤ T, 0 ≤ ((M.macroStep w oracle)^[t] c₁).catPos ∧
      ((M.macroStep w oracle)^[t] c₁).catPos ≤ cTot) ∧
    (∀ t ≤ T, (((M.macroStep w oracle)^[t] c₁).qBuf).length ≤ qLen)

/-- Reflexivity of `OracleKMPSReaches`. -/
private theorem OracleKMPSReaches.refl {M : CatalyticOracleStepMachine KMPSState}
    {w : List Bool} {oracle : List Bool → Bool} {B cTot qLen : ℕ}
    {c : CatalyticOracleStepCfg KMPSState w}
    (h0 : 0 ≤ c.catPos) (h1 : c.catPos ≤ cTot) (hq : c.qBuf.length ≤ qLen) :
    OracleKMPSReaches M w oracle B cTot qLen c c :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun t ht => by
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    exact ⟨h0, h1⟩,
    fun t ht => by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      exact hq⟩

/-- Single macro-step constructor for `OracleKMPSReaches`. -/
private theorem OracleKMPSReaches.single {M : CatalyticOracleStepMachine KMPSState}
    {w : List Bool} {oracle : List Bool → Bool} {B cTot qLen : ℕ}
    {c₁ c₂ : CatalyticOracleStepCfg KMPSState w} {st : KMPSState}
    (hstep : M.macroStep w oracle c₁ = c₂) (hst : c₁.state = some st) (hout : c₁.out = none)
    (hB : st.Bounded B) (h0 : 0 ≤ c₁.catPos) (h1 : c₁.catPos ≤ cTot)
    (h0' : 0 ≤ c₂.catPos) (h1' : c₂.catPos ≤ cTot)
    (hq : c₁.qBuf.length ≤ qLen) (hq' : c₂.qBuf.length ≤ qLen) :
    OracleKMPSReaches M w oracle B cTot qLen c₁ c₂ :=
  ⟨1, hstep, fun t ht => by
      have ht0 : t = 0 := Nat.lt_one_iff.mp ht
      subst ht0
      exact ⟨st, hst, hout, hB⟩,
    fun t ht => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact ⟨h0, h1⟩
      · simpa only [Function.iterate_one, hstep] using ⟨h0', h1'⟩,
    fun t ht => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hq
      · simpa only [Function.iterate_one, hstep] using hq'⟩

/-- Transitivity of `OracleKMPSReaches`. -/
theorem OracleKMPSReaches.trans {M : CatalyticOracleStepMachine KMPSState}
    {w : List Bool} {oracle : List Bool → Bool} {B cTot qLen : ℕ}
    {c₁ c₂ c₃ : CatalyticOracleStepCfg KMPSState w}
    (h₁ : OracleKMPSReaches M w oracle B cTot qLen c₁ c₂)
    (h₂ : OracleKMPSReaches M w oracle B cTot qLen c₂ c₃) :
    OracleKMPSReaches M w oracle B cTot qLen c₁ c₃ := by
  obtain ⟨T₁, he₁, hB₁, hp₁, hq₁⟩ := h₁
  obtain ⟨T₂, he₂, hB₂, hp₂, hq₂⟩ := h₂
  refine ⟨T₁ + T₂, by rw [Nat.add_comm, Function.iterate_add_apply, he₁, he₂],
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hlt : t < T₁
    · exact hB₁ t hlt
    · rw [show t = (t - T₁) + T₁ by omega, Function.iterate_add_apply, he₁]
      exact hB₂ (t - T₁) (by omega)
  · by_cases hle : t ≤ T₁
    · exact hp₁ t hle
    · rw [show t = (t - T₁) + T₁ by omega, Function.iterate_add_apply, he₁]
      exact hp₂ (t - T₁) (by omega)
  · by_cases hle : t ≤ T₁
    · exact hq₁ t hle
    · rw [show t = (t - T₁) + T₁ by omega, Function.iterate_add_apply, he₁]
      exact hq₂ (t - T₁) (by omega)

/-- Any aligned oracle mode is a fixed point of `(kmpsThm7Base M eS sInit).macroStep w`. -/
private theorem baseMacroStep_fixed_of_oracleMode {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {sInit : Option (ℕ → ℕ)} {w : List Bool} {c : CatalyticStepCfg KMPSState w} {st : KMPSState}
    (hst : c.state = some st) (hout : c.out = none) (hor : isThm7OracleMode st = true) :
    (kmpsThm7Base M eS sInit).macroStep w c = c := by
  obtain ⟨hi, hc, hmode⟩ : st.head.inPos = st.head.tgtIn ∧ st.head.catPos = st.head.tgtCat ∧
      (st.head.mode = 27 ∨ (36 ≤ st.head.mode ∧ st.head.mode ≤ 39)) := by
    simpa [isThm7OracleMode] using hor
  have hstep : kmpsThm7BaseStep M eS sInit ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩ =
      .cont st .stay false .stay := by
    rcases hmode with h27 | ⟨h36, h39⟩
    · simp [kmpsThm7BaseStep, h27, hi, hc]
    · have h0 : ¬ st.head.mode = 0 := by omega
      have h4 : ¬ st.head.mode ≤ 4 := by omega
      have h13 : ¬ st.head.mode ≤ 13 := by omega
      have h17 : ¬ st.head.mode ≤ 17 := by omega
      have h24 : ¬ st.head.mode ≤ 24 := by omega
      have h32 : ¬ st.head.mode ≤ 32 := by omega
      have h35 : ¬ st.head.mode ≤ 35 := by omega
      simp [kmpsThm7BaseStep, h0, hi, hc, h4, h13, h17, h24, h32, h35, h39]
  rcases c with ⟨state, out, inPos, catTape, catPos⟩
  dsimp only at hst hout
  subst hst
  subst hout
  simp only [CatalyticStepMachine.macroStep, kmpsThm7Base, hstep, moveInputPos_stay, StepDir.toInt,
    Bool.false_eq_true, ↓reduceIte, add_zero]

/-- **Universal zero-query lift**: EVERY `KMPSGenReaches` of `kmpsThm7Base` lifts directly into
`OracleKMPSReaches` of `kmpsThm7Machine` preserving `qBuf`, `ans`, and `queriesMade` identically. -/
theorem OracleKMPSReaches.ofGen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w : List Bool} {oracle : List Bool → Bool}
    {B cTot qLen : ℕ} {c₁ c₂ : CatalyticStepCfg KMPSState w}
    {qBuf ans : List Bool} {q : ℕ} (hq : qBuf.length ≤ qLen)
    (hgen : KMPSGenReaches (kmpsThm7Base M eS sInit) w B cTot c₁ c₂) :
    OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
      (toOracleCfg c₁ qBuf ans q) (toOracleCfg c₂ qBuf ans q) := by
  classical
  let base := kmpsThm7Base M eS sInit
  let omach := kmpsThm7Machine M eS safeReply sInit
  obtain ⟨T, hEnd, hRunB, hPos⟩ := hgen
  have hex : ∃ t, (base.macroStep w)^[t] c₁ = c₂ := ⟨T, hEnd⟩
  let T₀ := Nat.find hex
  have hT₀_end : (base.macroStep w)^[T₀] c₁ = c₂ := Nat.find_spec hex
  have hT₀_le : T₀ ≤ T := Nat.find_min' hex hEnd
  have hstep_eq : ∀ t ≤ T₀,
      (omach.macroStep w oracle)^[t] (toOracleCfg c₁ qBuf ans q) =
        toOracleCfg ((base.macroStep w)^[t] c₁) qBuf ans q := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨st, hst, hout, _⟩ := hRunB t (by omega)
      have hnotOr : isThm7OracleMode st = false := by
        cases hor : isThm7OracleMode st with
        | false => rfl
        | true =>
          exfalso
          have hfix := baseMacroStep_fixed_of_oracleMode (M := M) (eS := eS) (sInit := sInit)
            hst hout hor
          have heq : (base.macroStep w)^[t] c₁ = c₂ := by
            have := Function.iterate_fixed hfix (T₀ - t)
            rw [← Function.iterate_add_apply, show T₀ - t + t = T₀ by omega, hT₀_end] at this
            exact this.symm
          exact Nat.find_min hex (by omega : t < T₀) heq
      set ct := (base.macroStep w)^[t] c₁
      dsimp only [CatalyticOracleStepMachine.macroStep, CatalyticStepMachine.macroStep,
        toOracleCfg, omach, kmpsThm7Machine]
      rw [hst]
      dsimp only
      simp only [hnotOr, Bool.false_eq_true, ↓reduceIte]
      cases hact : kmpsThm7BaseStep M eS sInit ⟨st, inputSymAt w ct.inPos, ct.catTape ct.catPos⟩ <;>
        simp [base, kmpsThm7Base, hact]
  refine ⟨T₀, by rw [hstep_eq T₀ le_rfl, hT₀_end], fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hstep_eq t ht.le]
    exact hRunB t (lt_of_lt_of_le ht hT₀_le)
  · rw [hstep_eq t ht]
    exact hPos t (ht.trans hT₀_le)
  · rw [hstep_eq t ht]
    exact hq

/-! ### Streaming `encMatWalkQuery tag K iStart A` (`modes 37 → 18 ↔ 27 → 39`) -/

/-- The `(K + 1) × (K + 1)` `Fin 3`-valued view of `ptmTreeMatrix`. -/
@[expose] noncomputable def ptmTreeMatFin3 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (σ : Fin c → Bool) (K : ℕ) :
    Fin (K + 1) → Fin (K + 1) → Fin 3 :=
  fun u v => ⟨ptmTreeMatrix M eS w s' c σ K u v,
    Nat.lt_succ_of_le (ptmTreeMatrix_le_two M eS w s' c σ K u v)⟩

/-- Column `K` of `ptmTreeMatrix` is `{0, 1}`-valued, so `% 2` recovers `ptmTreeAcceptVec`. -/
theorem ptmTreeAcceptVec_eq_mod_two {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (σ : Fin c → Bool) (K : ℕ) :
    (fun i : Fin K => (ptmTreeMatFin3 M eS w s' c σ K i.castSucc (Fin.last K)).val % 2) =
      ptmTreeAcceptVec M eS w s' c σ K := by
  funext i
  dsimp only [ptmTreeMatFin3, ptmTreeAcceptVec, ptmTreeMatrix, Matrix.of_apply, Fin.val_castSucc,
    Fin.val_last]
  simp only [i.isLt, lt_irrefl, ↓reduceIte]
  cases rankVertex (ptmForest M eS w s' c) σ i.val with
  | none => rfl
  | some x =>
    dsimp only
    cases x.1 with
    | none => rfl
    | some wCode =>
      dsimp only
      by_cases h : wState (Fintype.card State) wCode.val = 0 ∧
          wOut (Fintype.card State) wCode.val = 1
      · simp [h]
      · simp [h]

/-- Stream the `K` unary start-rank bits (`mode 37 → 18`), leaving `catMid` untouched. -/
private theorem reaches_streamStartBits {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w catMid ans : List Bool}
    {oracle : List Bool → Bool} {B cTot qLen q0 : ℕ}
    (st : KMPSState) (hin : st.head.inPos < w.length + 2)
    (hm : st.head.mode = 37) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot)
    (hjb : st.stream.jBit = 0) (tag : Bool) (hK_le_B : st.params.kThr ≤ B)
    (h64 : 64 ≤ B) (hqLen : matWalkQueryLen st.params.kThr ≤ qLen) (hB : st.Bounded B) :
    let K := st.params.kThr
    let pref := tag :: List.ofFn fun j : Fin K => decide (j.val < st.stream.iStart)
    let st18 : KMPSState :=
      { st with
        head := { st.head with mode := 18 },
        pow := { st.pow with u := 0, v := 0 },
        query := { st.query with u := 0, v := 0 },
        stream := { st.stream with jBit := K, seenLo := false } }
    OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
      (toOracleCfg (kmpsCfg w st hin catMid) [tag] ans q0)
      (toOracleCfg (kmpsCfg w st18 hin catMid) pref ans q0) ∧ st18.Bounded B := by
  intro K pref st18
  let omach := kmpsThm7Machine M eS safeReply sInit
  have h1K : 1 + K ≤ qLen := by
    have := (succ_le_matWalkQueryLen K).trans hqLen
    omega
  let fSt (j : ℕ) : KMPSState := { st with stream := { st.stream with jBit := j } }
  let fBuf (j : ℕ) : List Bool :=
    tag :: List.ofFn fun i : Fin j => decide (i.val < st.stream.iStart)
  have hBf (j : ℕ) (hj : j ≤ K) : (fSt j).Bounded B :=
    hB.with_stream hB.stream_le.1 (hj.trans hK_le_B)
  have hloop : ∀ j ≤ K, OracleKMPSReaches omach w oracle B cTot qLen
      (toOracleCfg (kmpsCfg w (fSt 0) hin catMid) (fBuf 0) ans q0)
      (toOracleCfg (kmpsCfg w (fSt j) hin catMid) (fBuf j) ans q0) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact OracleKMPSReaches.refl (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp)
        (by simp [toOracleCfg, fBuf]; omega)
    | succ j ih =>
      intro hj
      have hjLt : j < K := by omega
      have hbuf_eq : fBuf j ++ [decide (j < st.stream.iStart)] = fBuf (j + 1) := by
        simp only [fBuf, List.cons_append, List.cons.injEq, true_and]
        rw [List.ofFn_succ']
        simp
      have hstep : omach.macroStep w oracle
          (toOracleCfg (kmpsCfg w (fSt j) hin catMid) (fBuf j) ans q0) =
          toOracleCfg (kmpsCfg w (fSt (j + 1)) hin catMid) (fBuf (j + 1)) ans q0 := by
        simp [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, omach,
          kmpsThm7Machine, isThm7OracleMode, fSt, hm, hi, hc, kmpsThm7OracleStep, K, hjLt, hbuf_eq]
      exact (ih (by omega)).trans (OracleKMPSReaches.single hstep rfl rfl (hBf j (by omega))
        (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp)
        (by simp [toOracleCfg, fBuf]; omega) (by simp [toOracleCfg, fBuf]; omega))
  have hf0 : fSt 0 = st := by
    rcases st with ⟨hd, pa, cp, tr, bs, q, ⟨is, jb, tb, cr, sl, bt, sh, ps⟩, pw, rp⟩
    dsimp only [fSt] at hjb ⊢
    subst hjb
    rfl
  have hexit : omach.macroStep w oracle
      (toOracleCfg (kmpsCfg w (fSt K) hin catMid) (fBuf K) ans q0) =
      toOracleCfg (kmpsCfg w st18 hin catMid) pref ans q0 := by
    simp [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, omach,
      kmpsThm7Machine, isThm7OracleMode, fSt, st18, pref, fBuf, hm, hi, hc, kmpsThm7OracleStep,
      K, moveInputPos_stay, StepDir.toInt]
  have hB18 : st18.Bounded B := by
    have hp := hB.pow_le
    have hq := hB.query_le
    exact (((hB.with_head_mode ((by decide : 18 ≤ 64).trans h64)).with_pow hp.1 hp.2.1 hp.2.2.1
      hp.2.2.2.1 hp.2.2.2.2.1 (Nat.zero_le _) (Nat.zero_le _) hp.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2).with_query (Nat.zero_le _) (Nat.zero_le _)
      hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2).with_stream hB.stream_le.1 hK_le_B
  refine ⟨?_, hB18⟩
  have hr := (hloop K le_rfl).trans (OracleKMPSReaches.single hexit rfl rfl (hBf K le_rfl)
    (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp)
    (by simp [toOracleCfg, fBuf]; omega) (by simp [toOracleCfg, pref]; omega))
  simpa only [hf0, fBuf, List.ofFn_zero] using hr

/-- Stream one matrix entry `(u, v)` (`mode 18 → 27 → 18/39`): invokes `reaches_queryEntry_gen`
to evaluate `ptmTreeMatrix ... u v`, emits its two little-endian bits, restores `catMid`, and
advances `(pow.u, pow.v)` in row-major order. -/
private theorem reaches_streamMatrixEntry {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w catMid qBuf : List Bool}
    {oracle : List Bool → Bool} {s' c B cTot qLen u v : ℕ}
    (st : KMPSState) (hin : st.head.inPos < w.length + 2)
    (hlenCat : catMid.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c st.params B)
    (hm : st.head.mode = 18) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot)
    (hpu : st.pow.u = u) (hpv : st.pow.v = v) (hqu : st.query.u = u) (hqv : st.query.v = v)
    (hsl : st.stream.seenLo = false) (hu : u ≤ st.params.kThr) (hv : v ≤ st.params.kThr)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice catMid st.comp.actOff c)).card <
      st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hqBuf : qBuf.length + 2 ≤ qLen) (hB : st.Bounded B) :
    let K := st.params.kThr
    let entry := (ptmTreeMatFin3 M eS w s' c (catSlice catMid st.comp.actOff c) K
      ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩).val
    let done := u = K ∧ v = K
    let u' := if v < K then u else if u < K then u + 1 else u
    let v' := if v < K then v + 1 else if u < K then 0 else v
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2),
      cat' ≤ cTot ∧
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := if done then 39 else 18, inPos := in', tgtIn := in',
            catPos := cat', tgtCat := cat' },
          pow := if done then st.pow else { st.pow with u := u', v := v' },
          query := if done then q' else { q' with u := u', v := v' },
          tour := tr',
          stream := if done then { st.stream with bitThr := false, seenLo := false }
            else { st.stream with seenLo := false } }
      (∀ (ans : List Bool) (q0 : ℕ),
        OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
          (toOracleCfg (kmpsCfg w st hin catMid) qBuf ans q0)
          (toOracleCfg (kmpsCfg w stNext hin' catMid) (qBuf ++ matEntryBits entry) ans q0)) ∧
        stNext.Bounded B := by
  intro K entry done u' v'
  let omach := kmpsThm7Machine M eS safeReply sInit
  have hcore := (isKMPSGenLoopMachine_kmpsThm7Base M eS sInit).toIsKMPSCoreMachine
  obtain ⟨in', cat', q', tr', hin', hcat', hqval, hrQ, hB27⟩ :=
    reaches_queryEntry_gen hcore st catMid hlenCat hp hm (hqu ▸ hu) (hqv ▸ hv) hsmall hoffB hoffC
      hB hin (hi ▸ hin) hcp (hc ▸ hcp)
  have hvalEq : q'.val = entry := by
    rw [hqval]
    dsimp only [entry, ptmTreeMatFin3, K]
    congr 1 <;> exact Fin.ext (by omega)
  let st27 : KMPSState :=
    { st with
      head := { st.head with
        mode := 27, inPos := in', tgtIn := in', catPos := cat', tgtCat := cat' },
      query := q', tour := tr' }
  let st27b : KMPSState := { st27 with stream := { st27.stream with seenLo := true } }
  have hB27b : st27b.Bounded B := hB27.with_stream hB27.stream_le.1 hB27.stream_le.2
  let stNext : KMPSState :=
    { st with
      head := { st.head with
        mode := if done then 39 else 18, inPos := in', tgtIn := in',
        catPos := cat', tgtCat := cat' },
      pow := if done then st.pow else { st.pow with u := u', v := v' },
      query := if done then q' else { q' with u := u', v := v' },
      tour := tr',
      stream := if done then { st.stream with bitThr := false, seenLo := false }
        else { st.stream with seenLo := false } }
  have hbuf2 : qBuf ++ [decide (entry % 2 = 1)] ++ [decide (entry / 2 = 1)] =
      qBuf ++ matEntryBits entry := by
    simp [matEntryBits, List.append_assoc]
  have h64 := hp.sixtyfour_le_B
  have hK_B : K ≤ B := by have := hp.two_kThr_le_B; omega
  have hBnext : stNext.Bounded B := by
    by_cases hd : done
    · simp only [KMPSState.Bounded, stNext, hd, ↓reduceIte] at hB27 ⊢; omega
    · have hu' : u' ≤ B := by dsimp only [u']; split_ifs <;> omega
      have hv' : v' ≤ B := by dsimp only [v']; split_ifs <;> omega
      simp only [KMPSState.Bounded, stNext, hd, ↓reduceIte] at hB27 ⊢; omega
  refine ⟨in', cat', q', tr', hin', hcat', fun ans q0 => ?_, hBnext⟩
  have hr1 := OracleKMPSReaches.ofGen (safeReply := safeReply) (oracle := oracle) (qLen := qLen)
    (qBuf := qBuf) (ans := ans) (q := q0) (by omega) hrQ
  have hstep1 : omach.macroStep w oracle (toOracleCfg (kmpsCfg w st27 hin' catMid) qBuf ans q0) =
      toOracleCfg (kmpsCfg w st27b hin' catMid) (qBuf ++ [decide (entry % 2 = 1)]) ans q0 := by
    simp only [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, omach, kmpsThm7Machine,
      isThm7OracleMode, st27, st27b, kmpsThm7OracleStep, hsl, hvalEq, Bool.not_false, ↓reduceIte,
      and_self, true_or, decide_true, show ¬ (27 = 36) by decide, show ¬ (27 = 37) by decide]
  have hr2 := OracleKMPSReaches.single (qLen := qLen) hstep1 rfl rfl hB27 (Int.natCast_nonneg _)
    (Int.ofNat_le.mpr hcat') (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat')
    (by simp [toOracleCfg]; omega) (by simp [toOracleCfg]; omega)
  have hstep2 : omach.macroStep w oracle
      (toOracleCfg (kmpsCfg w st27b hin' catMid) (qBuf ++ [decide (entry % 2 = 1)]) ans q0) =
      toOracleCfg (kmpsCfg w stNext hin' catMid) (qBuf ++ matEntryBits entry) ans q0 := by
    simp only [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, omach, kmpsThm7Machine,
      isThm7OracleMode, st27b, st27, stNext, kmpsThm7OracleStep, hvalEq, hpu, hpv, hbuf2, K,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_self, true_or, decide_true,
      show ¬ (27 = 36) by decide, show ¬ (27 = 37) by decide]
    by_cases hvLt : v < K
    · have hnd : ¬ done := by dsimp only [done]; omega
      simp [hvLt, hnd, u', v', K]
    · by_cases huLt : u < K
      · have hnd : ¬ done := by dsimp only [done]; omega
        simp [hvLt, huLt, hnd, u', v', K]
      · have hd : done := ⟨by omega, by omega⟩
        simp [hvLt, huLt, hd, K]
  exact (hr1.trans hr2).trans
    (OracleKMPSReaches.single hstep2 rfl rfl hB27b (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat')
      (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat') (by simp [toOracleCfg]; omega)
      (by simp [toOracleCfg, matEntryBits]; omega))

/-- Row-major quotient/remainder step for `(K + 1) × (K + 1)` matrix streaming. -/
private theorem rowMajor_succ_div_mod {K m : ℕ} (hm : m < (K + 1) * (K + 1)) :
    let u := m / (K + 1)
    let v := m % (K + 1)
    (u = K ∧ v = K → m + 1 = (K + 1) * (K + 1)) ∧
    (¬ (u = K ∧ v = K) →
      m + 1 < (K + 1) * (K + 1) ∧
      (if v < K then u else if u < K then u + 1 else u) = (m + 1) / (K + 1) ∧
      (if v < K then v + 1 else if u < K then 0 else v) = (m + 1) % (K + 1)) := by
  intro u v
  have hdiv : (K + 1) * u + v = m := Nat.div_add_mod m (K + 1)
  have huLt : u < K + 1 := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hm)
  have hvLt : v < K + 1 := Nat.mod_lt m (Nat.succ_pos K)
  refine ⟨fun ⟨hu, hv⟩ => by nlinarith, fun hnd => ?_⟩
  have hlt2 : m + 1 < (K + 1) * (K + 1) := by
    rcases lt_or_eq_of_le (show u ≤ K by omega) with h | h
    · nlinarith
    · have : v < K := by omega
      nlinarith
  by_cases hvK : v < K
  · have hm1 : m + 1 = (K + 1) * u + (v + 1) := by omega
    refine ⟨hlt2, ?_, ?_⟩
    · simp only [hvK, ↓reduceIte]
      rw [hm1, Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt (by omega : v + 1 < K + 1),
        add_zero]
    · simp only [hvK, ↓reduceIte]
      rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : v + 1 < K + 1)]
  · have huK : u < K := by omega
    have hm1 : m + 1 = (K + 1) * (u + 1) + 0 := by nlinarith
    refine ⟨hlt2, ?_, ?_⟩
    · simp only [hvK, huK, ↓reduceIte]
      rw [hm1, Nat.mul_add_div (Nat.succ_pos K)]
      simp
    · simp only [hvK, huK, ↓reduceIte]
      rw [hm1, Nat.mul_add_mod]
      simp

/-- First `m` row-major 2-bit entry encodings of a `(K + 1) × (K + 1)` `{0, 1, 2}`-matrix `A`. -/
private def matRowMajorBits (K : ℕ) (A : Fin (K + 1) → Fin (K + 1) → Fin 3) (m : ℕ) :
    List Bool :=
  (List.range m).flatMap fun idx =>
    matEntryBits <| if hu : idx / (K + 1) < K + 1 then
      if hv : idx % (K + 1) < K + 1 then (A ⟨idx / (K + 1), hu⟩ ⟨idx % (K + 1), hv⟩).val else 0
    else 0

/-- Length of `matRowMajorBits K A m` is `2 * m`. -/
@[local simp]
private theorem length_matRowMajorBits (K : ℕ) (A : Fin (K + 1) → Fin (K + 1) → Fin 3) (m : ℕ) :
    (matRowMajorBits K A m).length = 2 * m := by
  rw [matRowMajorBits, List.length_flatMap]
  simp [length_matEntryBits, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- Appending the `m`-th row-major entry extends `matRowMajorBits K A m` to `m + 1`. -/
private theorem matRowMajorBits_succ {K m : ℕ} (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hu : m / (K + 1) < K + 1) (hv : m % (K + 1) < K + 1) :
    matRowMajorBits K A m ++ matEntryBits (A ⟨m / (K + 1), hu⟩ ⟨m % (K + 1), hv⟩).val =
      matRowMajorBits K A (m + 1) := by
  simp only [matRowMajorBits, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    dite_eq_left hu, dite_eq_left hv]

/-- Stream all `(K + 1) ^ 2` matrix entries (`mode 18 → 39`), appending the flat row-major entry
bits to `qBuf` and restoring `catMid` bit-for-bit. -/
private theorem reaches_streamMatrixLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w catMid pref : List Bool}
    {oracle : List Bool → Bool} {s' c B cTot qLen : ℕ}
    (st : KMPSState) (hin : st.head.inPos < w.length + 2)
    (hlenCat : catMid.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c st.params B)
    (hm : st.head.mode = 18) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot)
    (hpu : st.pow.u = 0) (hpv : st.pow.v = 0) (hqu : st.query.u = 0) (hqv : st.query.v = 0)
    (hsl : st.stream.seenLo = false)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice catMid st.comp.actOff c)).card <
      st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hpref : pref.length + 2 * (st.params.kThr + 1) ^ 2 ≤ qLen) (hB : st.Bounded B) :
    let K := st.params.kThr
    let A := ptmTreeMatFin3 M eS w s' c (catSlice catMid st.comp.actOff c) K
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow) (hin' : in' < w.length + 2),
      cat' ≤ cTot ∧
      let st39 : KMPSState :=
        { st with
          head := { st.head with
            mode := 39, inPos := in', tgtIn := in', catPos := cat', tgtCat := cat' },
          query := q', tour := tr', pow := pw',
          stream := { st.stream with bitThr := false, seenLo := false } }
      (∀ (ans : List Bool) (q0 : ℕ),
        OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
          (toOracleCfg (kmpsCfg w st hin catMid) pref ans q0)
          (toOracleCfg (kmpsCfg w st39 hin' catMid)
            (pref ++ matRowMajorBits K A ((K + 1) * (K + 1))) ans q0)) ∧ st39.Bounded B := by
  intro K A
  let omach := kmpsThm7Machine M eS safeReply sInit
  have hiter : ∀ m ≤ (K + 1) * (K + 1),
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
        (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧
        let stM : KMPSState :=
          { st with
            head := { st.head with
              mode := if m < (K + 1) * (K + 1) then 18 else 39, inPos := in', tgtIn := in',
              catPos := cat', tgtCat := cat' },
            pow := if m < (K + 1) * (K + 1) then { st.pow with u := m / (K + 1), v := m % (K + 1) }
              else pw',
            query := if m < (K + 1) * (K + 1) then { q' with u := m / (K + 1), v := m % (K + 1) }
              else q',
            tour := tr',
            stream := if m < (K + 1) * (K + 1) then { st.stream with seenLo := false }
              else { st.stream with bitThr := false, seenLo := false } }
        (∀ (ans : List Bool) (q0 : ℕ),
          OracleKMPSReaches omach w oracle B cTot qLen
            (toOracleCfg (kmpsCfg w st hin catMid) pref ans q0)
            (toOracleCfg (kmpsCfg w stM hin' catMid) (pref ++ matRowMajorBits K A m)
              ans q0)) ∧ stM.Bounded B := by
    intro m
    induction m with
    | zero =>
      intro _
      have hpos : 0 < (K + 1) * (K + 1) := by positivity
      have hst0 : ({ st with
          head := { st.head with
            mode := 18, inPos := st.head.inPos, tgtIn := st.head.inPos,
            catPos := st.head.catPos, tgtCat := st.head.catPos },
          pow := { st.pow with u := 0, v := 0 }, query := { st.query with u := 0, v := 0 },
          stream := { st.stream with seenLo := false } } : KMPSState) = st := by
        rcases st with ⟨⟨md, ip, ti, cp, tc⟩, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩,
          ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
        dsimp only at hm hi hc hpu hpv hqu hqv hsl
        simp only [hm, hi, hc, hpu, hpv, hqu, hqv, hsl]
      refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, st.pow, hin, hcp, ?_⟩
      simp only [hpos, ↓reduceIte, Nat.zero_div, Nat.zero_mod, hst0, matRowMajorBits,
        List.range_zero, List.flatMap_nil, List.append_nil]
      exact ⟨fun _ _ => OracleKMPSReaches.refl (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp)
        (by
          simp only [toOracleCfg]
          omega), hB⟩
    | succ m ih =>
      intro hmLe
      have hmLt : m < (K + 1) * (K + 1) := by omega
      obtain ⟨in1, cat1, q1, tr1, _, hin1, hcat1, hr1, hB1⟩ := ih hmLt.le
      simp only [hmLt, ↓reduceIte] at hr1 hB1
      let u := m / (K + 1)
      let v := m % (K + 1)
      have huLt : u < K + 1 := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hmLt)
      have hvLt : v < K + 1 := Nat.mod_lt m (Nat.succ_pos K)
      have hbufLen : (pref ++ matRowMajorBits K A m).length + 2 ≤ qLen := by
        rw [List.length_append, length_matRowMajorBits]
        nlinarith
      let stM1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 18, inPos := in1, tgtIn := in1, catPos := cat1, tgtCat := cat1 },
          pow := { st.pow with u := u, v := v }, query := { q1 with u := u, v := v },
          tour := tr1, stream := { st.stream with seenLo := false } }
      obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, hr2, hB2⟩ :=
        reaches_streamMatrixEntry (M := M) (eS := eS) (safeReply := safeReply) (sInit := sInit)
          (oracle := oracle) (qBuf := pref ++ matRowMajorBits K A m)
          (u := u) (v := v) stM1 hin1 hlenCat hp rfl rfl rfl hcat1 rfl rfl rfl rfl rfl
          (Nat.lt_succ_iff.mp huLt) (Nat.lt_succ_iff.mp hvLt) hsmall hoffB hoffC hbufLen hB1
      have hbufCat : pref ++ matRowMajorBits K A m ++
          matEntryBits (ptmTreeMatFin3 M eS w s' c (catSlice catMid stM1.comp.actOff c)
            stM1.params.kThr ⟨u, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp huLt)⟩
            ⟨v, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp hvLt)⟩).val =
          pref ++ matRowMajorBits K A (m + 1) := by
        rw [List.append_assoc]
        exact congrArg (pref ++ ·) (matRowMajorBits_succ A huLt hvLt)
      simp_rw [hbufCat] at hr2
      obtain ⟨hDoneEq, hNotDone⟩ := rowMajor_succ_div_mod hmLt
      refine ⟨in2, cat2, q2, tr2, { st.pow with u := u, v := v }, hin2, hcat2, ?_⟩
      by_cases hdone : u = K ∧ v = K
      · have hnotLt : ¬ m + 1 < (K + 1) * (K + 1) := by
          have := hDoneEq hdone
          omega
        simp only [hnotLt, ↓reduceIte]
        dsimp only [stM1] at hr2 hB2
        dsimp only [K] at hdone
        simp only [ite_eq_left hdone] at hr2 hB2
        exact ⟨fun ans q0 => (hr1 ans q0).trans (hr2 ans q0), hB2⟩
      · obtain ⟨hlt2, hdiv1, hmod1⟩ := hNotDone hdone
        simp only [hlt2, ↓reduceIte]
        dsimp only [stM1, K, u, v] at hr2 hB2
        dsimp only [K, u, v] at hdone hdiv1 hmod1
        simp only [ite_eq_right hdone, hdiv1, hmod1] at hr2 hB2
        exact ⟨fun ans q0 => (hr1 ans q0).trans (hr2 ans q0), hB2⟩
  obtain ⟨in', cat', q', tr', pw', hin', hcat', hr, hB'⟩ := hiter ((K + 1) * (K + 1)) le_rfl
  simp only [lt_irrefl, ↓reduceIte] at hr hB'
  exact ⟨in', cat', q', tr', pw', hin', hcat', hr, hB'⟩

/-- Stream the complete query `encMatWalkQuery tag K iStart A` starting from `mode 37` with
`qBuf = [tag]`, submit it at `mode 39`, and arrive at `mode 39` (`bitThr = true`) with `qBuf = []`,
`ans = [oracle (encMatWalkQuery tag K iStart A)]`, and `queriesMade = q0 + 1`. -/
private theorem reaches_streamAndSubmit {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w catMid : List Bool}
    {oracle : List Bool → Bool} {s' c B cTot qLen : ℕ}
    (st : KMPSState) (hin : st.head.inPos < w.length + 2)
    (hlenCat : catMid.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c st.params B)
    (hm : st.head.mode = 37) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot)
    (hjb : st.stream.jBit = 0) (tag : Bool)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice catMid st.comp.actOff c)).card <
      st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hqLen : matWalkQueryLen st.params.kThr ≤ qLen) (hB : st.Bounded B) :
    let K := st.params.kThr
    let A := ptmTreeMatFin3 M eS w s' c (catSlice catMid st.comp.actOff c) K
    let query := encMatWalkQuery tag K st.stream.iStart A
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow) (hin' : in' < w.length + 2),
      cat' ≤ cTot ∧
      let st39 : KMPSState :=
        { st with
          head := { st.head with
            mode := 39, inPos := in', tgtIn := in', catPos := cat', tgtCat := cat' },
          query := q', tour := tr', pow := pw',
          stream := { st.stream with jBit := K, bitThr := true, seenLo := false } }
      (∀ (ans : List Bool) (q0 : ℕ),
        OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
          (toOracleCfg (kmpsCfg w st hin catMid) [tag] ans q0)
          (toOracleCfg (kmpsCfg w st39 hin' catMid) [] [oracle query] (q0 + 1))) ∧
        st39.Bounded B := by
  intro K A query
  have hK_B : K ≤ B := by have := hp.two_kThr_le_B; omega
  have hprefLen : (tag :: List.ofFn fun j : Fin K => decide (j.val < st.stream.iStart)).length +
      2 * (K + 1) ^ 2 ≤ qLen := by
    simp only [List.length_cons, List.length_ofFn]
    dsimp only [matWalkQueryLen, K] at hqLen ⊢
    omega
  let st18 : KMPSState :=
    { st with
      head := { st.head with mode := 18 },
      pow := { st.pow with u := 0, v := 0 },
      query := { st.query with u := 0, v := 0 },
      stream := { st.stream with jBit := K, seenLo := false } }
  have hB18 : st18.Bounded B := (reaches_streamStartBits (M := M) (eS := eS)
    (safeReply := safeReply) (sInit := sInit) (catMid := catMid) (oracle := oracle) (ans := [])
    (q0 := 0) st hin hm hi hc hcp hjb tag hK_B hp.sixtyfour_le_B hqLen hB).2
  obtain ⟨in', cat', q', tr', pw', hin', hcat', hr2, hB39a⟩ :=
    reaches_streamMatrixLoop (M := M) (eS := eS) (safeReply := safeReply) (sInit := sInit)
      (pref := tag :: List.ofFn fun j : Fin K => decide (j.val < st.stream.iStart))
      (oracle := oracle) st18 hin hlenCat hp rfl hi hc hcp rfl rfl rfl rfl
      rfl hsmall hoffB hoffC hprefLen hB18
  let st39a : KMPSState :=
    { st with
      head := { st.head with
        mode := 39, inPos := in', tgtIn := in', catPos := cat', tgtCat := cat' },
      query := q', tour := tr', pow := pw',
      stream := { st.stream with jBit := K, bitThr := false, seenLo := false } }
  let st39 : KMPSState :=
    { st39a with stream := { st39a.stream with bitThr := true } }
  have hB39 : st39.Bounded B := hB39a.with_stream hB39a.stream_le.1 hB39a.stream_le.2
  have hqEq : query.length ≤ qLen := by rw [length_encMatWalkQuery]; exact hqLen
  refine ⟨in', cat', q', tr', pw', hin', hcat', fun ans q0 => ?_, hB39⟩
  have hr1 := (reaches_streamStartBits (M := M) (eS := eS) (safeReply := safeReply)
    (sInit := sInit) (catMid := catMid) (oracle := oracle) (ans := ans) (q0 := q0) st hin hm hi hc
    hcp hjb tag hK_B hp.sixtyfour_le_B hqLen hB).1
  have hstep : (kmpsThm7Machine M eS safeReply sInit).macroStep w oracle
      (toOracleCfg (kmpsCfg w st39a hin' catMid) query ans q0) =
      toOracleCfg (kmpsCfg w st39 hin' catMid) [] [oracle query] (q0 + 1) := by
    simp only [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, kmpsThm7Machine,
      isThm7OracleMode, st39a, st39, kmpsThm7OracleStep, Bool.not_false, ↓reduceIte, and_self,
      or_true, decide_true, show ¬ (39 = 36) by decide, show ¬ (39 = 37) by decide,
      show ¬ (39 = 27) by decide, show 36 ≤ 39 ∧ 39 ≤ 39 by decide]
  exact (hr1.trans (hr2 ans q0)).trans
    (OracleKMPSReaches.single hstep rfl rfl hB39a (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat')
      (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat') hqEq (Nat.zero_le _))

/-! ### 2-query general solver (`mode 36 → 51`) and parameter/query-length bounds -/

/-- Single-step helper: from aligned `mode = 36` emit `sInit.isSome` and enter `mode = 37`. -/
private theorem reaches_thm7_startTag {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w catMid ans1 : List Bool}
    {oracle : List Bool → Bool} {B cTot qLen q1 : ℕ}
    (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hm36 : st36.head.mode = 36) (hi36 : st36.head.inPos = st36.head.tgtIn)
    (hc36 : st36.head.catPos = st36.head.tgtCat) (hcp36 : st36.head.catPos ≤ cTot)
    (h64 : 64 ≤ B) (h1q : 1 ≤ qLen) (hB36 : st36.Bounded B) :
    let tag := sInit.isSome
    let st37 : KMPSState :=
      { st36 with
        head := { st36.head with mode := 37 },
        stream := { st36.stream with
          jBit := 0, passSign := tag, bitThr := false, seenLo := false } }
    OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
      (toOracleCfg (kmpsCfg w st36 hin36 catMid) [] ans1 q1)
      (toOracleCfg (kmpsCfg w st37 hin36 catMid) [tag] ans1 q1) ∧ st37.Bounded B := by
  intro tag st37
  have hstep : (kmpsThm7Machine M eS safeReply sInit).macroStep w oracle
      (toOracleCfg (kmpsCfg w st36 hin36 catMid) [] ans1 q1) =
      toOracleCfg (kmpsCfg w st37 hin36 catMid) [tag] ans1 q1 := by
    simp [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, kmpsThm7Machine,
      isThm7OracleMode, st37, tag, kmpsThm7OracleStep, hm36, hi36, hc36]
  refine ⟨OracleKMPSReaches.single hstep rfl rfl hB36 (Int.natCast_nonneg _)
    (Int.ofNat_le.mpr hcp36) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp36) (Nat.zero_le _) h1q,
    (hB36.with_head_mode ((by decide : 37 ≤ 64).trans h64)).with_stream
      hB36.stream_le.1 (Nat.zero_le _)⟩

/-- Single-step helper: from aligned `mode = 39` (`bitThr = true`, `passSign = true`) exit to
`mode = 51` with `tBit = true` and `comp.ans = ansBit`. -/
private theorem reaches_thm7_exit51_ok {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {sInit : Option (ℕ → ℕ)} {w catMid : List Bool}
    {oracle : List Bool → Bool} {B cTot qLen q1 : ℕ} {ansBit : Bool}
    (st39 : KMPSState) (hin : st39.head.inPos < w.length + 2)
    (hm : st39.head.mode = 39) (hi : st39.head.inPos = st39.head.tgtIn)
    (hc : st39.head.catPos = st39.head.tgtCat) (hcp : st39.head.catPos ≤ cTot)
    (hbt : st39.stream.bitThr = true) (hps : st39.stream.passSign = true)
    (h64 : 64 ≤ B) (hB39 : st39.Bounded B) :
    let st51 : KMPSState :=
      { st39 with
        head := { st39.head with mode := 51 },
        comp := { st39.comp with ans := ansBit },
        stream := { st39.stream with tBit := true } }
    OracleKMPSReaches (kmpsThm7Machine M eS safeReply sInit) w oracle B cTot qLen
      (toOracleCfg (kmpsCfg w st39 hin catMid) [] [ansBit] q1)
      (toOracleCfg (kmpsCfg w st51 hin catMid) [] [ansBit] q1) ∧ st51.Bounded B := by
  intro st51
  have hstep : (kmpsThm7Machine M eS safeReply sInit).macroStep w oracle
      (toOracleCfg (kmpsCfg w st39 hin catMid) [] [ansBit] q1) =
      toOracleCfg (kmpsCfg w st51 hin catMid) [] [ansBit] q1 := by
    simp [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, kmpsThm7Machine,
      isThm7OracleMode, st51, kmpsThm7OracleStep, hm, hi, hc, hbt, hps,
      moveInputPos_stay, StepDir.toInt]
  refine ⟨OracleKMPSReaches.single hstep rfl rfl hB39 (Int.natCast_nonneg _)
    (Int.ofNat_le.mpr hcp) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcp)
    (Nat.zero_le _) (Nat.zero_le _),
    ((hB39.with_head_mode ((by decide : 51 ≤ 64).trans h64)).with_comp
      hB39.comp_le.1 hB39.comp_le.2.1 hB39.comp_le.2.2).with_stream hB39.stream_le.1
      hB39.stream_le.2⟩

/-- General 2-query small-tree solver (`mode 36 → 51`) for `kmpsThm7Machine` with `sInit = none`:
emits Query 1 (`tag = false`, escape check), then if `oracle q1 = safeReply` emits Query 2
(`tag = true`, decision check) and sets `tBit := true, ans := oracle q2`; otherwise aborts to
`mode 51` with `tBit := false`. -/
theorem reaches_thm7_twoQuery {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {safeReply : Bool} {w catMid : List Bool} {oracle : List Bool → Bool}
    {s' s c B cTot qLen : ℕ} {outBit : Bool}
    (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hlenCat : catMid.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c st36.params B)
    (hm36 : st36.head.mode = 36) (hi36 : st36.head.inPos = st36.head.tgtIn)
    (hc36 : st36.head.catPos = st36.head.tgtCat) (hcp36 : st36.head.catPos ≤ cTot)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice catMid st36.comp.actOff c)).card <
      st36.params.kThr)
    (hoffB : st36.comp.actOff + c ≤ B) (hoffC : st36.comp.actOff + c ≤ cTot)
    (hqLen : matWalkQueryLen st36.params.kThr ≤ qLen) (hB36 : st36.Bounded B)
    (hsafe_iff :
      let A := ptmTreeMatFin3 M eS w s' c (catSlice catMid st36.comp.actOff c) st36.params.kThr
      oracle (encMatWalkQuery false st36.params.kThr st36.stream.iStart A) = safeReply →
        oracle (encMatWalkQuery true st36.params.kThr st36.stream.iStart A) = outBit)
    (hfull_safe :
      let A := ptmTreeMatFin3 M eS w s' c (catSlice catMid st36.comp.actOff c) st36.params.kThr
      s' = s → oracle (encMatWalkQuery false st36.params.kThr st36.stream.iStart A) = safeReply) :
    let omach := kmpsThm7Machine M eS safeReply none
    ∃ (dq in2 cat2 : ℕ) (ans' : Bool) (tr2 : KMPSTour) (q2 : KMPSQuery) (sr2 : KMPSStream)
      (pw2 : KMPSPow) (rp2 : KMPSRip) (hin2 : in2 < w.length + 2),
      dq ≤ 2 ∧ cat2 ≤ cTot ∧ (sr2.tBit = true → ans' = outBit) ∧ (s' = s → sr2.tBit = true) ∧
      let st51 : KMPSState :=
        { st36 with
          head := { st36.head with
            mode := 51, inPos := in2, tgtIn := in2, catPos := cat2, tgtCat := cat2 },
          comp := { st36.comp with ans := ans' },
          tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
      (∀ (ans1 : List Bool) (q1 : ℕ), ∃ ans2 : List Bool,
        OracleKMPSReaches omach w oracle B cTot qLen
          (toOracleCfg (kmpsCfg w st36 hin36 catMid) [] ans1 q1)
          (toOracleCfg (kmpsCfg w st51 hin2 catMid) [] ans2 (q1 + dq))) ∧ st51.Bounded B := by
  intro omach
  let K := st36.params.kThr
  let A := ptmTreeMatFin3 M eS w s' c (catSlice catMid st36.comp.actOff c) K
  let qEsc := encMatWalkQuery false K st36.stream.iStart A
  let qDec := encMatWalkQuery true K st36.stream.iStart A
  have h1q : 1 ≤ qLen := (Nat.succ_le_succ (Nat.zero_le _)).trans
    ((succ_le_matWalkQueryLen K).trans hqLen)
  let st37a : KMPSState :=
    { st36 with
      head := { st36.head with mode := 37 },
      stream := { st36.stream with
        jBit := 0, passSign := false, bitThr := false, seenLo := false } }
  have h0 (ans1 : List Bool) (q1 : ℕ) :=
    reaches_thm7_startTag (M := M) (eS := eS) (safeReply := safeReply) (sInit := none)
      (catMid := catMid) (oracle := oracle) (ans1 := ans1) (q1 := q1) st36 hin36 hm36 hi36 hc36
      hcp36 hp.sixtyfour_le_B h1q hB36
  obtain ⟨in1, cat1, q1', tr1, pw1, hin1, hcat1, hr1, hB39a⟩ :=
    reaches_streamAndSubmit (M := M) (eS := eS) (safeReply := safeReply) (sInit := none)
      (oracle := oracle) st37a hin36 hlenCat hp rfl hi36 hc36 hcp36 rfl
      false hsmall hoffB hoffC hqLen (h0 [] 0).2
  let st39a : KMPSState :=
    { st37a with
      head := { st37a.head with
        mode := 39, inPos := in1, tgtIn := in1, catPos := cat1, tgtCat := cat1 },
      query := q1', tour := tr1, pow := pw1,
      stream := { st37a.stream with jBit := K, bitThr := true, seenLo := false } }
  by_cases hsafe : oracle qEsc = safeReply
  · let st37b : KMPSState :=
      { st39a with
        head := { st39a.head with mode := 37 },
        stream := { st39a.stream with
          jBit := 0, passSign := true, bitThr := false, seenLo := false } }
    have hB37b : st37b.Bounded B :=
      (hB39a.with_head_mode ((by decide : 37 ≤ 64).trans hp.sixtyfour_le_B)).with_stream
        hB39a.stream_le.1 (Nat.zero_le _)
    obtain ⟨in2, cat2, q2', tr2, pw2, hin2, hcat2, hr3, hB39b⟩ :=
      reaches_streamAndSubmit (M := M) (eS := eS) (safeReply := safeReply) (sInit := none)
        (oracle := oracle) st37b hin1 hlenCat hp rfl rfl rfl hcat1 rfl true hsmall hoffB hoffC
        hqLen hB37b
    let st39b : KMPSState :=
      { st37b with
        head := { st37b.head with
          mode := 39, inPos := in2, tgtIn := in2, catPos := cat2, tgtCat := cat2 },
        query := q2', tour := tr2, pow := pw2,
        stream := { st37b.stream with jBit := K, bitThr := true, seenLo := false } }
    have hexit (q1 : ℕ) := reaches_thm7_exit51_ok (M := M) (eS := eS) (safeReply := safeReply)
      (sInit := none) (catMid := catMid) (oracle := oracle) (qLen := qLen) (q1 := q1 + 1 + 1)
      (ansBit := oracle qDec) st39b hin2 rfl rfl rfl hcat2 rfl rfl hp.sixtyfour_le_B hB39b
    refine ⟨2, in2, cat2, oracle qDec, tr2, q2', { st39b.stream with tBit := true }, pw2, st36.rip,
      hin2, le_rfl, hcat2, fun _ => hsafe_iff hsafe, fun _ => rfl,
      fun ans1 q1 => ⟨[oracle qDec], ?_⟩, (hexit 0).2⟩
    have hstep39a : omach.macroStep w oracle
        (toOracleCfg (kmpsCfg w st39a hin1 catMid) [] [oracle qEsc] (q1 + 1)) =
        toOracleCfg (kmpsCfg w st37b hin1 catMid) [true] [oracle qEsc] (q1 + 1) := by
      simp [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, omach, kmpsThm7Machine,
        isThm7OracleMode, st39a, st37a, st37b, kmpsThm7OracleStep, hsafe]
    have hr2 := OracleKMPSReaches.single hstep39a rfl rfl hB39a (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr hcat1) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat1) (Nat.zero_le _) h1q
    let st51ok : KMPSState :=
      { st39b with
        head := { st39b.head with mode := 51 },
        comp := { st39b.comp with ans := oracle qDec },
        stream := { st39b.stream with tBit := true } }
    have hr4 : OracleKMPSReaches omach w oracle B cTot qLen
        (toOracleCfg (kmpsCfg w st39b hin2 catMid) [] [oracle qDec] (q1 + 1 + 1))
        (toOracleCfg (kmpsCfg w st51ok hin2 catMid) [] [oracle qDec] (q1 + 2)) := by
      simpa only [Nat.add_assoc] using (hexit q1).1
    exact (((((h0 ans1 q1).1.trans (hr1 ans1 q1)).trans hr2).trans
      (hr3 [oracle qEsc] (q1 + 1))).trans hr4)
  · let sr2 : KMPSStream := { st39a.stream with tBit := false }
    let st51 : KMPSState :=
      { st36 with
        head := { st36.head with
          mode := 51, inPos := in1, tgtIn := in1, catPos := cat1, tgtCat := cat1 },
        comp := { st36.comp with ans := false },
        tour := tr1, query := q1', stream := sr2, pow := pw1, rip := st36.rip }
    have hB51 : st51.Bounded B :=
      ((hB39a.with_head_mode ((by decide : 51 ≤ 64).trans hp.sixtyfour_le_B)).with_comp
        hB39a.comp_le.1 hB39a.comp_le.2.1 hB39a.comp_le.2.2).with_stream hB39a.stream_le.1
        hB39a.stream_le.2
    refine ⟨1, in1, cat1, false, tr1, q1', sr2, pw1, st36.rip, hin1, by decide,
      hcat1, (fun h => by cases h), (fun hsEq => absurd (hfull_safe hsEq) hsafe),
      fun ans1 q1 => ⟨[oracle qEsc], ?_⟩, hB51⟩
    have hstep39a : omach.macroStep w oracle
        (toOracleCfg (kmpsCfg w st39a hin1 catMid) [] [oracle qEsc] (q1 + 1)) =
        toOracleCfg (kmpsCfg w st51 hin1 catMid) [] [oracle qEsc] (q1 + 1) := by
      simp [CatalyticOracleStepMachine.macroStep, toOracleCfg, kmpsCfg, omach, kmpsThm7Machine,
        isThm7OracleMode, st39a, st37a, st51, sr2, kmpsThm7OracleStep, hsafe,
        moveInputPos_stay, StepDir.toInt]
    exact ((h0 ans1 q1).1.trans (hr1 ans1 q1)).trans
      (OracleKMPSReaches.single hstep39a rfl rfl hB39a
      (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat1) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr hcat1) (Nat.zero_le _) (Nat.zero_le _))

/-- Single-query small-tree solver (`mode 36 → 51`) for `kmpsThm7Machine` with `sInit = some sFn`:
streams ONLY `encMatWalkQuery true K iStart A`, submits it once (`queriesMade = 1`), and exits to
`mode = 51` with `tBit = true` and `ans = oracle qDec` for EVERY oracle (even dishonest). -/
private theorem reaches_thm7_singleQuery {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {sFn : ℕ → ℕ} {w catMid : List Bool} {oracle : List Bool → Bool}
    {s' c B cTot qLen : ℕ}
    (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hlenCat : catMid.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c st36.params B)
    (hm36 : st36.head.mode = 36) (hi36 : st36.head.inPos = st36.head.tgtIn)
    (hc36 : st36.head.catPos = st36.head.tgtCat) (hcp36 : st36.head.catPos ≤ cTot)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice catMid st36.comp.actOff c)).card <
      st36.params.kThr)
    (hoffB : st36.comp.actOff + c ≤ B) (hoffC : st36.comp.actOff + c ≤ cTot)
    (hqLen : matWalkQueryLen st36.params.kThr ≤ qLen) (hB36 : st36.Bounded B) :
    let omach := kmpsThm7Machine M eS true (some sFn)
    let K := st36.params.kThr
    let Amat := ptmTreeMatFin3 M eS w s' c (catSlice catMid st36.comp.actOff c) K
    let qDec := encMatWalkQuery true K st36.stream.iStart Amat
    ∃ (in2 cat2 : ℕ) (tr2 : KMPSTour) (q2 : KMPSQuery) (sr2 : KMPSStream)
      (pw2 : KMPSPow) (hin2 : in2 < w.length + 2),
      cat2 ≤ cTot ∧ sr2.tBit = true ∧
      let st51 : KMPSState :=
        { st36 with
          head := { st36.head with
            mode := 51, inPos := in2, tgtIn := in2, catPos := cat2, tgtCat := cat2 },
          comp := { st36.comp with ans := oracle qDec },
          tour := tr2, query := q2, stream := sr2, pow := pw2 }
      OracleKMPSReaches omach w oracle B cTot qLen
        (toOracleCfg (kmpsCfg w st36 hin36 catMid) [] [] 0)
        (toOracleCfg (kmpsCfg w st51 hin2 catMid) [] [oracle qDec] 1) ∧ st51.Bounded B := by
  intro omach K Amat qDec
  have h1q : 1 ≤ qLen := (Nat.succ_le_succ (Nat.zero_le _)).trans
    ((succ_le_matWalkQueryLen K).trans hqLen)
  obtain ⟨hr36, hB37⟩ := reaches_thm7_startTag (M := M) (eS := eS) (safeReply := true)
    (sInit := some sFn) (catMid := catMid) (oracle := oracle) (ans1 := []) (q1 := 0) st36 hin36
    hm36 hi36 hc36 hcp36 hp.sixtyfour_le_B h1q hB36
  let st37 : KMPSState :=
    { st36 with
      head := { st36.head with mode := 37 },
      stream := { st36.stream with jBit := 0, passSign := true, bitThr := false, seenLo := false } }
  obtain ⟨in2, cat2, q2, tr2, pw2, hin2, hcat2, hrSub, hB39⟩ :=
    reaches_streamAndSubmit (M := M) (eS := eS) (safeReply := true) (sInit := some sFn)
      (oracle := oracle) st37 hin36 hlenCat hp rfl hi36 hc36 hcp36 rfl true hsmall hoffB hoffC
      hqLen hB37
  let st39 : KMPSState :=
    { st37 with
      head := { st37.head with
        mode := 39, inPos := in2, tgtIn := in2, catPos := cat2, tgtCat := cat2 },
      query := q2, tour := tr2, pow := pw2,
      stream := { st37.stream with jBit := K, bitThr := true, seenLo := false } }
  obtain ⟨hr39, hB51⟩ := reaches_thm7_exit51_ok (M := M) (eS := eS) (safeReply := true)
    (sInit := some sFn) (catMid := catMid) (oracle := oracle) (q1 := 1) (ansBit := oracle qDec)
    st39 hin2 rfl rfl rfl hcat2 rfl rfl hp.sixtyfour_le_B hB39
  exact ⟨in2, cat2, tr2, q2, { st39.stream with tBit := true }, pw2, hin2, hcat2, rfl,
    (hr36.trans (hrSub [] 0)).trans hr39, hB51⟩

/-- Uniform clean-state bit-length and query-length ceilings for `kmpsThm7Machine`. -/
theorem exists_thm7_bounds (k cardS : ℕ) :
    ∃ (C_L D_q : ℕ), 1 ≤ C_L ∧
      (∀ {n s c : ℕ} {st : KMPSState}, Nat.log2 n ≤ s → c ≤ 2 ^ s →
        st.Bounded (kmpsGenCatFactor k cardS * (c + 1) + kmpsGenRegBound k cardS n s c) →
        (eKMPSState st).length ≤ C_L * (s + 1)) ∧
      (∀ {n s' s c : ℕ}, Nat.log2 n ≤ s → s' ≤ s → c ≤ 2 ^ s →
        matWalkQueryLen (kmpsGenParams k cardS n s' c 0).kThr ≤ 2 ^ (D_q * (s + 1))) := by
  obtain ⟨C, hC⟩ := kmpsGenRegBound_le_two_pow k cardS
  let D_c := kmpsGenCatFactor k cardS
  let E := max C (D_c + 2) + 1
  let D_q := 4 * kmpsGenBConst k cardS + 4
  refine ⟨256 * (E + 2), D_q, by omega, fun {n s c st} hlog hc hB => ?_,
    fun {n s' s c} hlog hs' hc => ?_⟩
  · have h1 : D_c * (c + 1) ≤ 2 ^ ((D_c + 2) * (s + 1)) := by
      have hD : D_c ≤ 2 ^ D_c := Nat.lt_two_pow_self.le
      have hc1 : c + 1 ≤ 2 ^ (s + 1) := by rw [pow_succ]; have := Nat.two_pow_pos s; omega
      calc D_c * (c + 1) ≤ 2 ^ D_c * 2 ^ (s + 1) := Nat.mul_le_mul hD hc1
        _ = 2 ^ (D_c + (s + 1)) := (pow_add ..).symm
        _ ≤ 2 ^ ((D_c + 2) * (s + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h2 : kmpsGenRegBound k cardS n s c ≤ 2 ^ (C * (s + 1)) := hC hlog le_rfl hc
    have hB_le : D_c * (c + 1) + kmpsGenRegBound k cardS n s c < 2 ^ (E * (s + 1) + 1) := by
      have hA : D_c * (c + 1) ≤ 2 ^ (max C (D_c + 2) * (s + 1)) :=
        h1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _)))
      have hB' : kmpsGenRegBound k cardS n s c ≤ 2 ^ (max C (D_c + 2) * (s + 1)) :=
        h2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
      have hstep : 2 ^ (max C (D_c + 2) * (s + 1)) * 2 ≤ 2 ^ (E * (s + 1)) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by dsimp only [E]; nlinarith)
      have hpos : 0 < 2 ^ (E * (s + 1)) := Nat.two_pow_pos _
      rw [pow_succ]
      omega
    have hsz : (D_c * (c + 1) + kmpsGenRegBound k cardS n s c).size ≤ E * (s + 1) + 1 :=
      Nat.size_le.mpr hB_le
    have hlen := length_eKMPSState_le hB
    rw [length_encNat_eq_size] at hlen
    nlinarith
  · have hb := kmpsGenParams_b_le (k := k) (cardS := cardS) (ic := 0) hlog hs' hc
    set K := (kmpsGenParams k cardS n s' c 0).kThr
    have hK_le : K ≤ 2 ^ (2 * kmpsGenBConst k cardS * (s + 1)) := by
      change 2 ^ (2 * (kmpsGenParams k cardS n s' c 0).b) ≤ _
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by decide)
    have hq_le : matWalkQueryLen K ≤ 16 * K ^ 2 := by
      dsimp only [matWalkQueryLen]
      nlinarith
    calc matWalkQueryLen K ≤ 16 * K ^ 2 := hq_le
      _ ≤ 2 ^ 4 * (2 ^ (2 * kmpsGenBConst k cardS * (s + 1))) ^ 2 :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hK_le 2)
      _ = 2 ^ (4 + 2 * kmpsGenBConst k cardS * (s + 1) * 2) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (D_q * (s + 1)) := Nat.pow_le_pow_right (by decide) (by dsimp only [D_q]; nlinarith)

/-! ### Single-query universally restoring startup and compilation (§3 remark) -/

/-- End-to-end single-query universally restoring execution of
`kmpsThm7Machine M eS true (some sFn)` from `initCfg w τ` to halting with `queriesMade = 1` and
exact restoration of `τ` for **every** oracle `oracle : List Bool → Bool`. -/
theorem reaches_thm7_singleQuery_run {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (sFn : ℕ → ℕ) {w τ : List Bool} {c qLen : ℕ} (oracle : List Bool → Bool)
    (hτ : τ.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hlog : Nat.log2 w.length ≤ c) (hsc : sFn w.length ≤ c)
    (hval : ∀ τAct : List Bool, τAct.length = c →
      ∃ T, CatalyticPTMValid M w τAct (sFn w.length) c T)
    (hqLen : matWalkQueryLen
      (kmpsGenParams k (Fintype.card State) w.length (sFn w.length) c 0).kThr ≤ qLen) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let B := cTot + kmpsGenRegBound k (Fintype.card State) w.length (sFn w.length) c
    let omach := kmpsThm7Machine M eS true (some sFn)
    ∃ (inP : Fin (w.length + 2)) (catP : ℕ) (σ : Fin c → Bool) (K : ℕ) (iStart : Fin K)
      (tStart Tm : ℕ) (hvalM : CatalyticPTMValid M w (List.ofFn σ) (sFn w.length) c Tm)
      (ans2 : List Bool),
      4 ≤ K ∧ ((ptmForest M eS w (sFn w.length) c).treeFinset σ).card < K ∧
      tStart < 2 * ((ptmForest M eS w (sFn w.length) c).treeFinset σ).card ∧
      (ptmForest M eS w (sFn w.length) c).tourNext^[tStart] ((none, σ), true) =
        (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn σ))
          (cleanInWindow_init M.toNTM w (List.ofFn σ) (sFn w.length)) (hvalM.1 []).2, true) ∧
      (ptmForest M eS w (sFn w.length) c).enterCount ((none, σ), true) tStart = iStart.val ∧
      catP ≤ cTot ∧
      OracleKMPSReaches omach w oracle B cTot qLen (omach.initCfg w τ)
        (toOracleCfg
          { state := none,
            out := some (oracle (encMatWalkQuery true K iStart.val
              (ptmTreeMatFin3 M eS w (sFn w.length) c σ K))),
            inPos := inP, catTape := catalyticTape τ, catPos := (catP : ℤ) } [] ans2 1) := by
  intro cTot B omach
  let base := kmpsThm7Base M eS (some sFn)
  have hgen := isKMPSGenLoopMachine_kmpsThm7Base M eS (some sFn)
  have hBreg : kmpsGenRegBound k (Fintype.card State) w.length (sFn w.length) c ≤ B :=
    Nat.le_add_left _ _
  have hcore := kmpsGenParams_coreOk M eS w (sFn w.length) c B hBreg
  have hcomp := kmpsGenParams_compOk M eS hlog hsc hBreg le_rfl
  have hsB : sFn w.length ≤ B := hsc.trans hcomp.derived.2.2.1
  let st2 : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with
        mode := 2, inPos := 1, tgtIn := 1, catPos := 0, tgtCat := 0 },
      params := { kmpsInitState.params with n := w.length, s := sFn w.length, c := c, pow3 := 1 },
      tour := { kmpsInitState.tour with steps := 0 } }
  obtain ⟨hrMeas, hB2⟩ := reaches_genInit_measure hgen hτ
    (kmpsGenCatFactor_recover k (Fintype.card State) c)
    hcore.n_add_two_le_B (Nat.le_add_right _ _) hsB hcore.sixtyfour_le_B
  let st40 : KMPSState :=
    { st2 with
      head := { st2.head with mode := 40 },
      params := kmpsGenParams k (Fintype.card State) w.length (sFn w.length) c
        (initCleanCode (k := k) eS w.length (sFn w.length) c M.initial),
      comp := { st2.comp with compT := 0, actOff := 0, inBrute := false },
      tour := { st2.tour with steps := 2 * sFn w.length + 1 } }
  obtain ⟨hrPar, hB40⟩ := reaches_genInit_params hgen (cat := τ) (cTot := cTot) st2 rfl rfl rfl
    rfl rfl rfl rfl rfl hBreg hB2 (by dsimp only [st2]; omega) (Nat.zero_le _)
  obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM, hrComp,
    hcont⟩ := reaches_compress_to_solve hgen.toIsKMPSCompMachine st40 τ hτ hcomp rfl rfl rfl
      hcomp.derived.1 (fun _ hj => by simp [st40] at hj) hB40
      (by dsimp only [st40, st2]; omega) (by dsimp only [st40, st2]; omega) (Nat.zero_le _)
      (Nat.zero_le _)
  obtain ⟨Tm, hvalM⟩ := hval (List.ofFn (catSlice catMid st33.comp.actOff c)) (by simp)
  rcases reaches_genLocateInit hgen st33 hlenM (hp33.symm ▸ hcore) hm33
      (hex33.trans hcomp.extraBase_le_B) (hex33.trans hcomp.extraBase_le_cTot)
      (hp33.symm ▸ hsmM) hvalM hB33 hin33 hi33 hcp33 hc33 with
    ⟨iStart, tStart, in36, cat36, tr36, hin36, hcat36, htStart, heqStart, hcntStart, hrLoc,
      hB36⟩ | ⟨hne, _⟩
  · let st36 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 36, inPos := in36, tgtIn := in36, catPos := cat36, tgtCat := cat36 },
        tour := tr36, stream := { st33.stream with iStart := iStart.val, tBit := true } }
    have hqLe : matWalkQueryLen st36.params.kThr ≤ qLen := by
      have hk : st36.params.kThr =
          (kmpsGenParams k (Fintype.card State) w.length (sFn w.length) c 0).kThr := by
        dsimp only [st36]; rw [hp33]; rfl
      rw [hk]; exact hqLen
    obtain ⟨in2, cat2, tr2, q2, sr51, pw2, hin2, hcat2, htBit51, hrSol, hB51⟩ :=
      reaches_thm7_singleQuery (M := M) (eS := eS) (sFn := sFn) (oracle := oracle) st36 hin36
        hlenM (hp33.symm ▸ hcore) rfl rfl rfl hcat36 (hp33.symm ▸ hsmM)
        (hex33.trans hcomp.extraBase_le_B) (hex33.trans hcomp.extraBase_le_cTot) hqLe hB36
    let qDec := encMatWalkQuery true st36.params.kThr iStart.val
      (ptmTreeMatFin3 M eS w (sFn w.length) c (catSlice catMid st36.comp.actOff c)
        st36.params.kThr)
    obtain ⟨in54, cat54, br54, tr54, bs54, hin54, hcat54, hrUnw, hB54⟩ :=
      hcont in2 cat2 (oracle qDec) tr2 q2 sr51 pw2 st33.rip hin2 hcat2 hB51
    let st54 : KMPSState :=
      { st40 with
        head := { st40.head with
          mode := 54, inPos := in54, tgtIn := in54, catPos := cat54, tgtCat := cat54 },
        comp := { st40.comp with brIdx := br54, ans := oracle qDec },
        tour := tr54, bits := bs54, query := q2, stream := sr51, pow := pw2, rip := st33.rip }
    let cfgHalt : CatalyticStepCfg KMPSState w :=
      { state := none, out := some (oracle qDec), inPos := ⟨in54, hin54⟩,
        catTape := catalyticTape τ, catPos := (cat54 : ℤ) }
    have hstepHalt : base.macroStep w (kmpsCfg w st54 hin54 τ) = cfgHalt := by
      simp only [CatalyticStepMachine.macroStep, kmpsCfg]
      rw [hgen.comp54_zero_eq _ rfl rfl rfl rfl]
      simp [kmpsGenStepComp, st54, st40, htBit51, cfgHalt]
    have hrHalt : KMPSGenReaches base w B cTot (kmpsCfg w st54 hin54 τ) cfgHalt :=
      KMPSGenReaches.single hstepHalt rfl rfl hB54 (Int.natCast_nonneg _)
        (Int.ofNat_le.mpr hcat54) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat54)
    have hrAll := ((OracleKMPSReaches.ofGen (Nat.zero_le qLen)
      (((hrMeas.trans hrPar).trans hrComp).trans hrLoc)).trans hrSol).trans
      (OracleKMPSReaches.ofGen (Nat.zero_le qLen) (hrUnw.trans hrHalt))
    exact ⟨⟨in54, hin54⟩, cat54, catSlice catMid st33.comp.actOff c, st33.params.kThr, iStart,
      tStart, Tm, hvalM, [oracle qDec], hp33.symm ▸ hcore.kThr_ge, hp33.symm ▸ hsmM, htStart,
      heqStart, hcntStart, hcat54, hrAll⟩
  · exact absurd rfl hne

end Cslib.Complexity.CatalyticStep
