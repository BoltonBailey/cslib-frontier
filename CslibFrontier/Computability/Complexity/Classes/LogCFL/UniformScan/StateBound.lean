/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs

/-!
# Uniform Reachable-State Bounds for `UniformScan`

Establishes the uniform polynomial-magnitude invariant `StateBound` on every reachable
configuration `(st, stk)` of `scanMachine` starting from `initScanState` (including all
non-surviving branches), pairing field bounds with the pushdown stack-potential invariant
`dfsStackInv`.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.encodeGateStack`: bit-stack encoding of pending right-child
  gates during DFS.
* `Cslib.Complexity.LogCFL.UniformScan.dfsStackInv`: phase-indexed stack-potential invariant
  bounding `dfsW + dfsPotential * maxGateW ≤ maxDfsW`.
* `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.isOrCheck`,
  `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.inCand`,
  `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.inScan`,
  `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.isDfsOrQ`: phase classifiers used to state
  phase-conditional index bounds in `StateBound`.
* `Cslib.Complexity.LogCFL.UniformScan.StateBound`: uniform polynomial-magnitude invariant on all
  registers and the pushdown stack.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.reachable_stateBound`: every configuration reachable from
  `(initScanState, [])` satisfies `StateBound`.

## Implementation notes

Step preservation (`stateBound_step`) dispatches through reusable frame-preservation constructors
(`StateBound.toHalt`, `toOuter`, `stepOuterSkip`, `stepOuterAdd`, `enterScan`, `nextScanCand`,
`stepDfs`) and splits the DFS cases into three focused phase-group lemmas (`dfsCore`, `dfsPushPop`,
`dfsOr`).

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA

section StateBoundDefs

attribute [local instance low] Classical.propDecidable

/-- Encode a list of pending right-child gates on the pushdown stack. -/
@[expose] def encodeGateStack {N : ℕ} : List (Fin N) → List BitStackSym
  | [] => []
  | r :: gs => pushEncodedNat r.val (encodeGateStack gs)

/-- Phase classifier for `orCheck1`/`orCheck2` (where `seenCount` may be `candU + 1`). -/
@[expose] def ScanPhase.isOrCheck : ScanPhase → Bool
  | .orCheck1 | .orCheck2 => true
  | _ => false

/-- Phase classifier for phases with an active scan candidate `candU < gatesW`. -/
@[expose] def ScanPhase.inCand : ScanPhase → Bool
  | .scanBranch | .orCheck1 | .orCheck2 | .dfsStep | .dfsPushDelim | .dfsPushBit
  | .dfsPopBit | .dfsPopDone | .dfsGuessOr | .dfsOrQ1 | .dfsOrQ2 => true
  | _ => false

/-- Phase classifier for all scan and DFS phases (where `outerGate < gatesW`). -/
@[expose] def ScanPhase.inScan : ScanPhase → Bool
  | .initSeed | .outerLoop | .haltReject | .haltDone => false
  | _ => true

/-- Phase classifier for DFS OR-child query phases (`dfsOrQ1`/`dfsOrQ2`). -/
@[expose] def ScanPhase.isDfsOrQ : ScanPhase → Bool
  | .dfsOrQ1 | .dfsOrQ2 => true
  | _ => false

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-- Stack-potential invariant for DFS phases (and `stk = []` outside DFS). -/
@[expose] def dfsStackInv (st : ScanState) (stk : List BitStackSym) : Prop :=
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  match st.phase with
  | .dfsStep | .dfsGuessOr | .dfsOrQ1 | .dfsOrQ2 =>
      ∃ (cur : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
        st.dfs.dfsCur = cur.val ∧ stk = encodeGateStack gs ∧
        st.dfs.dfsW + C.dfsPotential cur gs * W ≤ D
  | .dfsPushDelim | .dfsPushBit =>
      ∃ (cur r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
        st.dfs.dfsCur = cur.val ∧ st.dfs.pushVal ≤ r.val ∧
        (bitsOfNat st.dfs.pushVal).map some ++ stk =
          pushEncodedNat r.val (encodeGateStack gs) ∧
        st.dfs.dfsW + C.dfsPotential cur (r :: gs) * W ≤ D
  | .dfsPopBit =>
      ∃ (r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w)))
        (bs : List Bool),
        stk = bs.map some ++ (none :: encodeGateStack gs) ∧
        bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc = r.val ∧
        st.dfs.dfsW + C.dfsPotential r gs * W ≤ D
  | .dfsPopDone =>
      ∃ (r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
        st.dfs.dfsCur = r.val ∧ stk = encodeGateStack gs ∧
        st.dfs.dfsW + C.dfsPotential r gs * W ≤ D
  | .haltReject | .haltDone => True
  | _ => stk = []

/-- Uniform polynomial field bounds preserved by every reachable step (including non-surviving
branches). -/
structure StateBound (st : ScanState) (stk : List BitStackSym) : Prop where
  /-- Fixed machine configuration equals `cfgW`. -/
  cfg_eq : st.cfg = cfgW M cSpace At Dt w
  /-- Current Justesen seed fits in `seedLenW` bits. -/
  seed_lt : st.outer.seed < 2 ^ seedLenW M cSpace At Dt w
  /-- Current AND-layer index is at most `roundsW + 1`. -/
  layerM_le : st.outer.layerM ≤ roundsW At Dt w + 1
  /-- Outer sweep mode is `0` (tie check) or `1` (next-layer summary). -/
  outerMode_le : st.outer.outerMode ≤ 1
  /-- Outer sweep gate cursor is at most `gatesW`. -/
  outerGate_le : st.outer.outerGate ≤ gatesW M cSpace At Dt w
  /-- Current-layer satisfied AND-gate count is at most `gatesW`. -/
  curCount_le : st.outer.curCount ≤ gatesW M cSpace At Dt w
  /-- Next-layer satisfied AND-gate count is bounded by `outerGate`. -/
  nextCount_le : st.outer.nextCount ≤ st.outer.outerGate
  /-- Current-layer weight sum is bounded by `3 * gatesW * maxDfsW`. -/
  curSum_le : st.outer.curSum ≤ 3 * gatesW M cSpace At Dt w * maxDfsW M cSpace At Dt w
  /-- Next-layer weight sum is bounded by `outerGate * (3 * maxDfsW)`. -/
  nextSum_le : st.outer.nextSum ≤ st.outer.outerGate * (3 * maxDfsW M cSpace At Dt w)
  /-- Saved left-child minimum weight is at most `maxDfsW`. -/
  andLeftW_le : st.outer.andLeftW ≤ maxDfsW M cSpace At Dt w
  /-- Target OR-gate index is at most `gatesW`. -/
  targetOr_le : st.scan.targetOr ≤ gatesW M cSpace At Dt w
  /-- Scan return dispatch slot is in `{0, 1, 2, 3}`. -/
  scanSlot_le : st.scan.scanSlot ≤ 3
  /-- Candidate scan gate cursor is at most `gatesW`. -/
  candU_le : st.scan.candU ≤ gatesW M cSpace At Dt w
  /-- Seen candidate count during OR scan is at most `gatesW`. -/
  seenCount_le : st.scan.seenCount ≤ gatesW M cSpace At Dt w
  /-- Seen candidate weight sum during OR scan is at most `gatesW * maxDfsW`. -/
  seenSum_le : st.scan.seenSum ≤ gatesW M cSpace At Dt w * maxDfsW M cSpace At Dt w
  /-- Best OR-child minimum weight found so far is at most `maxDfsW`. -/
  gMinW_le : st.scan.gMinW ≤ maxDfsW M cSpace At Dt w
  /-- Current DFS gate index is at most `gatesW`. -/
  dfsCur_le : st.dfs.dfsCur ≤ gatesW M cSpace At Dt w
  /-- Accumulated DFS proof-tree weight is at most `maxDfsW`. -/
  dfsW_le : st.dfs.dfsW ≤ maxDfsW M cSpace At Dt w
  /-- Remaining right-child value being pushed onto the bit stack is at most `gatesW`. -/
  pushVal_le : st.dfs.pushVal ≤ gatesW M cSpace At Dt w
  /-- Bit-accumulator for popping a gate index from the bit stack is at most `gatesW`. -/
  popAcc_le : st.dfs.popAcc ≤ gatesW M cSpace At Dt w
  /-- Remaining bits to guess for an OR child are at most `gateBits`. -/
  guessRem_le : st.dfs.guessRem ≤ (cfgW M cSpace At Dt w).gateBits
  /-- Partially guessed OR-child index fits in `gateBits - guessRem` bits. -/
  guessVal_lt : st.dfs.guessVal < 2 ^ ((cfgW M cSpace At Dt w).gateBits - st.dfs.guessRem)
  /-- Phase-indexed pushdown stack-potential invariant. -/
  stack_inv : dfsStackInv M cSpace At Dt w st stk
  /-- When `outerMode = 1`, `layerM < roundsW + 1` so advancing to `layerM + 1` stays in range. -/
  mode1_layer : st.outer.outerMode = 1 → st.outer.layerM < roundsW At Dt w + 1
  /-- `seenCount` is bounded by `candU` (or `candU + 1` during `orCheck1`/`orCheck2`). -/
  seenCount_cand : st.scan.seenCount ≤ st.scan.candU + st.phase.isOrCheck.toNat
  /-- `seenSum` is bounded by `(candU + isOrCheck) * maxDfsW`. -/
  seenSum_cand :
    st.scan.seenSum ≤ (st.scan.candU + st.phase.isOrCheck.toNat) * maxDfsW M cSpace At Dt w
  /-- In candidate-active scan/DFS phases, `candU < gatesW`. -/
  orCheck_candLt : st.phase.inCand = true → st.scan.candU < gatesW M cSpace At Dt w
  /-- In all scan, `scanReturn`, and DFS phases, `outerGate < gatesW`. -/
  inScan_gateLt : st.phase.inScan = true → st.outer.outerGate < gatesW M cSpace At Dt w
  /-- In `dfsOrQ1`/`dfsOrQ2`, `guessVal < gatesW`. -/
  orQ_guessLt : st.phase.isDfsOrQ = true → st.dfs.guessVal < gatesW M cSpace At Dt w
  /-- In `dfsOrQ2`, `qBit1` caches the first input-query bit for `dfsCur`. -/
  dfsOrQ2_qBit1 : st.phase = .dfsOrQ2 →
    st.dfs.qBit1 = w.getD (orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) st.dfs.dfsCur) false

/-! ### `StateBound` frame-preservation constructors and step preservation -/

/-- Opaque wrapper around `StateBound` on `(st', applySafeStackOp (scanStackOp st') stk)` so
phase-transition rewriting evaluates `stepState` once instead of twice. -/
private def StateBoundNext (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (w : List Bool)
    (st' : ScanState) (stk : List BitStackSym) : Prop :=
  StateBound M cSpace At Dt w st' (applySafeStackOp (scanStackOp st') stk)

section StateBoundProofs

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {targetAccept : Bool} {w : List Bool}

private theorem stateBound_init :
    StateBound M cSpace At Dt w (initScanState M cSpace At Dt w) [] :=
  ⟨rfl, Nat.two_pow_pos _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.two_pow_pos _, rfl, nofun, Nat.zero_le _,
    Nat.zero_le _, nofun, nofun, nofun, nofun⟩

private lemma StateBound.seen_notOC {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false := by rfl) :
    st.scan.seenCount ≤ st.scan.candU ∧
    st.scan.seenSum ≤ st.scan.candU * maxDfsW M cSpace At Dt w :=
  ⟨by simpa only [hph, Bool.toNat_false, add_zero] using hb.seenCount_cand,
   by simpa only [hph, Bool.toNat_false, add_zero] using hb.seenSum_cand⟩

private lemma StateBound.toHalt {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) {ph : ScanPhase} (res : Bool := st.resultAccept)
    (hph : st.phase.isOrCheck = false := by rfl)
    (hph' : ph = .haltReject ∨ ph = .haltDone := by first | exact Or.inl rfl | exact Or.inr rfl) :
    StateBoundNext M cSpace At Dt w { st with phase := ph, resultAccept := res } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      stack_inv := trivial, seenCount_cand := hsc, seenSum_cand := hss
      orCheck_candLt := nofun, inScan_gateLt := nofun, orQ_guessLt := nofun
      dfsOrQ2_qBit1 := nofun }

private lemma StateBound.toOuter {st : ScanState} (hb : StateBound M cSpace At Dt w st [])
    {ph : ScanPhase} {o' : OuterState} (hph : st.phase.isOrCheck = false := by rfl)
    (hph' : ph = .outerLoop ∨ ph = .initSeed := by first | exact Or.inl rfl | exact Or.inr rfl)
    (hsd : o'.seed < 2 ^ seedLenW M cSpace At Dt w := by exact hb.seed_lt)
    (hlm : o'.layerM ≤ roundsW At Dt w + 1 := by first | exact hb.layerM_le | exact Nat.zero_le _)
    (hmd : o'.outerMode ≤ 1 := by
      first | exact hb.outerMode_le | exact Nat.zero_le _ | exact le_rfl)
    (hog : o'.outerGate ≤ gatesW M cSpace At Dt w := by
      first | exact hb.outerGate_le | exact Nat.zero_le _)
    (hcc : o'.curCount ≤ gatesW M cSpace At Dt w := by exact hb.curCount_le)
    (hnc : o'.nextCount ≤ o'.outerGate := by first | exact hb.nextCount_le | exact Nat.zero_le _)
    (hcs : o'.curSum ≤ 3 * gatesW M cSpace At Dt w * maxDfsW M cSpace At Dt w := by
      exact hb.curSum_le)
    (hns : o'.nextSum ≤ o'.outerGate * (3 * maxDfsW M cSpace At Dt w) := by
      first | exact hb.nextSum_le | exact Nat.zero_le _)
    (halw : o'.andLeftW ≤ maxDfsW M cSpace At Dt w := by
      first | exact hb.andLeftW_le | exact Nat.zero_le _)
    (hm1 : o'.outerMode = 1 → o'.layerM < roundsW At Dt w + 1 := by
      first | exact hb.mode1_layer | exact nofun) :
    StateBoundNext M cSpace At Dt w { st with phase := ph, outer := o' } [] := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      seed_lt := hsd, layerM_le := hlm, outerMode_le := hmd, outerGate_le := hog,
      curCount_le := hcc, nextCount_le := hnc, curSum_le := hcs, nextSum_le := hns,
      andLeftW_le := halw, stack_inv := rfl, mode1_layer := hm1,
      seenCount_cand := hsc, seenSum_cand := hss, orCheck_candLt := nofun,
      inScan_gateLt := nofun, orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.stepOuterSkip {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hph : st.phase.isOrCheck = false := by rfl) :
    StateBoundNext M cSpace At Dt w
      { st with
        phase := .outerLoop
        outer := { st.outer with outerGate := st.outer.outerGate + 1 } } [] :=
  hb.toOuter hph (hog := hOG) (hnc := hb.nextCount_le.trans (Nat.le_succ _))
    (hns := hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

private lemma StateBound.stepOuterAdd {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    {delta : ℕ} (hd : delta ≤ 3 * maxDfsW M cSpace At Dt w)
    (hph : st.phase.isOrCheck = false := by rfl) :
    StateBoundNext M cSpace At Dt w
      { st with
        phase := .outerLoop
        outer := { st.outer with
          nextCount := st.outer.nextCount + 1, nextSum := st.outer.nextSum + delta,
          outerGate := st.outer.outerGate + 1 } } [] :=
  hb.toOuter hph (hog := hOG) (hnc := Nat.succ_le_succ hb.nextCount_le)
    (hns := by nlinarith [hb.nextSum_le])

private lemma StateBound.enterScan {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    {alw tgt slot : ℕ} (htgt : tgt ≤ gatesW M cSpace At Dt w)
    (halw : alw ≤ maxDfsW M cSpace At Dt w := by exact hb.andLeftW_le)
    (hslot : slot ≤ 3 := by decide) :
    StateBoundNext M cSpace At Dt w
      { st with
        phase := .scanGate, outer := { st.outer with andLeftW := alw }
        scan := ⟨tgt, slot, 0, 0, 0, false, 0, false⟩ } [] :=
  { hb with
    andLeftW_le := halw, targetOr_le := htgt, scanSlot_le := hslot
    candU_le := Nat.zero_le _, seenCount_le := Nat.zero_le _, seenSum_le := Nat.zero_le _
    gMinW_le := Nat.zero_le _, stack_inv := rfl, seenCount_cand := Nat.zero_le _
    seenSum_cand := Nat.zero_le _, orCheck_candLt := nofun, inScan_gateLt := fun _ => hOG
    orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.nextScanCand {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hU : st.scan.candU < gatesW M cSpace At Dt w) {gf gt : Bool} {gmw : ℕ}
    (hsc : st.scan.seenCount ≤ st.scan.candU + 1)
    (hss : st.scan.seenSum ≤ (st.scan.candU + 1) * maxDfsW M cSpace At Dt w)
    (hgmw : gmw ≤ maxDfsW M cSpace At Dt w := by exact hb.gMinW_le) :
    StateBoundNext M cSpace At Dt w
      { st with
        phase := .scanGate
        scan := { st.scan with
          candU := st.scan.candU + 1, gFound := gf, gMinW := gmw, gTie := gt } } [] :=
  { hb with
    candU_le := hU, gMinW_le := hgmw, stack_inv := rfl
    seenCount_cand := hsc, seenSum_cand := hss, orCheck_candLt := nofun
    inScan_gateLt := fun _ => hOG, orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.skipScanCand {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hU : st.scan.candU < gatesW M cSpace At Dt w) (hph : st.phase.isOrCheck = false := by rfl) :
    StateBoundNext M cSpace At Dt w
      { st with phase := .scanGate, scan := { st.scan with candU := st.scan.candU + 1 } } [] :=
  hb.nextScanCand hOG hU ((hb.seen_notOC hph).1.trans (Nat.le_succ _))
    ((hb.seen_notOC hph).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

private lemma StateBound.stepDfs {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hU : st.scan.candU < gatesW M cSpace At Dt w) {ph' : ScanPhase} {d' : DfsState}
    (hph : st.phase.isOrCheck = false := by rfl) (hOC' : ph'.isOrCheck = false := by rfl)
    (hcur : d'.dfsCur ≤ gatesW M cSpace At Dt w := by exact hb.dfsCur_le)
    (hw : d'.dfsW ≤ maxDfsW M cSpace At Dt w := by exact hb.dfsW_le)
    (hpv : d'.pushVal ≤ gatesW M cSpace At Dt w := by exact hb.pushVal_le)
    (hpa : d'.popAcc ≤ gatesW M cSpace At Dt w := by exact hb.popAcc_le)
    (hgr : d'.guessRem ≤ (cfgW M cSpace At Dt w).gateBits := by exact hb.guessRem_le)
    (hgv : d'.guessVal < 2 ^ ((cfgW M cSpace At Dt w).gateBits - d'.guessRem) := by
      exact hb.guessVal_lt)
    (hOrQ : ph'.isDfsOrQ = true → d'.guessVal < gatesW M cSpace At Dt w := by
      intro h
      cases h)
    (hQ2 : ph' = .dfsOrQ2 → d'.qBit1 = w.getD (orChildQuery1 (k := k) (StackSym := StackSym)
      (State' := Option State) (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
      d'.dfsCur) false := by
      intro h
      cases h)
    (hstk : dfsStackInv M cSpace At Dt w { st with phase := ph', dfs := d' }
      (applySafeStackOp (scanStackOp { st with phase := ph', dfs := d' }) stk)) :
    StateBoundNext M cSpace At Dt w { st with phase := ph', dfs := d' } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  exact { hb with
    dfsCur_le := hcur, dfsW_le := hw, pushVal_le := hpv, popAcc_le := hpa
    guessRem_le := hgr, guessVal_lt := hgv, stack_inv := hstk
    seenCount_cand := by simpa only [hOC', Bool.toNat_false, add_zero] using hsc
    seenSum_cand := by simpa only [hOC', Bool.toNat_false, add_zero] using hss
    orCheck_candLt := fun _ => hU, inScan_gateLt := fun _ => hOG
    orQ_guessLt := hOrQ, dfsOrQ2_qBit1 := hQ2 }

private lemma dfsPotential_lt_of_layer_lt {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    {c cur : Fin N} {gs : List (Fin N)} (h : C.layer c < C.layer cur) :
    C.dfsPotential c gs + 1 ≤ C.dfsPotential cur gs := by
  have := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.succ_lt_succ h)
  have := Nat.one_le_two_pow (n := C.layer c + 1)
  simp only [LayeredSemiUnboundedCircuit.dfsPotential]
  omega

private lemma dfsW_add_potential_le {d w0 P' P W D : ℕ}
    (hpot : d + P * W ≤ D) (hdec : P' + 1 ≤ P) (hw : w0 < W) :
    (d + w0) + P' * W ≤ D := by
  nlinarith [Nat.mul_le_mul_right W hdec]

private theorem stateBound_step_dfsCore {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase = .dfsStep) :
    StateBoundNext M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b) stk := by
  rcases st with ⟨_, _, res, outer, scan, dfs⟩
  rcases hb.cfg_eq, hph with ⟨rfl, rfl⟩
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  obtain ⟨cur, gs, hcurEq, rfl, hpot⟩ := hb.stack_inv
  dsimp only at hcurEq hpot
  have ⟨hOGlt, hUlt⟩ := And.intro (hb.inScan_gateLt rfl) (hb.orCheck_candLt rfl)
  have hgk := gateKind_circuitW M cSpace At Dt w cur
  change match C.kind cur with | _ => _ at hgk
  dsimp only [scanMachine_stepState, scanNextPhase, cfgW, scanStartConfig]
  rw [hcurEq]
  match hk : C.kind cur with
  | .leaf false => exact (hk ▸ hgk).elim
  | .leaf true =>
    rw [hk] at hgk
    rw [hgk]
    simp only [↓reduceIte]
    cases gs with
    | nil =>
      obtain ⟨hSC, hSS⟩ := hb.seen_notOC
      dsimp only [encodeGateStack, List.head?_nil] at hSC hSS hUlt ⊢
      have hsum : scan.seenSum + dfs.dfsW ≤ (scan.candU + 1) * D := by
        nlinarith [show dfs.dfsW ≤ D from hb.dfsW_le, show scan.seenSum ≤ scan.candU * D from hSS]
      unfold StateBoundNext
      exact { hb with
        seenCount_le := Nat.succ_le_of_lt (hSC.trans_lt hUlt),
        seenSum_le := hsum.trans (Nat.mul_le_mul_right D hUlt), stack_inv := rfl,
        seenCount_cand := Nat.succ_le_succ hSC, seenSum_cand := hsum,
        orCheck_candLt := fun _ => hUlt, inScan_gateLt := fun _ => hOGlt,
        orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
    | cons r tail =>
      have hpotR : dfs.dfsW + C.dfsPotential r tail * W ≤ D :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right W (by
          simp only [C, LayeredSemiUnboundedCircuit.dfsPotential, List.map_cons, List.sum_cons]
          omega)) _).trans hpot
      cases hbits : bitsOfNat r.val with
      | nil =>
        have hr0 := eq_zero_of_bitsOfNat_eq_nil hbits
        simp only [encodeGateStack, hr0, pushEncodedNat_zero, List.head?_cons] at hb ⊢
        exact hb.stepDfs hOGlt hUlt (hcur := Nat.zero_le _)
          (hstk := ⟨r, tail, hr0.symm, rfl, hpotR⟩)
      | cons bit bs =>
        have hfold := foldl_of_bitsOfNat_eq_cons hbits
        simp only [encodeGateStack, pushEncodedNat, hbits, List.map_cons, List.cons_append,
          List.head?_cons] at hb ⊢
        exact hb.stepDfs hOGlt hUlt (hcur := cur.isLt.le)
          (hpa := ((le_foldl_bitsOfNat bs bit.toNat).trans_eq hfold).trans r.isLt.le)
          (hstk := ⟨r, tail, bs, rfl, hfold, hpotR⟩)
  | .and (.unary c) =>
    rw [hk] at hgk
    have hlay := C.layer_andUnary hk
    have hpotNew := dfsW_add_potential_le (P' := C.dfsPotential c gs) hpot
      (dfsPotential_lt_of_layer_lt (by omega))
      (evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt cur)
    rw [hgk.1, hgk.2]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact hb.stepDfs hOGlt hUlt (hcur := c.isLt.le) (hw := le_trans (Nat.le_add_right _ _) hpotNew)
      (hstk := ⟨c, gs, rfl, rfl, hpotNew⟩)
  | .and (.binary l r) =>
    rw [hk] at hgk
    have hpotNew := dfsW_add_potential_le (P' := C.dfsPotential l (r :: gs)) hpot (by
      have hlr := C.layer_andBinary hk
      have h1 : 1 ≤ 2 ^ C.layer cur := Nat.one_le_two_pow
      simp only [C, LayeredSemiUnboundedCircuit.dfsPotential, List.map_cons,
        List.sum_cons] at hlr h1 ⊢
      rw [hlr.1, hlr.2, pow_succ, mul_two]
      omega) (evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt cur)
    rw [hgk.1, hgk.2.1, hgk.2.2]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact hb.stepDfs hOGlt hUlt (hcur := l.isLt.le) (hw := le_trans (Nat.le_add_right _ _) hpotNew)
      (hpv := r.isLt.le) (hstk := ⟨l, r, gs, rfl, le_rfl, rfl, hpotNew⟩)
  | .or =>
    rw [hk] at hgk
    rw [hgk]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact hb.stepDfs hOGlt hUlt (hcur := cur.isLt.le) (hgr := le_rfl) (hgv := Nat.two_pow_pos _)
      (hstk := ⟨cur, gs, rfl, rfl, hpot⟩)

private theorem stateBound_step_dfsPushPop {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit ∨
      st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone) :
    StateBoundNext M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b) stk := by
  rcases st with ⟨_, phase, res, outer, scan, dfs⟩
  dsimp only at hph
  have hOGlt := hb.inScan_gateLt (by rcases hph with rfl | rfl | rfl | rfl <;> rfl)
  have hUlt := hb.orCheck_candLt (by rcases hph with rfl | rfl | rfl | rfl <;> rfl)
  match phase, hph with
  | .dfsPushDelim, _ | .dfsPushBit, _ =>
    dsimp only [scanMachine_stepState, scanNextPhase]
    obtain ⟨cur, r, gs, hcurEq, hpvLe, hstkEq, hpot⟩ := hb.stack_inv
    by_cases hp0 : dfs.pushVal = 0
    · simp only [hp0, ↓reduceIte]
      exact hb.stepDfs hOGlt hUlt (hstk := ⟨cur, r :: gs, hcurEq, by
        rw [hp0] at hstkEq
        exact hstkEq, hpot⟩)
    · simp only [hp0, ↓reduceIte]
      exact hb.stepDfs hOGlt hUlt (hpv := (Nat.div_le_self _ 2).trans hb.pushVal_le)
        (hstk := ⟨cur, r, gs, hcurEq, (Nat.div_le_self _ 2).trans hpvLe,
          (bitsOfNat_map_some_div_two hp0 stk).trans hstkEq, hpot⟩)
  | .dfsPopBit, _ =>
    dsimp only [scanMachine_stepState, scanNextPhase]
    obtain ⟨r, gs, bs, rfl, hfold, hpot⟩ := hb.stack_inv
    cases bs with
    | nil =>
      have hpaEq : dfs.popAcc = r.val := by simpa using hfold
      simp only [List.map_nil, List.nil_append, List.head?_cons] at hb ⊢
      exact hb.stepDfs hOGlt hUlt (hcur := hpaEq ▸ r.isLt.le) (hstk := ⟨r, gs, hpaEq, rfl, hpot⟩)
    | cons bit bs' =>
      have hfold' : bs'.foldl (fun a x => 2 * a + x.toNat) (2 * dfs.popAcc + bit.toNat) = r.val :=
        by simpa [List.foldl_cons] using hfold
      simp only [List.map_cons, List.cons_append, List.head?_cons] at hb ⊢
      exact hb.stepDfs hOGlt hUlt
        (hpa := ((le_foldl_bitsOfNat bs' _).trans_eq hfold').trans r.isLt.le)
        (hstk := ⟨r, gs, bs', rfl, hfold', hpot⟩)
  | .dfsPopDone, _ =>
    dsimp only [scanMachine_stepState, scanNextPhase]
    obtain ⟨r, gs, hcurEq, hstkEq, hpot⟩ := hb.stack_inv
    exact hb.stepDfs hOGlt hUlt (hstk := ⟨r, gs, hcurEq, hstkEq, hpot⟩)

private theorem stateBound_step_dfsOr {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    StateBoundNext M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b) stk := by
  rcases st with ⟨_, phase, res, outer, scan, dfs⟩
  rcases hb.cfg_eq with rfl
  dsimp only at hph
  let C := circuitW M cSpace At Dt w
  have hOGlt := hb.inScan_gateLt (by rcases hph with rfl | rfl | rfl <;> rfl)
  have hUlt := hb.orCheck_candLt (by rcases hph with rfl | rfl | rfl <;> rfl)
  rcases hph with rfl | rfl | rfl
  · obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.stack_inv
    dsimp only [scanMachine_stepState, scanNextPhase, cfgW, scanStartConfig]
    split_ifs with hrem hval
    · refine hb.stepDfs hOGlt hUlt (hgr := (Nat.sub_le _ 1).trans hb.guessRem_le) (hgv := ?_)
        (hstk := ⟨cur, gs, hcurEq, hstkEq, hpot⟩)
      have ⟨h1, h2⟩ : dfs.guessRem ≤ (cfgW M cSpace At Dt w).gateBits ∧
          dfs.guessVal < 2 ^ ((cfgW M cSpace At Dt w).gateBits - dfs.guessRem) :=
        ⟨hb.guessRem_le, hb.guessVal_lt⟩
      rw [show (cfgW M cSpace At Dt w).gateBits - (dfs.guessRem - 1) =
          ((cfgW M cSpace At Dt w).gateBits - dfs.guessRem) + 1 by omega, pow_succ, mul_two]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero] <;> omega
    · exact hb.stepDfs hOGlt hUlt (hOrQ := fun _ => hval) (hstk := ⟨cur, gs, hcurEq, hstkEq, hpot⟩)
    · exact hb.toHalt
  · obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.stack_inv
    dsimp only [scanMachine_stepState, scanNextPhase]
    rw [scanQuery_dfsOrQ1 cSpace rfl]
    exact hb.stepDfs hOGlt hUlt (hOrQ := fun _ => hb.orQ_guessLt rfl)
      (hQ2 := fun _ => by simp only [List.getD_eq_getElem?_getD, sN, cfgW_fields])
      (hstk := ⟨cur, gs, hcurEq, hstkEq, hpot⟩)
  · obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.stack_inv
    dsimp only at hcurEq hpot
    have hgvLt := hb.orQ_guessLt rfl
    have hq1 : dfs.qBit1 = (w[orChildQuery1 (k := k) (StackSym := StackSym)
        (State' := Option State) (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
        cur.val]?).getD false := by
      simpa only [hcurEq, List.getD_eq_getElem?_getD] using hb.dfsOrQ2_qBit1 rfl
    have hor := orChildBool_query_eq M cSpace At Dt w cur ⟨dfs.guessVal, hgvLt⟩
    dsimp only [sN] at hor hq1
    dsimp only [scanMachine_stepState, scanNextPhase]
    rw [scanQuery_dfsOrQ2 cSpace rfl]
    simp only [cfgW_fields, hcurEq, hq1, hor, decide_eq_true_eq]
    split_ifs with hch
    · have hkindOr : C.kind cur = .or := by
        let e := balancedGateEquivFin (surfW M cSpace w) (roundsW At Dt w)
        obtain ⟨bg, rfl⟩ := e.surjective cur
        obtain ⟨bc, hbc⟩ := e.surjective ⟨dfs.guessVal, hgvLt⟩
        rw [← hbc] at hch
        dsimp only [e, C, circuitW, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex,
          balancedCircuit] at hch ⊢
        rw [Equiv.symm_apply_apply] at hch ⊢
        cases bg <;> first | rfl | exact hch.elim
      have hlayOr := (circuitW M cSpace At Dt w).layer_orChild hkindOr hch
      exact hb.stepDfs hOGlt hUlt (hcur := hgvLt.le)
        (hstk := ⟨⟨dfs.guessVal, hgvLt⟩, gs, rfl, hstkEq,
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans
            (dfsPotential_lt_of_layer_lt (by omega)))) _).trans hpot⟩)
    · exact hb.toHalt

private theorem stateBound_step {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hlive : (scanMachine M cSpace targetAccept).halted st = false) :
    StateBoundNext M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b) stk := by
  rcases st with ⟨_, phase, res, outer, scan, dfs⟩
  rcases hb.cfg_eq with rfl
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hNpos : 3 ≤ gatesW M cSpace At Dt w := (Nat.le_add_left 3 _).trans (le_balancedGateCount _ _)
  have hDgeW : W ≤ D := Nat.le_mul_of_pos_left W (Nat.two_pow_pos _)
  cases phase with
  | haltReject | haltDone => cases hlive
  | initSeed =>
    obtain rfl : stk = [] := hb.stack_inv
    have hwt1 := evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt ⟨1, by omega⟩
    dsimp only [scanMachine_stepState, scanNextPhase]
    exact hb.toOuter (hcc := show 1 ≤ gatesW M cSpace At Dt w by omega)
      (hcs := (hwt1.le.trans hDgeW).trans (Nat.le_mul_of_pos_left D (by omega)))
  | outerLoop =>
    obtain rfl : stk = [] := hb.stack_inv
    dsimp only [scanMachine_stepState, scanNextPhase, cfgW, scanStartConfig]
    split_ifs with hM0 hOG1 hL1 hMLt hOG2 hL2 hT1 hT2 <;>
      try first | exact hb.toHalt | exact hb.stepOuterSkip ‹_›
    · exact hb.enterScan hOG1 hOG1.le
    · exact hb.toOuter (hm1 := fun _ => hMLt)
    · exact hb.enterScan hOG2
        (gateChild1_circuitW_le M cSpace At Dt w ⟨outer.outerGate, hOG2⟩ (Or.inl hT1))
    · exact hb.enterScan hOG2
        (gateChild1_circuitW_le M cSpace At Dt w ⟨outer.outerGate, hOG2⟩ (Or.inr hT2))
    · exact hb.toOuter
        (hlm := hb.mode1_layer (Nat.le_antisymm hb.outerMode_le (Nat.pos_of_ne_zero hM0)))
        (hcc := hb.nextCount_le.trans hb.outerGate_le)
        (hcs := hb.nextSum_le.trans
          ((Nat.mul_le_mul_right (3 * D) hb.outerGate_le).trans_eq (by grind)))
  | scanGate =>
    obtain rfl : stk = [] := hb.stack_inv
    have hOGlt := hb.inScan_gateLt rfl
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC
    dsimp only [scanMachine_stepState, scanNextPhase, cfgW, scanStartConfig]
    split_ifs with hU hL hMatch
    · exact hb.stepDfs hOGlt hU (hstk := rfl)
    · exact hb.skipScanCand hOGlt hU
    · unfold StateBoundNext
      exact { hb with
        stack_inv := rfl, seenCount_cand := hSC, seenSum_cand := hSS
        orCheck_candLt := nofun, inScan_gateLt := fun _ => hOGlt
        orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
    · exact hb.toHalt
  | scanBranch =>
    obtain rfl : stk = [] := hb.stack_inv
    have ⟨hOGlt, hUlt⟩ := And.intro (hb.inScan_gateLt rfl) (hb.orCheck_candLt rfl)
    dsimp only [scanMachine_stepState, scanNextPhase]
    cases b with
    | false => exact hb.skipScanCand hOGlt hUlt
    | true =>
      exact hb.stepDfs hOGlt hUlt (hcur := hUlt.le) (hw := Nat.zero_le _)
        (hstk := ⟨⟨scan.candU, hUlt⟩, [], rfl, rfl, by
          have hpotLe : C.dfsPotential ⟨scan.candU, hUlt⟩ [] ≤ 2 ^ (2 * roundsW At Dt w + 5) := by
            simpa only [LayeredSemiUnboundedCircuit.dfsPotential, List.map_nil, List.sum_nil,
              add_zero] using (Nat.sub_le _ 1).trans (Nat.pow_le_pow_right Nat.zero_lt_two
                (Nat.succ_le_succ (balancedCircuitFin_layer_le ⟨scan.candU, hUlt⟩)))
          simpa only [D, W, maxDfsW, zero_add] using Nat.mul_le_mul_right W hpotLe⟩)
  | dfsStep => exact stateBound_step_dfsCore hb rfl
  | dfsPushDelim => exact stateBound_step_dfsPushPop hb (Or.inl rfl)
  | dfsPushBit => exact stateBound_step_dfsPushPop hb (Or.inr (Or.inl rfl))
  | dfsPopBit => exact stateBound_step_dfsPushPop hb (Or.inr (Or.inr (Or.inl rfl)))
  | dfsPopDone => exact stateBound_step_dfsPushPop hb (Or.inr (Or.inr (Or.inr rfl)))
  | dfsGuessOr => exact stateBound_step_dfsOr hb (Or.inl rfl)
  | dfsOrQ1 => exact stateBound_step_dfsOr hb (Or.inr (Or.inl rfl))
  | dfsOrQ2 => exact stateBound_step_dfsOr hb (Or.inr (Or.inr rfl))
  | orCheck1 =>
    obtain rfl : stk = [] := hb.stack_inv
    dsimp only [scanMachine_stepState, scanNextPhase, cfgW, scanStartConfig]
    unfold StateBoundNext
    exact { hb with
      stack_inv := rfl, orCheck_candLt := fun _ => hb.orCheck_candLt rfl
      inScan_gateLt := fun _ => hb.inScan_gateLt rfl, orQ_guessLt := nofun,
      dfsOrQ2_qBit1 := nofun }
  | orCheck2 =>
    obtain rfl : stk = [] := hb.stack_inv
    dsimp only [scanMachine_stepState, scanNextPhase, cfgW, scanStartConfig]
    refine hb.nextScanCand (hb.inScan_gateLt rfl) (hb.orCheck_candLt rfl)
      hb.seenCount_cand hb.seenSum_cand ?_
    unfold ScanOrResult.update
    grind [hb.dfsW_le, hb.gMinW_le]
  | scanReturn =>
    obtain rfl : stk = [] := hb.stack_inv
    have hOGlt := hb.inScan_gateLt rfl
    have hwtOG :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt ⟨outer.outerGate, hOGlt⟩
    dsimp only [scanMachine_stepState, scanNextPhase]
    simp only [cfgW_fields]
    split_ifs with hS0 hTie hSeedOk hTop hS1 hF1 hS2 hF2 hS3 hF3 <;>
      try first | exact hb.toHalt | exact hb.stepOuterSkip hOGlt
    · exact hb.toOuter (hsd := Nat.size_le.mp hSeedOk)
    · exact hb.toHalt (scan.gFound == targetAccept)
    · exact hb.stepOuterAdd hOGlt (by grind [hb.gMinW_le])
    · exact hb.enterScan hOGlt (gateChild2_lt_balancedGateCount _ _ _).le hb.gMinW_le
    · exact hb.stepOuterAdd hOGlt (by grind [hb.gMinW_le, hb.andLeftW_le])

end StateBoundProofs

/-- Every reachable configuration of `scanMachine` from `(initScanState, [])` satisfies
`StateBound`. -/
theorem reachable_stateBound {st : ScanState} {stk : List BitStackSym}
    (hreach : (scanMachine M cSpace targetAccept).Reachable w
      (initScanState M cSpace At Dt w) st stk) :
    StateBound M cSpace At Dt w st stk := by
  induction hreach with
  | init => exact stateBound_init
  | det _ hlive _ ih => exact stateBound_step ih hlive
  | branch _ hlive _ _ ih => exact stateBound_step ih hlive

end StateBoundDefs

end Cslib.Complexity.LogCFL.UniformScan
