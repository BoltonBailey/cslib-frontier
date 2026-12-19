/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Internal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Case 2 and Case 1 dispatch steps (`tryC2Body`, `tryC1Body`) for `WordRAMHPV.Machine`

Defines the `tryC2` (`kind = 1`) and `tryC1` (`kind = 2`) explicit-stack dispatch steps
(`tryC2Next`, `combineRet`, `tryC2Body`, `tryC1Next`, `tryC1StartCode`, `tryC1NextQ`, `tryC1Mid`,
`tryC1Verify`, `tryC1Body`), reuses `Cslib.findCode` and `ComputableInSpaceWithOutput.findCode`
for candidate cross-load code enumeration, and proves `tryC1StartCode_spec`, `tryC1StartCode_congr`,
`tryC2Body_inSpace`, and `tryC1Body_inSpace`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.WordRAM.HPV.Internal

/-! ### `tryC2` and `tryC1` dispatch definitions -/

/-- Advance `tryC2` to the next split `(j, i)` or fall back to `tryC1Start`. -/
@[expose] def tryC2Next (f : HPVFrame) (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if f.j + 1 < f.R - f.L then
    (.inl ({ f with layerActive := false, subPhase := 0, j := f.j + 1 },
      evalFrame f.L (f.L + f.j + 1) 0 (f.i + 2) f.σL), s)
  else if f.i + 1 < f.budget - 3 ∧ 2 ≤ f.budget - 2 - (f.i + 3) then
    (.inl ({ f with layerActive := false, subPhase := 0, i := f.i + 1, j := 0 },
      evalFrame f.L f.L 0 (f.i + 3) f.σL), s)
  else tryC1Start f s

/-- Combine `S₂`'s return `r2` with `midWrite` and recursively request `S₁` at `targetA`. -/
@[expose] def combineRet (f : HPVFrame) (s : ℕ × ℕ)
    (onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ))
    (rtPhase Bchild : ℕ) (r2 : HPVRet) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if !r2.ok then onFail f s
  else if r2.wrote then (.inr r2, s)
  else if f.mw.hasWrite && decide (f.targetA = f.mw.addr) then
    (.inr ⟨true, true, f.mw.val, r2.endCPU⟩, s)
  else
    (.inl ({ f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU },
      evalFrame f.L (f.L + f.j) f.targetA Bchild f.σL), s)

/-- Dispatch step for `tryC2` (`kind = 1`). -/
@[expose] def tryC2Body {B : Basis} {r : ℕ} (p : Program B r) (c : HPVFrame × Option HPVRet)
    (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let f := c.1
  let ret := c.2.getD HPVRet.fail
  let tMid := f.L + f.j
  let B1 := f.i + 2
  let B2 := f.budget - 2 - B1
  if f.subPhase = 0 then
    if !ret.ok || ret.endCPU.faulted then tryC2Next f s
    else
      let sq := stepQueryTM p ret.endCPU
      if sq.isSome then
        (.inl ({ f with
            layerActive := false, subPhase := 1, auxCPU := ret.endCPU,
            auxVal := sq.getD 0 },
          evalFrame f.L tMid (sq.getD 0) B1 f.σL), s)
      else
        let adv := stepAdvanceTMMin p (s, ret.endCPU, 0)
        if adv.1.faulted then tryC2Next f s
        else
          (.inl ({ f with layerActive := true, subPhase := 3, auxCPU := adv.1, mw := adv.2 },
            evalFrame (tMid + 1) f.R f.targetA B2 adv.1), s)
  else if f.subPhase = 1 then
    if ret.wrote then
      let adv := stepAdvanceTMMin p (s, f.auxCPU, ret.val)
      if adv.1.faulted then tryC2Next f s
      else
        (.inl ({ f with layerActive := true, subPhase := 3, auxCPU := adv.1, mw := adv.2 },
          evalFrame (tMid + 1) f.R f.targetA B2 adv.1), s)
    else
      (.inl ({ f with layerActive := false, subPhase := 2 }, oracleFrame tMid f.auxVal 0), s)
  else if f.subPhase = 2 then
    let adv := stepAdvanceTMMin p (s, f.auxCPU, ret.val)
    if adv.1.faulted then tryC2Next f s
    else
      (.inl ({ f with layerActive := true, subPhase := 3, auxCPU := adv.1, mw := adv.2 },
        evalFrame (tMid + 1) f.R f.targetA B2 adv.1), s)
  else if f.subPhase = 3 then
    combineRet f s tryC2Next 4 B1 ret
  else
    (.inr ⟨true, ret.wrote, ret.val, f.auxCPU⟩, s)

/-- Advance `tryC1` to the next split `(j, M)`, failing if exhausted. -/
@[expose] def tryC1Next (f : HPVFrame) (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if f.j + 1 < f.R - f.L then
    (.inl ({ f with layerActive := false, subPhase := 0, j := f.j + 1, code := 0, q := 0 },
      evalFrame f.L (f.L + f.j + 1) 0 (f.budget - 2 - f.i) f.σL), s)
  else if f.i + 1 < f.budget - 3 ∧ 2 ≤ f.budget - 2 - (f.i + 1) then
    (.inl ({ f with layerActive := false, subPhase := 0, i := f.i + 1, j := 0, code := 0, q := 0 },
      evalFrame f.L f.L 0 (f.budget - 2 - (f.i + 1)) f.σL), s)
  else (.inr HPVRet.fail, s)

/-- Find the next candidate cross-load `code ≥ startCode` passing `codeStrictInc` and start
verification. -/
def tryC1StartCode (f : HPVFrame) (s : ℕ × ℕ) (σMid1 : TMCPU) (mw : WriteInfo)
    (startCode : ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let tMid := f.L + f.j
  let Bchild := f.budget - 2 - f.i
  let found :=
    if f.kind = 2 then
      Cslib.findCode (fun code => codeStrictInc f.R s.2 f.i code (tMid + 1))
        startCode ((f.R * s.2) ^ f.i - startCode)
    else none
  if found.isSome then
    let code := found.getD 0
    if f.R ≤ tMid + 1 then
      (.inl ({ f with
          layerActive := true, subPhase := 6, code := code, q := 0,
          auxCPU := σMid1, mw := mw },
        evalFrame (tMid + 1) f.R f.targetA Bchild σMid1), s)
    else
      (.inl ({ f with
          layerActive := true, subPhase := 3, code := code, q := 0,
          auxCPU := σMid1, mw := mw },
        evalFrame (tMid + 1) (tMid + 1) 0 Bchild σMid1), s)
  else tryC1Next f s

/-- Advance cross-load verification query offset `q` or enter `S₂` combination. -/
@[expose] def tryC1NextQ (f : HPVFrame) (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let tMid := f.L + f.j
  let Bchild := f.budget - 2 - f.i
  let q' := f.q + 1
  if q' < f.R - (tMid + 1) then
    (.inl ({ f with layerActive := true, subPhase := 3, q := q' },
      evalFrame (tMid + 1) (tMid + 1 + q') 0 Bchild f.auxCPU), s)
  else
    (.inl ({ f with layerActive := true, subPhase := 6, q := 0 },
      evalFrame (tMid + 1) f.R f.targetA Bchild f.auxCPU), s)

/-- Midpoint phase (`subPhase < 3`) of `tryC1`. -/
@[expose] def tryC1Mid {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
    (s : ℕ × ℕ)
    (ret : HPVRet) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let tMid := f.L + f.j
  let Bchild := f.budget - 2 - f.i
  if f.subPhase = 0 then
    if !ret.ok || ret.endCPU.faulted then tryC1Next f s
    else
      let sq := stepQueryTM p ret.endCPU
      if sq.isSome then
        (.inl ({ f with
            layerActive := false, subPhase := 1, auxCPU := ret.endCPU,
            auxVal := sq.getD 0 },
          evalFrame f.L tMid (sq.getD 0) Bchild f.σL), s)
      else
        let adv := stepAdvanceTMMin p (s, ret.endCPU, 0)
        if adv.1.faulted then tryC1Next f s
        else tryC1StartCode f s adv.1 adv.2 0
  else if f.subPhase = 1 then
    if ret.wrote then
      let adv := stepAdvanceTMMin p (s, f.auxCPU, ret.val)
      if adv.1.faulted then tryC1Next f s
      else tryC1StartCode f s adv.1 adv.2 0
    else
      (.inl ({ f with layerActive := false, subPhase := 2 }, oracleFrame tMid f.auxVal 0), s)
  else
    let adv := stepAdvanceTMMin p (s, f.auxCPU, ret.val)
    if adv.1.faulted then tryC1Next f s
    else tryC1StartCode f s adv.1 adv.2 0

/-- Cross-load verification and combination phase (`3 ≤ subPhase`) of `tryC1`. -/
@[expose] def tryC1Verify {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
    (s : ℕ × ℕ)
    (ret : HPVRet) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let tMid := f.L + f.j
  let Bchild := f.budget - 2 - f.i
  let tau2 := tMid + 1 + f.q
  let lk := codeLookup f.R s.2 f.i f.code tau2
  if f.subPhase = 3 then
    if !ret.ok || ret.endCPU.faulted then tryC1StartCode f s f.auxCPU f.mw (f.code + 1)
    else
      let sq := stepQueryTM p ret.endCPU
      if sq.isSome then
        (.inl ({ f with layerActive := true, subPhase := 4, auxVal := sq.getD 0 },
          evalFrame (tMid + 1) tau2 (sq.getD 0) Bchild f.auxCPU), s)
      else if lk.isNone then tryC1NextQ f s
      else tryC1StartCode f s f.auxCPU f.mw (f.code + 1)
  else if f.subPhase = 4 then
    if !ret.ok then tryC1StartCode f s f.auxCPU f.mw (f.code + 1)
    else if ret.wrote || (f.mw.hasWrite && decide (f.auxVal = f.mw.addr)) then
      if lk.isNone then tryC1NextQ f s else tryC1StartCode f s f.auxCPU f.mw (f.code + 1)
    else
      (.inl ({ f with layerActive := false, subPhase := 5 },
        evalFrame f.L tMid f.auxVal Bchild f.σL), s)
  else if f.subPhase = 5 then
    if !ret.ok then tryC1StartCode f s f.auxCPU f.mw (f.code + 1)
    else if decide (lk = if ret.wrote then some ret.val else none) then tryC1NextQ f s
    else tryC1StartCode f s f.auxCPU f.mw (f.code + 1)
  else if f.subPhase = 6 then
    combineRet f s (fun f' s' => tryC1StartCode f' s' f'.auxCPU f'.mw (f'.code + 1)) 7 Bchild ret
  else
    (.inr ⟨true, ret.wrote, ret.val, f.auxCPU⟩, s)

/-- Dispatch step for `tryC1` (`kind = 2`). -/
@[expose] def tryC1Body {B : Basis} {r : ℕ} (p : Program B r)
    (c : HPVFrame × Option HPVRet)
    (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if c.1.kind = 2 then
    let f := c.1
    let ret := c.2.getD HPVRet.fail
    if f.subPhase < 3 then tryC1Mid p f s ret else tryC1Verify p f s ret
  else (.inr HPVRet.fail, s)

/-! ### `tryC1StartCode` specification -/

private lemma findCode_spec (p : ℕ → Bool) (start count : ℕ) :
    (Cslib.findCode p start count = none ∧
      ∀ c, start ≤ c → c < start + count → p c = false) ∨
    ∃ c, Cslib.findCode p start count = some c ∧ start ≤ c ∧ c < start + count ∧
      p c = true ∧ ∀ c', start ≤ c' → c' < c → p c' = false := by
  rw [Cslib.findCode_eq]
  cases hf : (List.range' start count).find? p with
  | none =>
    refine Or.inl ⟨rfl, fun c h1 h2 => ?_⟩
    exact Bool.eq_false_iff.mpr
      (List.find?_eq_none.mp hf c (List.mem_range'.mpr ⟨c - start, by omega, by omega⟩))
  | some c =>
    obtain ⟨hpc, i, hi, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
    simp only [List.length_range', List.getElem_range'] at hi hget hmin
    refine Or.inr ⟨c, rfl, by omega, by omega, hpc, fun c' h1 h2 => ?_⟩
    simpa [show start + (c' - start) = c' by omega] using hmin (c' - start) (by omega)

/-- Exact characterization of `tryC1StartCode` searching for the next valid cross-load code. -/
theorem tryC1StartCode_spec (f : HPVFrame) (hk : f.kind = 2) (s : ℕ × ℕ) (σMid1 : TMCPU)
    (mw : WriteInfo) (startCode : ℕ) :
    ((∀ code', startCode ≤ code' → code' < (f.R * s.2) ^ f.i →
        codeStrictInc f.R s.2 f.i code' (f.L + f.j + 1) = false) ∧
      tryC1StartCode f s σMid1 mw startCode = tryC1Next f s) ∨
    ∃ code, startCode ≤ code ∧ code < (f.R * s.2) ^ f.i ∧
      codeStrictInc f.R s.2 f.i code (f.L + f.j + 1) = true ∧
      (∀ code', startCode ≤ code' → code' < code →
        codeStrictInc f.R s.2 f.i code' (f.L + f.j + 1) = false) ∧
      tryC1StartCode f s σMid1 mw startCode =
        if f.R ≤ f.L + f.j + 1 then
          (.inl ({ f with
              layerActive := true, subPhase := 6, code := code, q := 0,
              auxCPU := σMid1, mw := mw },
            evalFrame (f.L + f.j + 1) f.R f.targetA (f.budget - 2 - f.i) σMid1), s)
        else
          (.inl ({ f with
              layerActive := true, subPhase := 3, code := code, q := 0,
              auxCPU := σMid1, mw := mw },
            evalFrame (f.L + f.j + 1) (f.L + f.j + 1) 0 (f.budget - 2 - f.i) σMid1), s) := by
  set bound := (f.R * s.2) ^ f.i
  rcases findCode_spec (fun code => codeStrictInc f.R s.2 f.i code (f.L + f.j + 1))
      startCode (bound - startCode) with ⟨hnone, hall⟩ | ⟨code, hsome, h1, h2, hinc, hlt⟩
  · refine Or.inl ⟨fun code' h1 h2 => hall code' h1 (by omega), ?_⟩
    simp [tryC1StartCode, hk, bound, hnone]
  · refine Or.inr ⟨code, h1, by omega, hinc, hlt, ?_⟩
    simp [tryC1StartCode, hk, bound, hsome]

/-- `tryC1StartCode` ignores `layerActive`, `subPhase`, `code`, and `q`,
overwriting them in every branch. -/
theorem tryC1StartCode_congr {f g : HPVFrame} (hk : f.kind = g.kind) (hL : f.L = g.L)
    (hR : f.R = g.R) (hT : f.targetA = g.targetA) (hB : f.budget = g.budget)
    (hS : f.σL = g.σL) (hI : f.i = g.i) (hJ : f.j = g.j) (hAB : f.auxBool = g.auxBool)
    {s : ℕ × ℕ} {σMid1 : TMCPU} {mw : WriteInfo} {startCode : ℕ}
    (hav : f.auxVal = g.auxVal) (hac : f.auxCPU = g.auxCPU) (hmw : f.mw = g.mw) :
    tryC1StartCode f s σMid1 mw startCode = tryC1StartCode g s σMid1 mw startCode := by
  cases f
  cases g
  dsimp only at hk hL hR hT hB hS hI hJ hAB hav hac hmw
  subst hk hL hR hT hB hS hI hJ hAB hav hac hmw
  rfl

/-! ### Space certificates for `tryC2Body` and `tryC1Body` -/

private structure CodeCtx where
  hi : ℕ
  twoPowW : ℕ
  M : ℕ
  lo : ℕ

private enc_structure encCodeCtx : CodeCtx where
  hi : encNat,
  twoPowW : encNat,
  M : encNat,
  lo : encNat

private lemma bodyStepHelpers_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (fun q : HPVBodyIn => stepQueryTM p (bodyRet q).endCPU)
      encHPVBodyIn (encSilentOption encNat) hpvBodyBudget ∧
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => stepAdvanceTMMin p (bodyScale q, (bodyRet q).endCPU, 0))
      encHPVBodyIn (encProd encTMCPU encWriteInfo) hpvBodyBudget ∧
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => stepAdvanceTMMin p (bodyScale q, (bodyFrame q).auxCPU, (bodyRet q).val))
      encHPVBodyIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
  have hsq : ComputableInSpaceWithOutput (fun q : HPVBodyIn => stepQueryTM p (bodyRet q).endCPU)
      encHPVBodyIn (encSilentOption encNat) hpvBodyBudget := by
    refine budget_comp_linear (stepQueryTM_inSpace p) ?_
    have _ := bodyRet_inSpace
    space
  have hadv1 : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => stepAdvanceTMMin p (bodyScale q, (bodyRet q).endCPU, 0))
      encHPVBodyIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    have _ := bodyScale_inSpace
    have _ := bodyRet_inSpace
    space
  have hadv2 : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => stepAdvanceTMMin p (bodyScale q, (bodyFrame q).auxCPU, (bodyRet q).val))
      encHPVBodyIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    have _ := bodyRet_inSpace
    space
  exact ⟨hsq, hadv1, hadv2⟩

private lemma tryC2Next_inSpace :
    ComputableInSpaceWithOutput (fun q : HPVBodyIn => tryC2Next (bodyFrame q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  have _ := tryC1Start_inSpace
  simp only [tryC2Next, evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

/-- `tryC2Body p` is computable within `hpvBodyBudget` for any `LinearSpaceBasis B`. -/
theorem tryC2Body_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        match q with | (((c, _), s), _) => tryC2Body p c s)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  obtain ⟨hsq, hadv1, hadv2⟩ := bodyStepHelpers_inSpace hB p
  dsimp only [bodyRet] at hsq hadv1 hadv2
  have _ := bodyFrame_inSpace
  have _ := bodyOptRet_inSpace
  have _ := bodyScale_inSpace
  have _ := hsq
  have _ := hadv1
  have _ := hadv2
  have _ := tryC2Next_inSpace
  have hmain : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => tryC2Body p (bodyFrame q, bodyOptRet q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
    simp only [tryC2Body, combineRet, evalFrame_eq, oracleFrame]
    space [HPVRet.fail, TMCPU.defaultCPU, WriteInfo.none]
  exact hmain.of_enc_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨_, _⟩⟩ => rfl

private lemma tryC1BoundGuarded_inSpace :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        if (bodyFrame q).kind = 2 then
          ((bodyFrame q).R * (bodyScale q).2) ^ (bodyFrame q).i
        else 0)
      encHPVBodyIn encNat hpvBodyBudget := by
  let S (q : HPVBodyIn) : ℕ :=
    ((bodyFrame q).i + 1) *
      ((encNat (bodyFrame q).R).length + (encNat (bodyScale q).2).length + 2) +
      hpvBodyBudget q
  have hS : hpvBodyBudget ≼ S := .of_le fun _ => Nat.le_add_left _ _
  have hbase : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => (bodyFrame q).R * (bodyScale q).2) encHPVBodyIn encNat S :=
    (budget_natMul (encHPVFrame_R_budget bodyFrame_inSpace) (snd' bodyScale_inSpace)).weaken hS
  have hexp : ComputableInSpaceWithOutput (fun q : HPVBodyIn => (bodyFrame q).i)
      encHPVBodyIn encNat S :=
    (encHPVFrame_i_budget bodyFrame_inSpace).weaken hS
  have hpow : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => ((bodyFrame q).R * (bodyScale q).2) ^ (bodyFrame q).i)
      encHPVBodyIn encNat S := by
    refine budget_natPow_variable hbase hexp (.of_le_linear 4 4 fun q => ?_)
    have hmul := length_encNat_mul_le (bodyFrame q).R (bodyScale q).2
    have hi_le : (encNat (bodyFrame q).i).length ≤ hpvBodyBudget q := by
      rcases q with ⟨⟨⟨⟨f, o⟩, l⟩, s⟩, a⟩
      have _ := encHPVFrame_i_length_le f
      rw [hpvBodyBudget_eq]
      dsimp only [bodyFrame]
      enc_len
    have hmul1 : ((bodyFrame q).i + 1) * (encNat ((bodyFrame q).R * (bodyScale q).2)).length ≤
        ((bodyFrame q).i + 1) * ((encNat (bodyFrame q).R).length +
          (encNat (bodyScale q).2).length + 2) :=
      Nat.mul_le_mul_left _ (hmul.trans (Nat.le_add_right _ _))
    have hmul2 : (bodyFrame q).i * (encNat ((bodyFrame q).R * (bodyScale q).2)).length ≤
        ((bodyFrame q).i + 1) * (encNat ((bodyFrame q).R * (bodyScale q).2)).length :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    dsimp only [S]
    omega
  have hc : ComputableInSpaceWithOutput (fun q : HPVBodyIn => decide ((bodyFrame q).kind = 2))
      encHPVBodyIn encBool hpvBodyBudget := by
    have _ := bodyFrame_inSpace
    space
  refine ((hc.ite hpow (budget_const (Bs := fun _ => 0) 0)).of_enc_eq fun q => by
    simp only [decide_eq_true_eq]).weaken ⟨4, fun q => ?_⟩
  by_cases hk : (bodyFrame q).kind = 2
  · have hex : ((bodyFrame q).i + 1) *
        ((encNat (bodyFrame q).R).length + (encNat (bodyScale q).2).length + 2) ≤
        hpvBodyBudget q := by
      rcases q with ⟨⟨⟨⟨f, o⟩, l⟩, s⟩, a⟩
      rw [hpvBodyBudget_eq]
      dsimp only [bodyFrame, bodyScale, frameExtra] at hk ⊢
      rw [ite_eq_left hk]
      omega
    simp only [hk, decide_eq_true_eq, ↓reduceIte, S]
    omega
  · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte]
    omega

private lemma tryC1FindCode_inSpace (startCode : HPVBodyIn → ℕ)
    (hs : ComputableInSpaceWithOutput startCode encHPVBodyIn encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        if (bodyFrame q).kind = 2 then
          Cslib.findCode
            (fun code => codeStrictInc (bodyFrame q).R (bodyScale q).2 (bodyFrame q).i code
              ((bodyFrame q).L + (bodyFrame q).j + 1))
            (startCode q) (((bodyFrame q).R * (bodyScale q).2) ^ (bodyFrame q).i - startCode q)
        else none)
      encHPVBodyIn (encSilentOption encNat) hpvBodyBudget := by
  let bound (q : HPVBodyIn) : ℕ :=
    if (bodyFrame q).kind = 2 then ((bodyFrame q).R * (bodyScale q).2) ^ (bodyFrame q).i else 0
  let raw (q : HPVBodyIn) : Option ℕ :=
    Cslib.findCode
      (fun code => codeStrictInc (bodyFrame q).R (bodyScale q).2 (bodyFrame q).i code
        ((bodyFrame q).L + (bodyFrame q).j + 1))
      (startCode q) (bound q - startCode q)
  have htest : ComputableInSpaceWithOutput
      (fun p : CodeCtx × ℕ => codeStrictInc p.1.hi p.1.twoPowW p.1.M p.2 p.1.lo)
      (encProd encCodeCtx encNat) encBool
      fun p => (encProd encCodeCtx encNat p).length := by
    refine budget_comp_linear codeStrictInc_inSpace (f := fun p : CodeCtx × ℕ =>
      ((p.1.hi, p.1.twoPowW), (p.1.M, p.2, p.1.lo))) ?_
    space
  have hraw : ComputableInSpaceWithOutput raw encHPVBodyIn (encSilentOption encNat)
      hpvBodyBudget := by
    refine budget_comp_linear (ComputableInSpaceWithOutput.findCode htest)
      (f := fun q : HPVBodyIn =>
        (⟨(bodyFrame q).R, (bodyScale q).2, (bodyFrame q).i,
            (bodyFrame q).L + (bodyFrame q).j + 1⟩,
          (startCode q, bound q - startCode q))) ?_
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    have _ := hs
    have _ := tryC1BoundGuarded_inSpace
    space [bound]
  have hite : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => if (bodyFrame q).kind = 2 then raw q else none)
      encHPVBodyIn (encSilentOption encNat) hpvBodyBudget := by
    have _ := bodyFrame_inSpace
    have _ := hraw
    space
  refine hite.of_enc_eq fun q => ?_
  by_cases hk : (bodyFrame q).kind = 2 <;> simp [raw, bound, hk]

private lemma tryC1Next_inSpace :
    ComputableInSpaceWithOutput (fun q : HPVBodyIn => tryC1Next (bodyFrame q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  simp only [tryC1Next, evalFrame_eq]
  space [HPVRet.fail, TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC1NextQ_inSpace :
    ComputableInSpaceWithOutput (fun q : HPVBodyIn => tryC1NextQ (bodyFrame q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  simp only [tryC1NextQ, evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC1StartCode_inSpace (σMid1 : HPVBodyIn → TMCPU) (mw : HPVBodyIn → WriteInfo)
    (startCode : HPVBodyIn → ℕ)
    (hσ : ComputableInSpaceWithOutput σMid1 encHPVBodyIn encTMCPU hpvBodyBudget)
    (hmw : ComputableInSpaceWithOutput mw encHPVBodyIn encWriteInfo hpvBodyBudget)
    (hs : ComputableInSpaceWithOutput startCode encHPVBodyIn encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        tryC1StartCode (bodyFrame q) (bodyScale q) (σMid1 q) (mw q) (startCode q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  have _ := hσ
  have _ := hmw
  have _ := tryC1FindCode_inSpace startCode hs
  have _ := tryC1Next_inSpace
  simp only [tryC1StartCode, evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC1Mid_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => tryC1Mid p (bodyFrame q) (bodyScale q) (bodyRet q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  obtain ⟨hsq, hadv1, hadv2⟩ := bodyStepHelpers_inSpace hB p
  have _ := bodyFrame_inSpace
  have _ := bodyRet_inSpace
  have _ := bodyScale_inSpace
  have _ := hsq
  have _ := hadv1
  have _ := hadv2
  have _ := tryC1Next_inSpace
  have _ := tryC1StartCode_inSpace _ _ (fun _ => 0) (fst' hadv1) (snd' hadv1) (budget_const 0)
  have _ := tryC1StartCode_inSpace _ _ (fun _ => 0) (fst' hadv2) (snd' hadv2) (budget_const 0)
  simp only [tryC1Mid, evalFrame_eq, oracleFrame]
  space [TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC1Verify_inSpace {B : Basis} {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => tryC1Verify p (bodyFrame q) (bodyScale q) (bodyRet q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have hsq : ComputableInSpaceWithOutput (fun q : HPVBodyIn => stepQueryTM p (bodyRet q).endCPU)
      encHPVBodyIn (encSilentOption encNat) hpvBodyBudget := by
    refine budget_comp_linear (stepQueryTM_inSpace p) ?_
    have _ := bodyRet_inSpace
    space
  have hlk : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        codeLookup (bodyFrame q).R (bodyScale q).2 (bodyFrame q).i (bodyFrame q).code
          ((bodyFrame q).L + (bodyFrame q).j + 1 + (bodyFrame q).q))
      encHPVBodyIn (encSilentOption encNat) hpvBodyBudget := by
    refine budget_comp_linear codeLookup_inSpace (f := fun q : HPVBodyIn =>
      (((bodyFrame q).R, (bodyScale q).2),
        ((bodyFrame q).i, (bodyFrame q).code,
          (bodyFrame q).L + (bodyFrame q).j + 1 + (bodyFrame q).q))) ?_
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    space
  have hsc : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        tryC1StartCode (bodyFrame q) (bodyScale q) (bodyFrame q).auxCPU (bodyFrame q).mw
          ((bodyFrame q).code + 1))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget :=
    tryC1StartCode_inSpace _ _ _
      (encHPVFrame_auxCPU_budget bodyFrame_inSpace)
      (encHPVFrame_mw_budget bodyFrame_inSpace)
      (budget_comp_lin natSucc linear_succ (encHPVFrame_code_budget bodyFrame_inSpace))
  have _ := bodyFrame_inSpace
  have _ := bodyRet_inSpace
  have _ := bodyScale_inSpace
  have _ := hsq
  have _ := hlk
  have _ := hsc
  have _ := tryC1NextQ_inSpace
  simp only [tryC1Verify, combineRet, evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

/-- `tryC1Body p` is computable within `hpvBodyBudget` for any `LinearSpaceBasis B`. -/
theorem tryC1Body_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        match q with | (((c, _), s), _) => tryC1Body p c s)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  have _ := tryC1Mid_inSpace hB p
  have _ := tryC1Verify_inSpace p
  have hmain : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        if (bodyFrame q).kind = 2 then
          if (bodyFrame q).subPhase < 3 then tryC1Mid p (bodyFrame q) (bodyScale q) (bodyRet q)
          else tryC1Verify p (bodyFrame q) (bodyScale q) (bodyRet q)
        else (.inr HPVRet.fail, bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
    space [HPVRet.fail]
  exact hmain.of_enc_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨_, _⟩⟩ => rfl

end Cslib.WordRAM.HPV
