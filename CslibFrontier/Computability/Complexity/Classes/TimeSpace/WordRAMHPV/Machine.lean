/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Evaluator
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.IterateUntil
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Explicit-stack Turing-machine body for `evalHPV`

Defines the return record `HPVRet`, the call-stack frame `HPVFrame`, the stack-derived ancestor
oracle environment `oracleEnv`, and the single-step recursive body `hpvBody` (together with its
local `iterateUntil` loops `baseAdvRun`, `oracleScanRun`, and `nextCodeRun`) plus its
`ComputableInSpaceWithOutput` certificate `hpvBody_inSpace` for use with
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Return record, call-stack frame, and oracle environment -/

/-- Register-independent return record matching `EvalRet r`. -/
structure HPVRet where
  /-- Whether the interval evaluation succeeded. -/
  ok : Bool
  /-- Whether `targetA` was written during the interval. -/
  wrote : Bool
  /-- Last value written to `targetA`, or oracle response value. -/
  val : ℕ
  /-- Final CPU state of the interval. -/
  endCPU : TMCPU
  deriving DecidableEq, Inhabited

/-- Binary framing encoding of `HPVRet`. -/
enc_structure encHPVRet : HPVRet where
  ok : encBool,
  wrote : encBool,
  val : encNat,
  endCPU : encTMCPU

/-- Canonical failing `HPVRet`. -/
@[expose] def HPVRet.fail : HPVRet := ⟨false, false, 0, ⟨false, true, 0, []⟩⟩

/-- Convert an `HPVRet` back to `EvalRet r`. -/
@[expose] def HPVRet.toEval (r : ℕ) (ret : HPVRet) : EvalRet r :=
  ⟨ret.ok, ret.wrote, ret.val, ret.endCPU.toCPU r⟩

/-- `HPVRet.fail` has `ok = false`. -/
@[simp]
theorem HPVRet.fail_ok : HPVRet.fail.ok = false := rfl

/-- `HPVRet.fail` has `wrote = false`. -/
@[simp]
theorem HPVRet.fail_wrote : HPVRet.fail.wrote = false := rfl

/-- `HPVRet.fail` has `val = 0`. -/
@[simp]
theorem HPVRet.fail_val : HPVRet.fail.val = 0 := rfl

/-- `HPVRet.fail.endCPU` is faulted. -/
@[simp]
theorem HPVRet.fail_endCPU_faulted : HPVRet.fail.endCPU.faulted = true := rfl

/-- `HPVRet.fail.endCPU` satisfies `ValidRegs r` vacuously. -/
@[simp]
theorem HPVRet.fail_endCPU_validRegs {r : ℕ} : HPVRet.fail.endCPU.ValidRegs r :=
  fun h => nomatch h

/-- `HPVRet.fail.endCPU` satisfies `WordsLt w pcBound`. -/
@[simp]
theorem HPVRet.fail_endCPU_wordsLt {w pcBound : ℕ} : HPVRet.fail.endCPU.WordsLt w pcBound :=
  ⟨Nat.zero_le _, fun _ h => nomatch h⟩

/-- `HPVRet.fail.endCPU` has an empty register list. -/
@[simp]
theorem HPVRet.fail_endCPU_regs : HPVRet.fail.endCPU.regs = [] := rfl

/-- `HPVRet.fail` maps to `EvalRet.fail` under `toEval`. -/
@[simp]
theorem HPVRet.fail_toEval (r : ℕ) : HPVRet.fail.toEval r = EvalRet.fail := rfl

/-- `(ret.toEval r).ok` is `ret.ok`. -/
@[simp]
theorem HPVRet.toEval_ok (r : ℕ) (ret : HPVRet) : (ret.toEval r).ok = ret.ok := rfl

/-- `(ret.toEval r).wrote` is `ret.wrote`. -/
@[simp]
theorem HPVRet.toEval_wrote (r : ℕ) (ret : HPVRet) : (ret.toEval r).wrote = ret.wrote := rfl

/-- `(ret.toEval r).val` is `ret.val`. -/
@[simp]
theorem HPVRet.toEval_val (r : ℕ) (ret : HPVRet) : (ret.toEval r).val = ret.val := rfl

/-- `(ret.toEval r).endCPU` is `ret.endCPU.toCPU r`. -/
@[simp]
theorem HPVRet.toEval_endCPU (r : ℕ) (ret : HPVRet) :
    (ret.toEval r).endCPU = ret.endCPU.toCPU r := rfl

/-- Unified call-stack frame for `base` (`kind = 0`), `tryC2` (`kind = 1`), `tryC1` (`kind = 2`),
and `oracle` (`kind = 3`). -/
structure HPVFrame where
  /-- Frame role: `0 = base`, `1 = tryC2`, `2 = tryC1`, `3 = oracle`. -/
  kind : ℕ
  /-- Interval start (or `tau` on `oracle`). -/
  L : ℕ
  /-- Interval end. -/
  R : ℕ
  /-- Target write address (or `addr` on `oracle`). -/
  targetA : ℕ
  /-- Frame potential budget. -/
  budget : ℕ
  /-- Initial CPU state at `L`. -/
  σL : TMCPU
  /-- Whether this frame currently exposes an `OracleLayer` on the waiting stack. -/
  layerActive : Bool
  /-- Resume sub-phase within `tryC2` (`0..4`) or `tryC1` (`0..7`). -/
  subPhase : ℕ
  /-- Outer loop index (`B1 - 2` in `tryC2`, `M` in `tryC1`, `skip` in `oracle`). -/
  i : ℕ
  /-- Split offset `tMid - L`. -/
  j : ℕ
  /-- Candidate cross-load code in `tryC1`. -/
  code : ℕ
  /-- Verification offset `q` in `verifyCrossCode`. -/
  q : ℕ
  /-- Auxiliary CPU state (`r1.endCPU`, `σMid1`, or `r2.endCPU`). -/
  auxCPU : TMCPU
  /-- Midpoint write record emitted at `tMid`. -/
  mw : WriteInfo
  /-- Auxiliary word value (pending load address `qAddr`). -/
  auxVal : ℕ
  /-- Auxiliary Boolean flag. -/
  auxBool : Bool
  deriving DecidableEq, Inhabited

/-- Binary framing encoding of `HPVFrame`. -/
enc_structure encHPVFrame : HPVFrame where
  kind : encNat,
  L : encNat,
  R : encNat,
  targetA : encNat,
  budget : encNat,
  σL : encTMCPU,
  layerActive : encBool,
  subPhase : encNat,
  i : encNat,
  j : encNat,
  code : encNat,
  q : encNat,
  auxCPU : encTMCPU,
  mw : encWriteInfo,
  auxVal : encNat,
  auxBool : encBool

/-- Construct an evaluation frame (`kind = 0`). -/
def evalFrame (L R targetA budget : ℕ) (σL : TMCPU) : HPVFrame :=
  ⟨0, L, R, targetA, budget, σL, false, 0, 0, 0, 0, 0, TMCPU.defaultCPU, WriteInfo.none, 0, false⟩

/-- Definitional unfolding of `evalFrame` as an `HPVFrame` literal. -/
theorem evalFrame_eq (L R targetA budget : ℕ) (σL : TMCPU) :
    evalFrame L R targetA budget σL =
      ⟨0, L, R, targetA, budget, σL, false, 0, 0, 0, 0, 0,
        TMCPU.defaultCPU, WriteInfo.none, 0, false⟩ := by
  unfold evalFrame
  rfl

/-- `evalFrame` has `kind = 0`. -/
@[simp]
theorem evalFrame_kind (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).kind = 0 := by rw [evalFrame_eq]

/-- `evalFrame` has interval start `L`. -/
@[simp]
theorem evalFrame_L (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).L = L := by rw [evalFrame_eq]

/-- `evalFrame` has interval end `R`. -/
@[simp]
theorem evalFrame_R (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).R = R := by rw [evalFrame_eq]

/-- `evalFrame` has target address `targetA`. -/
@[simp]
theorem evalFrame_targetA (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).targetA = targetA := by rw [evalFrame_eq]

/-- `evalFrame` has potential budget `budget`. -/
@[simp]
theorem evalFrame_budget (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).budget = budget := by rw [evalFrame_eq]

/-- `evalFrame` has initial CPU state `σL`. -/
@[simp]
theorem evalFrame_σL (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).σL = σL := by rw [evalFrame_eq]

/-- `evalFrame` has `layerActive = false`. -/
@[simp]
theorem evalFrame_layerActive (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).layerActive = false := by rw [evalFrame_eq]

/-- `evalFrame` has `code = 0`. -/
@[simp]
theorem evalFrame_code (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).code = 0 := by rw [evalFrame_eq]

/-- `evalFrame` has `mw = WriteInfo.none`. -/
@[simp]
theorem evalFrame_mw (L R targetA budget : ℕ) (σL : TMCPU) :
    (evalFrame L R targetA budget σL).mw = WriteInfo.none := by rw [evalFrame_eq]

/-- Construct an oracle frame (`kind = 3`). -/
@[expose] def oracleFrame (tau addr skip : ℕ) : HPVFrame :=
  ⟨3, tau, 0, addr, 0, TMCPU.defaultCPU, false, 0, skip, 0, 0, 0, TMCPU.defaultCPU,
    WriteInfo.none, 0, false⟩

/-- Extract the active `OracleLayer r` exposed by a waiting frame, if any. -/
@[expose] def HPVFrame.toLayer? (r twoPowW : ℕ) (f : HPVFrame) : Option (OracleLayer r) :=
  if !f.layerActive then none
  else if f.kind = 1 then some (.c2 f.L (f.L + f.j) (f.i + 2) (f.σL.toCPU r) f.mw)
  else if f.kind = 2 then some (.c1 f.R twoPowW f.i f.code f.mw)
  else none

/-- An inactive frame exposes no oracle layer. -/
@[simp]
theorem HPVFrame.toLayer?_of_inactive (r twoPowW : ℕ) {f : HPVFrame}
    (ha : f.layerActive = false) : f.toLayer? r twoPowW = none := by
  simp [HPVFrame.toLayer?, ha]

/-- An active `tryC2` frame (`kind = 1`) exposes a Case 2 oracle layer. -/
theorem HPVFrame.toLayer?_of_c2 (r twoPowW : ℕ) {f : HPVFrame}
    (ha : f.layerActive = true) (h1 : f.kind = 1) :
    f.toLayer? r twoPowW = some (.c2 f.L (f.L + f.j) (f.i + 2) (f.σL.toCPU r) f.mw) := by
  simp [HPVFrame.toLayer?, ha, h1]

/-- An active `tryC1` frame (`kind = 2`) exposes a Case 1 oracle layer. -/
theorem HPVFrame.toLayer?_of_c1 (r twoPowW : ℕ) {f : HPVFrame}
    (ha : f.layerActive = true) (h2 : f.kind = 2) :
    f.toLayer? r twoPowW = some (.c1 f.R twoPowW f.i f.code f.mw) := by
  simp [HPVFrame.toLayer?, ha, h2]

/-- Fuel-indexed reconstruction of the active `OracleLayer r` stack from waiting frames. -/
@[expose] def oracleEnvFuel (r twoPowW : ℕ) : ℕ → List HPVFrame → List (OracleLayer r)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, f :: rest =>
    if f.kind = 3 then oracleEnvFuel r twoPowW fuel (rest.drop (f.i + 1))
    else match f.toLayer? r twoPowW with
      | some lay => lay :: oracleEnvFuel r twoPowW fuel rest
      | none => oracleEnvFuel r twoPowW fuel rest

/-- Active `OracleLayer r` stack represented by waiting frame list `l`. -/
def oracleEnv (r twoPowW : ℕ) (l : List HPVFrame) : List (OracleLayer r) :=
  oracleEnvFuel r twoPowW l.length l

/-- Definitional unfolding of `oracleEnv` in terms of `oracleEnvFuel`. -/
theorem oracleEnv_eq (r twoPowW : ℕ) (l : List HPVFrame) :
    oracleEnv r twoPowW l = oracleEnvFuel r twoPowW l.length l := by
  unfold oracleEnv
  rfl

/-- `oracleEnv` on the empty waiting frame list is `[]`. -/
@[simp]
theorem oracleEnv_nil (r twoPowW : ℕ) : oracleEnv r twoPowW [] = [] := by
  unfold oracleEnv
  rfl

/-- `oracleEnvFuel` agrees with `oracleEnv` whenever `l.length ≤ fuel`. -/
theorem oracleEnvFuel_eq_of_le (r twoPowW : ℕ) :
    ∀ {fuel : ℕ} {l : List HPVFrame}, l.length ≤ fuel →
      oracleEnvFuel r twoPowW fuel l = oracleEnv r twoPowW l := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro l hle
    cases fuel with
    | zero =>
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      rfl
    | succ fuel =>
      cases l with
      | nil => rfl
      | cons f rest =>
        have hdrop : (rest.drop (f.i + 1)).length ≤ fuel := by
          simp only [List.length_drop, List.length_cons] at hle ⊢
          omega
        have hrest : rest.length ≤ fuel := by
          simp only [List.length_cons] at hle
          omega
        have hld : (rest.drop (f.i + 1)).length ≤ rest.length := by
          simp only [List.length_drop]
          omega
        unfold oracleEnv
        simp only [oracleEnvFuel, List.length_cons]
        split_ifs with h3
        · exact (ih fuel (Nat.lt_succ_self _) hdrop).trans
            (ih rest.length (Nat.lt_succ_of_le hrest) hld).symm
        · cases f.toLayer? r twoPowW with
          | none => exact ih fuel (Nat.lt_succ_self _) hrest
          | some lay => exact congrArg (lay :: ·) (ih fuel (Nat.lt_succ_self _) hrest)

/-- Pushing an `oracleFrame` onto the waiting stack skips `skip + 1` frames in `oracleEnv`. -/
@[simp]
theorem oracleEnv_cons_oracle (r twoPowW tau addr skip : ℕ) (l : List HPVFrame) :
    oracleEnv r twoPowW (oracleFrame tau addr skip :: l) =
      oracleEnv r twoPowW (l.drop (skip + 1)) := by
  unfold oracleEnv
  simp only [oracleEnvFuel, oracleFrame, List.length_cons, ↓reduceIte]
  exact oracleEnvFuel_eq_of_le r twoPowW (by simp)

/-- Pushing a non-oracle frame exposing no layer leaves `oracleEnv` unchanged. -/
theorem oracleEnv_cons_nonLayer (r twoPowW : ℕ) {f : HPVFrame} (h3 : f.kind ≠ 3)
    (hl : f.toLayer? r twoPowW = none) (l : List HPVFrame) :
    oracleEnv r twoPowW (f :: l) = oracleEnv r twoPowW l := by
  unfold oracleEnv
  simp only [oracleEnvFuel, h3, ↓reduceIte, hl, List.length_cons]

/-- Pushing a non-oracle frame exposing `lay` prepends `lay` to `oracleEnv`. -/
theorem oracleEnv_cons_layer (r twoPowW : ℕ) {f : HPVFrame} (h3 : f.kind ≠ 3)
    {lay : OracleLayer r} (hl : f.toLayer? r twoPowW = some lay) (l : List HPVFrame) :
    oracleEnv r twoPowW (f :: l) = lay :: oracleEnv r twoPowW l := by
  unfold oracleEnv
  simp only [oracleEnvFuel, h3, ↓reduceIte, hl, List.length_cons]

/-- Extra workspace budget charged to `tryC1` frames for `natPow` and `nextCodeRun`. -/
@[expose] def frameExtra (f : HPVFrame) (s : ℕ × ℕ) : ℕ :=
  if f.kind = 2 then (f.i + 1) * ((encNat f.R).length + (encNat s.2).length + 2) else 0

/-- `frameExtra` vanishes on non-`tryC1` frames. -/
@[simp]
theorem frameExtra_of_ne_two {f : HPVFrame} {s : ℕ × ℕ} (h2 : f.kind ≠ 2) :
    frameExtra f s = 0 := by
  simp [frameExtra, h2]

/-- Workspace budget function of `hpvBody` for
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`. -/
def hpvBodyBudget :
    (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) → ℕ
  | (((c, stack), s), a) =>
    (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
      (encProd encNat encNat) ((c, stack), s)).length +
    frameExtra c.1 s +
    Nat.log2 (encProd encBits encNat a).length

/-- Definitional unfolding of `hpvBodyBudget`. -/
theorem hpvBodyBudget_eq (c : HPVFrame × Option HPVRet) (stack : List HPVFrame)
    (s : ℕ × ℕ) (a : List Bool × ℕ) :
    hpvBodyBudget (((c, stack), s), a) =
      (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat) ((c, stack), s)).length +
      frameExtra c.1 s +
      Nat.log2 (encProd encBits encNat a).length := by
  unfold hpvBodyBudget
  rfl

/-! ### Width-capped `stepAdvanceTMMin` and word-size bounds -/

/-- Execute one step of `p` with width capped by `twoPowW.size` so workspace stays linear. -/
@[expose] def stepAdvanceTMMin {B : Basis} {r : ℕ} (p : Program B r) :
    (ℕ × ℕ) × TMCPU × ℕ → TMCPU × WriteInfo
  | ((w, twoPowW), rest) => stepAdvanceTM p ((min w twoPowW.size, twoPowW), rest)

theorem stepAdvanceTMMin_eq {B : Basis} {r : ℕ} (p : Program B r) {w lv : ℕ} {s : TMCPU}
    (hs : s.ValidRegs r) :
    let res := stepAdvanceTMMin p ((w, 2 ^ w), s, lv)
    let adv := stepAdvance p w (s.toCPU r) lv
    res.1.toCPU r = adv.1 ∧ res.2 = adv.2 ∧ res.1.ValidRegs r := by
  have hmin : min w (2 ^ w).size = w := by
    have hsz : (2 ^ w).size = w + 1 := by
      rw [← length_encNat_eq_size, length_encNat_two_pow]
    omega
  simpa only [stepAdvanceTMMin, hmin] using stepAdvanceTM_eq p (twoPowW := 2 ^ w) rfl hs

theorem stepAdvanceTMMin_wordsLt {B : Basis} {r w lv : ℕ} {p : Program B r} {s : TMCPU}
    (hsw : s.WordsLt w (programPCBound p)) (hlv : lv < 2 ^ w) :
    let res := stepAdvanceTMMin p ((w, 2 ^ w), s, lv)
    res.1.WordsLt w (programPCBound p) ∧ res.2.WordsLt w ∧
      res.1.regs.length ≤ s.regs.length := by
  have hmin : min w (2 ^ w).size = w := by
    have hsz : (2 ^ w).size = w + 1 := by
      rw [← length_encNat_eq_size, length_encNat_two_pow]
    omega
  simpa only [stepAdvanceTMMin, hmin] using stepAdvanceTM_wordsLt (p := p) rfl hsw hlv

private lemma stepAdvanceTMMin_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (stepAdvanceTMMin p)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  have hid := budget_id (enc := encIn) (.refl _)
  have hw := budget_natMin (fst' (fst' hid)) (budget_comp_linear natSize (snd' (fst' hid)))
  refine (budget_comp (stepAdvanceTM_inSpace hB p)
    (budget_prod (budget_prod hw (snd' (fst' hid))) (snd' hid)) ?_).of_enc_eq
    fun ⟨⟨_, _⟩, _⟩ => rfl
  refine .of_le_linear 16 16 fun q => ?_
  have hmin1 : min q.1.1 q.1.2.size ≤ q.1.2.size := min_le_right _ _
  have hmin2 : (encNat (min q.1.1 q.1.2.size)).length ≤ (encNat q.1.1).length := by
    rw [length_encNat_eq_size, length_encNat_eq_size]
    exact Nat.size_le_size (min_le_left _ _)
  have hsz : q.1.2.size = (encNat q.1.2).length := (length_encNat_eq_size _).symm
  dsimp only [encIn]
  enc_len

private def maxRegList (regs : List ℕ) : ℕ :=
  regs.foldl max 0

private def maxConstInstr {B : Basis} {r : ℕ} : Instr B r → ℕ
  | .op (.const _ v) => v
  | _ => 0

private def maxConstProg {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  (p.map maxConstInstr).foldl max 0

private lemma maxRegList_mem {v : ℕ} {regs : List ℕ} (hv : v ∈ regs) : v ≤ maxRegList regs := by
  unfold maxRegList
  suffices ∀ (regs : List ℕ) (acc : ℕ), v ≤ acc ∨ v ∈ regs → v ≤ regs.foldl max acc from
    this regs 0 (Or.inr hv)
  clear hv regs
  intro regs
  induction regs with
  | nil =>
    intro acc h
    rcases h with h | h
    · exact h
    · cases h
  | cons a rest ih =>
    intro acc h
    rw [List.foldl_cons]
    refine ih (max acc a) ?_
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hrest

private lemma maxRegList_getD {regs : List ℕ} (i : ℕ) : regs.getD i 0 ≤ maxRegList regs := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : regs[i]? with
  | none => exact Nat.zero_le _
  | some v => exact maxRegList_mem (List.mem_of_getElem? hg)

private lemma maxRegList_set {regs : List ℕ} (i v : ℕ) :
    maxRegList (regs.set i v) ≤ max (maxRegList regs) v := by
  unfold maxRegList
  suffices ∀ (regs : List ℕ) (acc : ℕ),
      (regs.set i v).foldl max acc ≤ max (regs.foldl max acc) v from
    this regs 0
  clear regs
  intro regs
  induction regs generalizing i with
  | nil =>
    intro acc
    simp
  | cons a rest ih =>
    intro acc
    cases i with
    | zero =>
      dsimp only [List.set]
      simp only [List.foldl_cons]
      have hfold : ∀ (l : List ℕ) (x y : ℕ),
          x ≤ max y v → l.foldl max x ≤ max (l.foldl max y) v := by
        intro l
        induction l with
        | nil =>
          intro x y h
          exact h
        | cons z zs ihz =>
          intro x y h
          simp only [List.foldl_cons]
          exact ihz _ _ (by omega)
      exact hfold rest (max acc v) (max acc a) (by omega)
    | succ i =>
      dsimp only [List.set]
      simp only [List.foldl_cons]
      exact ih i (max acc a)

private lemma list_drop_set_of_lt {α : Type*} :
    ∀ (l : List α) (r i : ℕ) (v : α), i < r → (l.set i v).drop r = l.drop r
  | [], _, _, _, _ => by simp
  | a :: rest, r + 1, 0, v, _ => by simp
  | a :: rest, r + 1, i + 1, v, hi => by
    dsimp only [List.set]
    simp only [List.drop_succ_cons]
    exact list_drop_set_of_lt rest r i v (by omega)

private lemma length_encList_drop_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  conv_rhs => rw [← List.take_append_drop k l, encList_append, List.length_append]
  exact Nat.le_add_left _ _

private lemma length_encList_nat_of_drop {r regM dropCap : ℕ} {regs : List ℕ}
    (hreg : ∀ v ∈ regs, v ≤ regM) (hdrop : (encList encNat (regs.drop r)).length ≤ dropCap) :
    (encList encNat regs).length ≤ r * (2 * (encNat regM).length + 1) + dropCap := by
  have htake : (encList encNat (regs.take r)).length ≤ r * (2 * (encNat regM).length + 1) := by
    rw [length_encList]
    have hmap : ((regs.take r).map fun a => 2 * (encNat a).length + 1).sum ≤
        ((regs.take r).map fun _ => 2 * (encNat regM).length + 1).sum := by
      refine List.sum_le_sum fun a ha => ?_
      rw [length_encNat_eq_size, length_encNat_eq_size]
      have := Nat.size_le_size (hreg a (List.take_subset r regs ha))
      omega
    have hsum : ((regs.take r).map fun _ => 2 * (encNat regM).length + 1).sum =
        (regs.take r).length * (2 * (encNat regM).length + 1) := by
      simp [List.map_const', List.sum_replicate]
    exact hmap.trans (hsum ▸ Nat.mul_le_mul_right _ (List.length_take_le _ _))
  conv_lhs => rw [← List.take_append_drop r regs, encList_append, List.length_append]
  exact Nat.add_le_add htake hdrop

private lemma maxConstInstr_le_prog {B : Basis} {r : ℕ} {p : Program B r} {ins : Instr B r}
    (hm : ins ∈ p) : maxConstInstr ins ≤ maxConstProg p :=
  maxRegList_mem (List.mem_map.mpr ⟨ins, hm, rfl⟩)

private lemma stepAdvanceTMMin_bound_op {B : Basis} {r : ℕ} (p : Program B r) (o : Op B r)
    {w twoPowW : ℕ} {s : TMCPU} (hp : p[s.pc]? = some (.op o)) :
    let w' := min w twoPowW.size
    let res := stepInstrTM (some (.op o)) ((w', twoPowW), s, 0)
    res.1.pc ≤ s.pc + 1 ∧
    maxRegList res.1.regs ≤ max (maxRegList s.regs) (2 ^ w' + maxConstProg p) ∧
    (res.1.regs.drop r = [] ∨ res.1.regs.drop r = s.regs.drop r) ∧
    res.2.addr ≤ maxRegList s.regs ∧
    res.2.val ≤ maxRegList s.regs := by
  have hc := maxConstInstr_le_prog (List.mem_of_getElem? hp)
  cases o with
  | const d v =>
    dsimp only [stepInstrTM]
    simp only [maxConstInstr] at hc
    split_ifs
    · refine ⟨le_rfl, (maxRegList_set d.val v).trans (max_le (le_max_left _ _)
        (le_trans (hc.trans (Nat.le_add_left _ _)) (le_max_right _ _))),
        Or.inr (list_drop_set_of_lt s.regs r d.val v d.isLt), Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _, by simp [maxRegList], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
  | copy d src =>
    dsimp only [stepInstrTM]
    exact ⟨le_rfl,
      (maxRegList_set d.val _).trans <| by
        have := maxRegList_getD (regs := s.regs) src.val
        omega,
      Or.inr (list_drop_set_of_lt s.regs r d.val _ d.isLt), Nat.zero_le _, Nat.zero_le _⟩
  | load d _ =>
    dsimp only [stepInstrTM]
    exact ⟨le_rfl, (maxRegList_set d.val 0).trans (by omega),
      Or.inr (list_drop_set_of_lt s.regs r d.val 0 d.isLt), Nat.zero_le _, Nat.zero_le _⟩
  | store a src =>
    dsimp only [stepInstrTM]
    exact ⟨le_rfl, le_max_left _ _, Or.inr rfl, maxRegList_getD a.val, maxRegList_getD src.val⟩
  | alu f d args =>
    dsimp only [stepInstrTM]
    cases hi : interpChecked B (min w twoPowW.size) f (readArgs f args s.regs) with
    | none =>
      exact ⟨Nat.zero_le _, by simp [maxRegList], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
    | some val =>
      have hval : val < 2 ^ min w twoPowW.size := interpChecked_lt_two_pow hi
      exact ⟨le_rfl, (maxRegList_set d.val val).trans (by omega),
        Or.inr (list_drop_set_of_lt s.regs r d.val val d.isLt), Nat.zero_le _, Nat.zero_le _⟩

private lemma stepAdvanceTMMin_bound {B : Basis} {r : ℕ} (p : Program B r) (w twoPowW : ℕ)
    (s : TMCPU) :
    let res := stepAdvanceTMMin p ((w, twoPowW), s, 0)
    res.1.pc ≤ max s.pc (programPCBound p + maxRegList s.regs + 1) ∧
    maxRegList res.1.regs ≤ max (maxRegList s.regs) (2 ^ min w twoPowW.size + maxConstProg p) ∧
    (res.1.regs.drop r = [] ∨ res.1.regs.drop r = s.regs.drop r) ∧
    res.2.addr ≤ maxRegList s.regs ∧
    res.2.val ≤ maxRegList s.regs := by
  dsimp only [stepAdvanceTMMin]
  rw [stepAdvanceTM_eq_stepInstr]
  by_cases hfh : (s.faulted || s.halted) = true
  · simp only [hfh, ↓reduceIte, WriteInfo.none]
    exact ⟨le_max_left _ _, le_max_left _ _, Or.inr True.intro, Nat.zero_le _, Nat.zero_le _⟩
  simp only [hfh, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hp : p[s.pc]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, stepInstrTM, WriteInfo.none]
    exact ⟨Nat.zero_le _, by simp [maxRegList], Or.inl List.drop_nil, Nat.zero_le _, Nat.zero_le _⟩
  | some ins =>
    simp only [Option.map_some, Option.getD_some]
    have hb := pcBound_of_getElem? hp
    cases ins with
    | rand _ _ =>
      simp only [stepInstrTM, WriteInfo.none]
      exact ⟨Nat.zero_le _, by simp [maxRegList], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
    | halt i =>
      simp only [stepInstrTM, WriteInfo.none]
      have hg := maxRegList_getD (regs := s.regs) i.val
      exact ⟨by omega, by simp [maxRegList], Or.inl List.drop_nil, Nat.zero_le _, Nat.zero_le _⟩
    | jump t =>
      dsimp only [instrJumpTarget] at hb
      simp only [stepInstrTM, WriteInfo.none]
      exact ⟨by
        have := hb.2
        omega, le_max_left _ _, Or.inr True.intro, Nat.zero_le _, Nat.zero_le _⟩
    | branch c t =>
      dsimp only [instrJumpTarget] at hb
      simp only [stepInstrTM, WriteInfo.none]
      have hpc : (if (match c with
          | .eq i j => decide (s.regs.getD i.val 0 = s.regs.getD j.val 0)
          | .lt i j => decide (s.regs.getD i.val 0 < s.regs.getD j.val 0)) then t else s.pc + 1) ≤
          max s.pc (programPCBound p + maxRegList s.regs + 1) := by
        split_ifs
        · exact hb.2.trans (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (le_max_right _ _)))
        · exact hb.1.trans (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (le_max_right _ _)))
      exact ⟨hpc, le_max_left _ _, Or.inr True.intro, Nat.zero_le _, Nat.zero_le _⟩
    | op o =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := stepAdvanceTMMin_bound_op p o hp
      exact ⟨h1.trans <| by
        have := hb.1
        omega, h2, h3, h4, h5⟩

private lemma stepQueryTM_bound {B : Basis} {r : ℕ} (p : Program B r) (s : TMCPU) :
    (stepQueryTM p s).getD 0 ≤ maxRegList s.regs := by
  rw [stepQueryTM_eq_instr]
  unfold stepQueryInstr
  by_cases hfh : (s.faulted || s.halted) = true
  · simp only [hfh, ↓reduceIte, Option.getD_none]
    exact Nat.zero_le _
  simp only [hfh, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hpc : p[s.pc]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact Nat.zero_le _
  | some ins =>
    simp only [Option.map_some, Option.getD_some]
    cases ins with
    | op o => cases o with
      | load _ a => exact maxRegList_getD a.val
      | const _ _ | copy _ _ | alu _ _ _ | store _ _ => exact Nat.zero_le _
    | jump _ | branch _ _ | halt _ | rand _ _ => exact Nat.zero_le _

/-! ### Local `iterateUntil` helper 1: `baseAdvRun` -/

private structure BaseLocalSt where
  w : ℕ
  twoPowW : ℕ
  L : ℕ
  R : ℕ
  targetA : ℕ
  σL : TMCPU
  phase : ℕ
  d : ℕ
  stepIdx : ℕ
  curCPU : TMCPU
  curWrote : Bool
  curVal : ℕ
  chkAddr : ℕ
  status : ℕ
  qTau : ℕ
  qAddr : ℕ

private instance : Inhabited BaseLocalSt :=
  ⟨⟨0, 0, 0, 0, 0, default, 0, 0, 0, default, false, 0, 0, 0, 0, 0⟩⟩

private enc_structure encBaseLocalSt : BaseLocalSt where
  w : encNat,
  twoPowW : encNat,
  L : encNat,
  R : encNat,
  targetA : encNat,
  σL : encTMCPU,
  phase : encNat,
  d : encNat,
  stepIdx : encNat,
  curCPU : encTMCPU,
  curWrote : encBool,
  curVal : encNat,
  chkAddr : encNat,
  status : encNat,
  qTau : encNat,
  qAddr : encNat

private def baseAdvStepBody {B : Basis} {r : ℕ} (p : Program B r) (st : BaseLocalSt)
    (lim : ℕ) : BaseLocalSt :=
  if st.stepIdx < lim then
    let sq := stepQueryTM p st.curCPU
    if sq.isSome then { st with status := 1, qTau := st.L + st.stepIdx, qAddr := sq.getD 0 }
    else
      let adv := stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)
      if adv.1.faulted then { st with status := 3 }
      else
        let addrT := if st.phase = 2 then st.targetA else st.chkAddr
        let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
        { st with
          stepIdx := st.stepIdx + 1
          curCPU := adv.1
          curWrote := if hit then true else st.curWrote
          curVal := if hit then adv.2.val else st.curVal }
  else if st.phase = 0 then
    if st.curCPU.faulted then { st with status := 3 }
    else
      let sq := stepQueryTM p st.curCPU
      if sq.isSome then
        { st with
          phase := 1, stepIdx := 0, curCPU := st.σL, curWrote := false,
          curVal := 0, chkAddr := sq.getD 0 }
      else if st.d + 1 < st.R - st.L then
        { st with d := st.d + 1, stepIdx := 0, curCPU := st.σL, curWrote := false, curVal := 0 }
      else
        { st with
          phase := 2, stepIdx := 0, curCPU := st.σL, curWrote := false,
          curVal := 0, chkAddr := st.targetA }
  else if st.phase = 1 then
    if st.curCPU.faulted || st.curWrote then { st with status := 3 }
    else if st.d + 1 < st.R - st.L then
      { st with
        phase := 0, d := st.d + 1, stepIdx := 0, curCPU := st.σL,
        curWrote := false, curVal := 0 }
    else
      { st with
        phase := 2, stepIdx := 0, curCPU := st.σL, curWrote := false,
        curVal := 0, chkAddr := st.targetA }
  else
    if st.curCPU.faulted then { st with status := 3 } else { st with status := 2 }

private def baseAdvStep {B : Basis} {r : ℕ} (p : Program B r) (st : BaseLocalSt) :
    BaseLocalSt :=
  let lim := if st.phase = 2 then st.R - st.L else st.d
  if st.status ≠ 0 then st
  else if 2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨ lim < st.stepIdx then
    { st with status := 3 }
  else if st.phase ≠ 2 ∧ st.R - st.L ≤ st.d then { st with status := 3 }
  else baseAdvStepBody p st lim

private def baseAdvDone (st : BaseLocalSt) : Bool :=
  decide (st.status ≠ 0)

private def baseAdvRank (st : BaseLocalSt) : ℕ :=
  if st.status ≠ 0 then 0
  else
    let D := st.R - st.L
    let remPhase := 2 - st.phase
    let remD := D - st.d
    let remS := D + 1 - st.stepIdx
    if st.phase = 2 then remS + 1
    else (remD + 1) * (2 * (D + 2)) + remPhase * (D + 2) + remS + 1

private lemma baseAdvRank_of_ne_zero {st : BaseLocalSt} (hs : st.status ≠ 0) :
    baseAdvRank st = 0 := by
  unfold baseAdvRank
  exact ite_eq_left hs

private lemma baseAdvRank_pos_of_zero {st : BaseLocalSt} (hs : st.status = 0) :
    0 < baseAdvRank st := by
  unfold baseAdvRank
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs <;> omega

private lemma baseAdvRank_phase_lt_two {st : BaseLocalSt} (hs : st.status = 0)
    (hp : st.phase < 2) :
    baseAdvRank st = (st.R - st.L - st.d + 1) * (2 * (st.R - st.L + 2)) +
      (2 - st.phase) * (st.R - st.L + 2) + (st.R - st.L + 1 - st.stepIdx) + 1 := by
  unfold baseAdvRank
  have hne : st.phase ≠ 2 := by omega
  simp only [hs, ne_eq, not_true_eq_false, hne, ↓reduceIte]

private lemma baseAdvRank_phase_two {st : BaseLocalSt} (hs : st.status = 0)
    (hp : st.phase = 2) :
    baseAdvRank st = (st.R - st.L + 1 - st.stepIdx) + 1 := by
  unfold baseAdvRank
  simp only [hs, ne_eq, not_true_eq_false, hp, ↓reduceIte]

private lemma baseAdvRank_lt_step {B : Basis} {r : ℕ} (p : Program B r) {st : BaseLocalSt}
    (hs : st.status = 0) (hlt : st.stepIdx < if st.phase = 2 then st.R - st.L else st.d)
    (hbad1 : ¬ (2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨
      (if st.phase = 2 then st.R - st.L else st.d) < st.stepIdx))
    (hbad2 : ¬ (st.phase ≠ 2 ∧ st.R - st.L ≤ st.d)) :
    baseAdvRank (baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d)) <
      baseAdvRank st := by
  dsimp only [baseAdvStepBody]
  simp only [hlt, ↓reduceIte]
  by_cases hsq : (stepQueryTM p st.curCPU).isSome = true
  · simp only [hsq, ↓reduceIte]
    rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 0)]
    exact baseAdvRank_pos_of_zero hs
  · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
    by_cases hflt : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.faulted = true
    · simp only [hflt, ↓reduceIte]
      rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 2)]
      exact baseAdvRank_pos_of_zero hs
    · simp only [hflt, Bool.false_eq_true, ↓reduceIte]
      by_cases hph2 : st.phase = 2
      · simp only [hph2, ↓reduceIte] at hlt
        conv_lhs =>
          unfold baseAdvRank
          simp only [hs, ne_eq, not_true_eq_false, hph2, ↓reduceIte]
        conv_rhs => rw [baseAdvRank_phase_two hs hph2]
        omega
      · have hlt2 : st.phase < 2 := by omega
        have hdD : st.d < st.R - st.L := by omega
        simp only [hph2, ↓reduceIte] at hlt
        conv_lhs =>
          unfold baseAdvRank
          simp only [hs, ne_eq, not_true_eq_false, hph2, ↓reduceIte]
        conv_rhs => rw [baseAdvRank_phase_lt_two hs hlt2]
        omega

private lemma baseAdvRank_lt_nextD {st : BaseLocalSt} (hs : st.status = 0)
    (hph_lt : st.phase < 2) (hsi : st.stepIdx ≤ st.R - st.L) (hdD : st.d < st.R - st.L)
    {phase' : ℕ} (hph' : phase' = 0) :
    baseAdvRank (if st.d + 1 < st.R - st.L then
        { st with
          phase := phase', d := st.d + 1, stepIdx := 0, curCPU := st.σL,
          curWrote := false, curVal := 0 }
      else
        { st with
          phase := 2, stepIdx := 0, curCPU := st.σL,
          curWrote := false, curVal := 0, chkAddr := st.targetA }) < baseAdvRank st := by
  by_cases hd1 : st.d + 1 < st.R - st.L
  · simp only [hd1, ↓reduceIte]
    have h02 : phase' ≠ 2 := by omega
    conv_lhs =>
      unfold baseAdvRank
      simp only [hs, ne_eq, not_true_eq_false, h02, ↓reduceIte]
    conv_rhs => rw [baseAdvRank_phase_lt_two hs hph_lt]
    have hsub : st.R - st.L - st.d + 1 = (st.R - st.L - (st.d + 1) + 1) + 1 := by omega
    have hmul : (st.R - st.L - st.d + 1) * (2 * (st.R - st.L + 2)) =
        (st.R - st.L - (st.d + 1) + 1) * (2 * (st.R - st.L + 2)) +
          2 * (st.R - st.L + 2) := by
      rw [hsub, Nat.add_mul, one_mul]
    have hremP : st.R - st.L + 2 ≤ (2 - st.phase) * (st.R - st.L + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [hmul, hph']
    omega
  · simp only [hd1, ↓reduceIte]
    conv_lhs =>
      unfold baseAdvRank
      simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
    conv_rhs => rw [baseAdvRank_phase_lt_two hs hph_lt]
    have hremD : st.R - st.L - st.d = 1 := by omega
    have hmul : (1 + 1) * (2 * (st.R - st.L + 2)) = 4 * (st.R - st.L + 2) := by ring
    rw [hremD, hmul]
    omega

private lemma baseAdvRank_lt_phase0 {B : Basis} {r : ℕ} (p : Program B r) {st : BaseLocalSt}
    (hs : st.status = 0) (hph0 : st.phase = 0)
    (hbad1 : ¬ (2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨
      (if st.phase = 2 then st.R - st.L else st.d) < st.stepIdx))
    (hbad2 : ¬ (st.phase ≠ 2 ∧ st.R - st.L ≤ st.d))
    (hlt : ¬ st.stepIdx < if st.phase = 2 then st.R - st.L else st.d) :
    baseAdvRank (baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d)) <
      baseAdvRank st := by
  have hph2 : st.phase ≠ 2 := by omega
  simp only [hph2, ↓reduceIte] at hbad1 hlt ⊢
  have hdD : st.d < st.R - st.L := by omega
  have hsi : st.stepIdx ≤ st.R - st.L := by omega
  dsimp only [baseAdvStepBody]
  simp only [hlt, ↓reduceIte, hph0]
  by_cases hfc : st.curCPU.faulted = true
  · simp only [hfc, ↓reduceIte]
    rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 2)]
    exact baseAdvRank_pos_of_zero hs
  · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
    by_cases hsq : (stepQueryTM p st.curCPU).isSome = true
    · simp only [hsq, ↓reduceIte]
      have h12 : (1 : ℕ) ≠ 2 := by decide
      conv_lhs =>
        unfold baseAdvRank
        simp only [hs, ne_eq, not_true_eq_false, h12, ↓reduceIte]
      conv_rhs => rw [baseAdvRank_phase_lt_two hs (by omega)]
      rw [hph0]
      omega
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
      exact baseAdvRank_lt_nextD hs (by omega) hsi hdD rfl

private lemma baseAdvRank_lt_phase1 {B : Basis} {r : ℕ} (p : Program B r) {st : BaseLocalSt}
    (hs : st.status = 0) (hph1 : st.phase = 1)
    (hbad1 : ¬ (2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨
      (if st.phase = 2 then st.R - st.L else st.d) < st.stepIdx))
    (hbad2 : ¬ (st.phase ≠ 2 ∧ st.R - st.L ≤ st.d))
    (hlt : ¬ st.stepIdx < if st.phase = 2 then st.R - st.L else st.d) :
    baseAdvRank (baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d)) <
      baseAdvRank st := by
  have hph2 : st.phase ≠ 2 := by omega
  simp only [hph2, ↓reduceIte] at hbad1 hlt ⊢
  have hdD : st.d < st.R - st.L := by omega
  have hsi : st.stepIdx ≤ st.R - st.L := by omega
  have h10 : (1 : ℕ) ≠ 0 := by decide
  dsimp only [baseAdvStepBody]
  simp only [hlt, ↓reduceIte, hph1, h10]
  by_cases hbad : (st.curCPU.faulted || st.curWrote) = true
  · simp only [hbad, ↓reduceIte]
    rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 2)]
    exact baseAdvRank_pos_of_zero hs
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    exact baseAdvRank_lt_nextD hs (by omega) hsi hdD rfl

private lemma baseAdvRank_lt {B : Basis} {r : ℕ} (p : Program B r) {st : BaseLocalSt}
    (hs : st.status = 0) :
    baseAdvRank (baseAdvStep p st) < baseAdvRank st := by
  unfold baseAdvStep
  dsimp only
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases hbad1 : 2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨
      (if st.phase = 2 then st.R - st.L else st.d) < st.stepIdx
  · simp only [hbad1, ↓reduceIte]
    rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 2)]
    exact baseAdvRank_pos_of_zero hs
  · simp only [hbad1, ↓reduceIte]
    by_cases hbad2 : st.phase ≠ 2 ∧ st.R - st.L ≤ st.d
    · simp only [hbad2, ↓reduceIte]
      rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 2)]
      exact baseAdvRank_pos_of_zero hs
    · simp only [hbad2, ↓reduceIte]
      by_cases hlt : st.stepIdx < if st.phase = 2 then st.R - st.L else st.d
      · exact baseAdvRank_lt_step p hs hlt hbad1 hbad2
      · by_cases hph0 : st.phase = 0
        · exact baseAdvRank_lt_phase0 p hs hph0 hbad1 hbad2 hlt
        · by_cases hph1 : st.phase = 1
          · exact baseAdvRank_lt_phase1 p hs hph1 hbad1 hbad2 hlt
          · have hph2 : st.phase = 2 := by omega
            have h20 : (2 : ℕ) ≠ 0 := by decide
            have h21 : (2 : ℕ) ≠ 1 := by decide
            simp only [hph2, ↓reduceIte] at hlt
            dsimp only [baseAdvStepBody]
            simp only [hlt, hph2, h20, h21, ↓reduceIte]
            by_cases hfc : st.curCPU.faulted = true
            · simp only [hfc, ↓reduceIte]
              rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 2)]
              exact baseAdvRank_pos_of_zero hs
            · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
              rw [baseAdvRank_of_ne_zero (Nat.succ_ne_zero 1)]
              exact baseAdvRank_pos_of_zero hs

private lemma baseAdvStep_exists_done {B : Basis} {r : ℕ} (p : Program B r) (st : BaseLocalSt) :
    ∃ n, baseAdvDone ((baseAdvStep p)^[n] st) = true ∧
      ∀ j < n, baseAdvDone ((baseAdvStep p)^[j] st) = false := by
  have h : ∀ rk st, baseAdvRank st ≤ rk →
      ∃ n, baseAdvDone ((baseAdvStep p)^[n] st) = true ∧
        ∀ j < n, baseAdvDone ((baseAdvStep p)^[j] st) = false := by
    intro rk
    induction rk with
    | zero =>
      intro st hrk
      have h0 : st.status ≠ 0 := by
        by_contra hst
        unfold baseAdvRank at hrk
        simp only [hst, ne_eq, not_true_eq_false, ↓reduceIte] at hrk
        split_ifs at hrk <;> omega
      exact ⟨0, by simp [baseAdvDone, h0], fun j hj => by omega⟩
    | succ rk ih =>
      intro st hrk
      by_cases hst : st.status = 0
      · have hlt := baseAdvRank_lt p hst
        obtain ⟨n, hn, hltj⟩ := ih (baseAdvStep p st) (by omega)
        refine ⟨n + 1, by rwa [Function.iterate_succ_apply], ?_⟩
        rintro (_ | j) hj
        · simp [baseAdvDone, hst]
        · rw [Function.iterate_succ_apply]
          exact hltj j (by omega)
      · exact ⟨0, by simp [baseAdvDone, hst], fun j hj => by omega⟩
  exact h (baseAdvRank st) st le_rfl

private structure BaseStBounded (r wM tpM valM pcM regM dropCap : ℕ) (σL₀ : TMCPU)
    (st : BaseLocalSt) : Prop where
  hw : st.w = wM
  htp : st.twoPowW = tpM
  hL : st.L ≤ valM
  hR : st.R ≤ valM
  htA : st.targetA ≤ valM
  hσL : st.σL = σL₀
  hd : st.d ≤ valM
  hsi : st.stepIdx ≤ valM
  hph : st.phase ≤ valM
  hst : st.status ≤ 3
  hqT : st.qTau ≤ valM
  hqA : st.qAddr ≤ valM
  hcv : st.curVal ≤ valM
  hca : st.chkAddr ≤ valM
  hcpc : st.curCPU.pc ≤ pcM
  hcreg : maxRegList st.curCPU.regs ≤ regM
  hcdrop : (encList encNat (st.curCPU.regs.drop r)).length ≤ dropCap

private lemma baseAdvStepBody_preserves_step {B : Basis} {r : ℕ} (p : Program B r)
    {wM tpM valM pcM regM dropCap : ℕ} {σL₀ : TMCPU}
    {st : BaseLocalSt} (h : BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st)
    (hbad1 : ¬ (2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨
      (if st.phase = 2 then st.R - st.L else st.d) < st.stepIdx))
    (hq : (stepQueryTM p st.curCPU).getD 0 ≤ valM)
    (hpc' : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.pc ≤ pcM)
    (hreg' : maxRegList (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.regs ≤ regM)
    (hdrop' : (encList encNat
      ((stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.regs.drop r)).length ≤ dropCap)
    (ha5 : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).2.val ≤ valM)
    (hlt : st.stepIdx < if st.phase = 2 then st.R - st.L else st.d) :
    BaseStBounded r wM tpM valM pcM regM dropCap σL₀
      (baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d)) := by
  have hstep_lt : st.stepIdx < st.R - st.L := by
    by_cases hph2 : st.phase = 2 <;> simp only [hph2, ↓reduceIte] at hlt <;> omega
  dsimp only [baseAdvStepBody]
  simp only [hlt, ↓reduceIte]
  by_cases hsq : (stepQueryTM p st.curCPU).isSome = true
  · simp only [hsq, ↓reduceIte]
    exact { h with
      hst := show 1 ≤ 3 by decide, hqT := by have := h.hR; dsimp only; omega, hqA := hq }
  · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
    by_cases hflt : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.faulted = true
    · simp only [hflt, ↓reduceIte]
      exact { h with hst := le_rfl }
    · simp only [hflt, Bool.false_eq_true, ↓reduceIte]
      refine { h with
        hsi := by have := h.hR; dsimp only; omega
        hcv := ?_
        hcpc := hpc', hcreg := hreg', hcdrop := hdrop' }
      dsimp only
      split_ifs <;> first | exact ha5 | exact h.hcv

private lemma baseAdvStepBody_preserves_phase {B : Basis} {r : ℕ} (p : Program B r)
    {wM tpM valM pcM regM dropCap : ℕ} {σL₀ : TMCPU}
    (hL : σL₀.pc ≤ pcM) (hLr : maxRegList σL₀.regs ≤ regM)
    (hLd : (encList encNat (σL₀.regs.drop r)).length ≤ dropCap)
    (h2v : 2 ≤ valM) {st : BaseLocalSt}
    (h : BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st)
    (hq : (stepQueryTM p st.curCPU).getD 0 ≤ valM)
    (hlt : ¬ st.stepIdx < if st.phase = 2 then st.R - st.L else st.d) :
    BaseStBounded r wM tpM valM pcM regM dropCap σL₀
      (baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d)) := by
  dsimp only [baseAdvStepBody]
  simp only [hlt, ↓reduceIte]
  by_cases hph0 : st.phase = 0
  · simp only [hph0, ↓reduceIte]
    by_cases hfc : st.curCPU.faulted = true
    · simp only [hfc, ↓reduceIte]
      exact { h with hph := Nat.zero_le _, hst := le_rfl }
    · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
      by_cases hsq : (stepQueryTM p st.curCPU).isSome = true
      · simp only [hsq, ↓reduceIte]
        exact { h with
          hsi := Nat.zero_le _, hph := by dsimp only; omega, hcv := Nat.zero_le _,
          hca := hq, hcpc := h.hσL ▸ hL, hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        by_cases hd1 : st.d + 1 < st.R - st.L
        · simp only [hd1, ↓reduceIte]
          exact { h with
            hd := by have := h.hR; dsimp only; omega, hsi := Nat.zero_le _,
            hph := Nat.zero_le _, hcv := Nat.zero_le _, hcpc := h.hσL ▸ hL,
            hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
        · simp only [hd1, ↓reduceIte]
          exact { h with
            hsi := Nat.zero_le _, hph := h2v, hcv := Nat.zero_le _, hca := h.htA,
            hcpc := h.hσL ▸ hL, hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
  · simp only [hph0, ↓reduceIte]
    by_cases hph1 : st.phase = 1
    · simp only [hph1, ↓reduceIte]
      by_cases hbad : (st.curCPU.faulted || st.curWrote) = true
      · simp only [hbad, ↓reduceIte]
        exact { h with hph := hph1 ▸ h.hph, hst := le_rfl }
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        by_cases hd1 : st.d + 1 < st.R - st.L
        · simp only [hd1, ↓reduceIte]
          exact { h with
            hd := by have := h.hR; dsimp only; omega, hsi := Nat.zero_le _,
            hph := Nat.zero_le _, hcv := Nat.zero_le _, hcpc := h.hσL ▸ hL,
            hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
        · simp only [hd1, ↓reduceIte]
          exact { h with
            hsi := Nat.zero_le _, hph := h2v, hcv := Nat.zero_le _, hca := h.htA,
            hcpc := h.hσL ▸ hL, hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
    · simp only [hph1, ↓reduceIte]
      by_cases hfc : st.curCPU.faulted = true
      · simp only [hfc, ↓reduceIte]
        exact { h with hst := le_rfl }
      · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
        exact { h with hst := show 2 ≤ 3 by decide }

private lemma baseAdvStep_preserves_bounded {B : Basis} {r : ℕ} (p : Program B r)
    {wM tpM valM pcM regM dropCap : ℕ} {σL₀ : TMCPU}
    (hL : σL₀.pc ≤ pcM) (hLr : maxRegList σL₀.regs ≤ regM)
    (hLd : (encList encNat (σL₀.regs.drop r)).length ≤ dropCap)
    (hpc : programPCBound p + regM + 1 ≤ pcM)
    (hreg : 2 ^ min wM tpM.size + maxConstProg p ≤ regM)
    (hval : regM ≤ valM) (h2v : 2 ≤ valM) :
    ∀ st, BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st →
      BaseStBounded r wM tpM valM pcM regM dropCap σL₀ (baseAdvStep p st) := by
  intro st h
  unfold baseAdvStep
  dsimp only
  by_cases h0 : st.status ≠ 0
  · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
    exact h
  · simp only [h0, ↓reduceIte]
    by_cases hbad1 : 2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨
        (if st.phase = 2 then st.R - st.L else st.d) < st.stepIdx
    · simp only [hbad1, ↓reduceIte]
      exact { h with hst := le_rfl }
    · simp only [hbad1, ↓reduceIte]
      by_cases hbad2 : st.phase ≠ 2 ∧ st.R - st.L ≤ st.d
      · have ht := eq_true hbad2
        simp only [ht, ↓reduceIte]
        exact { h with hst := le_rfl }
      · simp only [hbad2, ↓reduceIte]
        have hq := (stepQueryTM_bound p st.curCPU).trans (h.hcreg.trans hval)
        obtain ⟨a1, a2, a3, _, a5⟩ := stepAdvanceTMMin_bound (r := r) p st.w st.twoPowW st.curCPU
        have hpc' : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.pc ≤ pcM := by
          have := h.hcpc
          have := h.hcreg
          omega
        have hreg' :
            maxRegList (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.regs ≤ regM := by
          have hcreg := h.hcreg
          rw [h.hw, h.htp] at a2 ⊢
          set powW := 2 ^ min wM tpM.size
          omega
        have hdrop' :
            (encList encNat
              ((stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.regs.drop r)).length ≤
              dropCap := by
          rcases a3 with he | he
          · simp [he]
          · simpa [he] using h.hcdrop
        by_cases hlt : st.stepIdx < if st.phase = 2 then st.R - st.L else st.d
        · exact baseAdvStepBody_preserves_step p h hbad1 hq hpc' hreg' hdrop'
            (a5.trans (h.hcreg.trans hval)) hlt
        · exact baseAdvStepBody_preserves_phase p hL hLr hLd h2v h hq hlt

private lemma length_encBaseLocalSt_le (st : BaseLocalSt) :
    (encBaseLocalSt st).length ≤
      2 * ((encNat st.w).length + (encNat st.twoPowW).length + (encNat st.L).length +
        (encNat st.R).length + (encNat st.targetA).length + (encTMCPU st.σL).length +
        (encNat st.phase).length + (encNat st.d).length + (encNat st.stepIdx).length +
        (encTMCPU st.curCPU).length + 1 + (encNat st.curVal).length +
        (encNat st.chkAddr).length + (encNat st.status).length + (encNat st.qTau).length +
        (encNat st.qAddr).length + 8) := by
  enc_len [encBaseLocalSt_apply, encBaseLocalStFields]

private lemma length_encBaseLocalSt_of_bounded {r wM tpM valM pcM regM dropCap : ℕ}
    {σL₀ : TMCPU} {st : BaseLocalSt} (h : BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st) :
    (encBaseLocalSt st).length ≤
      64 * (r * (2 * (encNat regM).length + 1) + dropCap + (encTMCPU σL₀).length +
        (encNat pcM).length + (encNat valM).length + (encNat wM).length +
        (encNat tpM).length + 12) := by
  have hcur_len : (encTMCPU st.curCPU).length ≤
      8 * (r * (2 * (encNat regM).length + 1) + dropCap + (encNat pcM).length + 4) := by
    have h1' := length_encNat_mono h.hcpc
    have h2' := length_encList_nat_of_drop (fun v hv => (maxRegList_mem hv).trans h.hcreg)
      h.hcdrop
    enc_len [encTMCPU_apply, encTMCPUFields]
  have hs3 : (encNat st.status).length ≤ 2 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size h.hst).trans (by decide)
  have e1 := length_encNat_mono h.hL
  have e2 := length_encNat_mono h.hR
  have e3 := length_encNat_mono h.htA
  have e4 := length_encNat_mono h.hd
  have e5 := length_encNat_mono h.hsi
  have e6 := length_encNat_mono h.hph
  have e8 := length_encNat_mono h.hqT
  have e9 := length_encNat_mono h.hqA
  have e10 := length_encNat_mono h.hcv
  have e11 := length_encNat_mono h.hca
  have hbase := length_encBaseLocalSt_le st
  rw [h.hw, h.htp, h.hσL] at hbase
  omega

private lemma baseAdvStepBody_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (fun st : BaseLocalSt =>
        baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d))
      encBaseLocalSt encBaseLocalSt fun st => (encBaseLocalSt st).length := by
  have hq : ComputableInSpaceWithOutput (fun st : BaseLocalSt => stepQueryTM p st.curCPU)
      encBaseLocalSt (encSilentOption encNat) fun st => (encBaseLocalSt st).length :=
    budget_comp_linear (stepQueryTM_inSpace p) (encBaseLocalSt_curCPU_budget (budget_id (.refl _)))
  have hadv : ComputableInSpaceWithOutput
      (fun st : BaseLocalSt => stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0))
      encBaseLocalSt (encProd encTMCPU encWriteInfo) fun st => (encBaseLocalSt st).length := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    space
  have _ := hq
  have _ := hadv
  space [baseAdvStepBody]

private lemma baseAdvStep_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (baseAdvStep p) encBaseLocalSt encBaseLocalSt
      fun st => (encBaseLocalSt st).length := by
  have hbody := baseAdvStepBody_inSpace hB p
  have _ := hbody
  space [baseAdvStep]

private noncomputable def baseAdvRun {B : Basis} {r : ℕ} (p : Program B r) :
    (ℕ × ℕ) × HPVFrame → BaseLocalSt
  | ((w, twoPowW), f) =>
    let st0 : BaseLocalSt :=
      ⟨w, twoPowW, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
        f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩
    (baseAdvStep p)^[(Classical.choose (baseAdvStep_exists_done p st0))] st0

private lemma length_encNat_maxRegList_le (regs : List ℕ) :
    (encNat (maxRegList regs)).length ≤ (encList encNat regs).length := by
  by_cases hm : maxRegList regs = 0
  · simp [hm]
  · have hmem : maxRegList regs ∈ regs := by
      unfold maxRegList at hm ⊢
      suffices ∀ (l : List ℕ) (acc : ℕ),
          l.foldl max acc ≠ 0 → l.foldl max acc = acc ∨ l.foldl max acc ∈ l from
        (this regs 0 hm).elim (fun he => absurd he hm) id
      clear hm
      intro l
      induction l with
      | nil =>
        intro acc _
        exact Or.inl rfl
      | cons a rest ih =>
        intro acc hne
        rw [List.foldl_cons] at hne ⊢
        rcases ih (max acc a) hne with he | hm'
        · by_cases hle : acc ≤ a
          · rw [max_eq_right hle] at he ⊢
            rw [he]
            exact Or.inr List.mem_cons_self
          · rw [max_eq_left (by omega)] at he ⊢
            exact Or.inl he
        · exact Or.inr (List.mem_cons_of_mem _ hm')
    exact length_le_encList_of_mem encNat hmem

private lemma length_encTMCPU_sum_le_encHPVFrame (f : HPVFrame) :
    2 * (encTMCPU f.σL).length + 2 * (encTMCPU f.auxCPU).length ≤ (encHPVFrame f).length := by
  enc_len [encHPVFrame_apply, encHPVFrameFields]

private lemma length_encNat_add4_le (a b c d : ℕ) :
    (encNat (a + b + c + d)).length ≤
      (encNat a).length + (encNat b).length + (encNat c).length + (encNat d).length + 3 := by
  have h1 := length_encNat_add_le_add (a + b + c) d
  have h2 := length_encNat_add_le_add (a + b) c
  have h3 := length_encNat_add_le_add a b
  omega

private lemma length_encBaseSt_val_bound {B : Basis} {r : ℕ} (p : Program B r)
    (q : (ℕ × ℕ) × HPVFrame) :
    let regM := maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
      2 ^ min q.1.1 q.1.2.size + maxConstProg p
    let valM := q.2.L + q.2.R + q.2.targetA + q.2.subPhase + q.2.i + q.2.j +
      q.2.auxVal + q.2.q + regM + 2
    (encNat regM).length ≤
      (encTMCPU q.2.σL).length + (encTMCPU q.2.auxCPU).length + (encNat q.1.2).length +
        (encNat (maxConstProg p)).length + 4 ∧
    (encNat valM).length ≤
      9 * (encHPVFrame q.2).length + (encNat q.1.2).length +
        (encNat (maxConstProg p)).length + 17 := by
  dsimp only
  have hpow : (encNat (2 ^ min q.1.1 q.1.2.size)).length ≤ (encNat q.1.2).length + 1 := by
    rw [length_encNat_two_pow, length_encNat_eq_size]
    have := min_le_right q.1.1 q.1.2.size
    omega
  have hr1 := (length_encNat_maxRegList_le q.2.σL.regs).trans (encTMCPU_regs_length_le q.2.σL)
  have hr2 :=
    (length_encNat_maxRegList_le q.2.auxCPU.regs).trans (encTMCPU_regs_length_le q.2.auxCPU)
  have hreg0 := length_encNat_add4_le (maxRegList q.2.σL.regs) (maxRegList q.2.auxCPU.regs)
    (2 ^ min q.1.1 q.1.2.size) (maxConstProg p)
  have hreg : (encNat (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
      2 ^ min q.1.1 q.1.2.size + maxConstProg p)).length ≤
      (encTMCPU q.2.σL).length + (encTMCPU q.2.auxCPU).length + (encNat q.1.2).length +
        (encNat (maxConstProg p)).length + 4 := by omega
  have f1 := encHPVFrame_L_length_le q.2
  have f2 := encHPVFrame_R_length_le q.2
  have f3 := encHPVFrame_targetA_length_le q.2
  have f4 := encHPVFrame_subPhase_length_le q.2
  have f5 := encHPVFrame_i_length_le q.2
  have f6 := encHPVFrame_j_length_le q.2
  have f7 := encHPVFrame_auxVal_length_le q.2
  have f8 := encHPVFrame_q_length_le q.2
  have e12 : (encTMCPU q.2.σL).length + (encTMCPU q.2.auxCPU).length ≤
      (encHPVFrame q.2).length := by
    have := length_encTMCPU_sum_le_encHPVFrame q.2
    omega
  have h2_len : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
  have s0 := length_encNat_add4_le (q.2.L + q.2.R + q.2.targetA + q.2.subPhase +
    q.2.i + q.2.j + q.2.auxVal) q.2.q (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
      2 ^ min q.1.1 q.1.2.size + maxConstProg p) 2
  have s1 := length_encNat_add4_le (q.2.L + q.2.R + q.2.targetA + q.2.subPhase)
    q.2.i q.2.j q.2.auxVal
  have s2 := length_encNat_add4_le q.2.L q.2.R q.2.targetA q.2.subPhase
  exact ⟨hreg, by omega⟩

private lemma length_encBaseSt_linear_bound {B : Basis} {r : ℕ} (p : Program B r)
    (q : (ℕ × ℕ) × HPVFrame) :
    let regM := maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
      2 ^ min q.1.1 q.1.2.size + maxConstProg p
    let valM := q.2.L + q.2.R + q.2.targetA + q.2.subPhase + q.2.i + q.2.j +
      q.2.auxVal + q.2.q + regM + 2
    let pcM := q.2.σL.pc + q.2.auxCPU.pc + programPCBound p + regM + 1
    let dropCap := (encList encNat q.2.σL.regs).length + (encList encNat q.2.auxCPU.regs).length
    64 * (r * (2 * (encNat regM).length + 1) + dropCap + (encTMCPU q.2.σL).length +
        (encNat pcM).length + (encNat valM).length + (encNat q.1.1).length +
        (encNat q.1.2).length + 12) ≤
      64 * (r + 16) * (encProd (encProd encNat encNat) encHPVFrame q).length +
        64 * (r * (2 * (encNat (maxConstProg p)).length + 12) +
          (encNat (programPCBound p + 1)).length + 2 * (encNat (maxConstProg p)).length + 40) := by
  dsimp only
  obtain ⟨hreg, hval⟩ := length_encBaseSt_val_bound p q
  have hpc : (encNat (q.2.σL.pc + q.2.auxCPU.pc + programPCBound p +
      (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs + 2 ^ min q.1.1 q.1.2.size +
        maxConstProg p) + 1)).length ≤
      (encNat q.2.σL.pc).length + (encNat q.2.auxCPU.pc).length +
        (encNat (programPCBound p + 1)).length + (encTMCPU q.2.σL).length +
        (encTMCPU q.2.auxCPU).length + (encNat q.1.2).length +
        (encNat (maxConstProg p)).length + 8 := by
    have hsum : q.2.σL.pc + q.2.auxCPU.pc + programPCBound p +
        (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
          2 ^ min q.1.1 q.1.2.size + maxConstProg p) + 1 =
        q.2.σL.pc + q.2.auxCPU.pc + (programPCBound p + 1) +
        (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
          2 ^ min q.1.1 q.1.2.size + maxConstProg p) := by omega
    rw [hsum]
    have h1 := length_encNat_add4_le q.2.σL.pc q.2.auxCPU.pc (programPCBound p + 1)
      (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
        2 ^ min q.1.1 q.1.2.size + maxConstProg p)
    omega
  have es12 := length_encTMCPU_sum_le_encHPVFrame q.2
  have es1 := encHPVFrame_σL_length_le q.2
  have ep1 := encTMCPU_pc_length_le q.2.σL
  have ep2 := encTMCPU_pc_length_le q.2.auxCPU
  have er1 := encTMCPU_regs_length_le q.2.σL
  have er2 := encTMCPU_regs_length_le q.2.auxCPU
  have hr_reg : r * (2 * (encNat (maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
      2 ^ min q.1.1 q.1.2.size + maxConstProg p)).length + 1) ≤
      r * ((encProd (encProd encNat encNat) encHPVFrame q).length +
        2 * (encNat (maxConstProg p)).length + 12) := by
    refine Nat.mul_le_mul_left r ?_
    enc_len
  simp only [length_encProd] at hr_reg ⊢
  set base := 2 * (2 * (encNat q.1.1).length + 1 + (encNat q.1.2).length) + 1 +
    (encHPVFrame q.2).length
  have hexp1 : 64 * (r + 16) * base = 64 * (r * base) + 1024 * base := by ring
  have hexp2 : r * (base + 2 * (encNat (maxConstProg p)).length + 12) =
      r * base + r * (2 * (encNat (maxConstProg p)).length + 12) := by ring
  omega

private lemma baseAdvRun_inv {B : Basis} {r : ℕ} (p : Program B r) (q : (ℕ × ℕ) × HPVFrame)
    (j : ℕ) :
    let regM := maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs +
      2 ^ min q.1.1 q.1.2.size + maxConstProg p
    let valM := q.2.L + q.2.R + q.2.targetA + q.2.subPhase + q.2.i + q.2.j +
      q.2.auxVal + q.2.q + regM + 2
    let pcM := q.2.σL.pc + q.2.auxCPU.pc + programPCBound p + regM + 1
    let dropCap := (encList encNat q.2.σL.regs).length + (encList encNat q.2.auxCPU.regs).length
    let init : BaseLocalSt := ⟨q.1.1, q.1.2, q.2.L, q.2.R, q.2.targetA, q.2.σL, q.2.subPhase,
      q.2.i, q.2.j, q.2.auxCPU, q.2.auxBool, q.2.auxVal, q.2.q, 0, 0, 0⟩
    BaseStBounded r q.1.1 q.1.2 valM pcM regM dropCap q.2.σL ((baseAdvStep p)^[j] init) := by
  dsimp only
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply]
    generalize 2 ^ min q.1.1 q.1.2.size = powW
    refine {
      hw := rfl, htp := rfl, hL := by dsimp only; omega, hR := by dsimp only; omega,
      htA := by dsimp only; omega, hσL := rfl, hd := by dsimp only; omega,
      hsi := by dsimp only; omega, hph := by dsimp only; omega,
      hst := Nat.zero_le _, hqT := Nat.zero_le _, hqA := Nat.zero_le _,
      hcv := by dsimp only; omega, hca := by dsimp only; omega,
      hcpc := by dsimp only; omega, hcreg := by dsimp only; omega,
      hcdrop := ?_ }
    exact (length_encList_drop_le encNat q.2.auxCPU.regs r).trans (Nat.le_add_left _ _)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact baseAdvStep_preserves_bounded p
      (by generalize 2 ^ min q.1.1 q.1.2.size = powW; omega)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) le_rfl)))
      ((length_encList_drop_le encNat q.2.σL.regs r).trans (Nat.le_add_right _ _))
      (by generalize 2 ^ min q.1.1 q.1.2.size = powW; omega)
      (by generalize 2 ^ min q.1.1 q.1.2.size = powW; omega)
      (by generalize 2 ^ min q.1.1 q.1.2.size = powW; omega) (Nat.le_add_left 2 _) _ ih

private lemma baseAdvRun_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (baseAdvRun p)
      (encProd (encProd encNat encNat) encHPVFrame) encBaseLocalSt
      fun q => (encProd (encProd encNat encNat) encHPVFrame q).length := by
  let encIn := encProd (encProd encNat encNat) encHPVFrame
  let init (q : (ℕ × ℕ) × HPVFrame) : BaseLocalSt :=
    ⟨q.1.1, q.1.2, q.2.L, q.2.R, q.2.targetA, q.2.σL, q.2.subPhase, q.2.i, q.2.j,
      q.2.auxCPU, q.2.auxBool, q.2.auxVal, q.2.q, 0, 0, 0⟩
  let regM (q : (ℕ × ℕ) × HPVFrame) : ℕ :=
    maxRegList q.2.σL.regs + maxRegList q.2.auxCPU.regs + 2 ^ min q.1.1 q.1.2.size + maxConstProg p
  let valM (q : (ℕ × ℕ) × HPVFrame) : ℕ :=
    q.2.L + q.2.R + q.2.targetA + q.2.subPhase + q.2.i + q.2.j + q.2.auxVal + q.2.q + regM q + 2
  let pcM (q : (ℕ × ℕ) × HPVFrame) : ℕ :=
    q.2.σL.pc + q.2.auxCPU.pc + programPCBound p + regM q + 1
  let dropCap (q : (ℕ × ℕ) × HPVFrame) : ℕ :=
    (encList encNat q.2.σL.regs).length + (encList encNat q.2.auxCPU.regs).length
  let B (q : (ℕ × ℕ) × HPVFrame) : ℕ :=
    64 * (r * (2 * (encNat (regM q)).length + 1) + dropCap q + (encTMCPU q.2.σL).length +
      (encNat (pcM q)).length + (encNat (valM q)).length + (encNat q.1.1).length +
      (encNat q.1.2).length + 12)
  have hinit : ComputableInSpaceWithOutput init encIn encBaseLocalSt fun q => (encIn q).length := by
    space [init]
  have hdone : ComputableInSpaceWithOutput baseAdvDone encBaseLocalSt encBool
      fun st => (encBaseLocalSt st).length := by
    space [baseAdvDone]
  have hlen (q : (ℕ × ℕ) × HPVFrame) (j : ℕ)
      (_ : j ≤ Classical.choose (baseAdvStep_exists_done p (init q))) :
      (encBaseLocalSt ((baseAdvStep p)^[j] (init q))).length ≤ B q :=
    length_encBaseLocalSt_of_bounded (baseAdvRun_inv p q j)
  have hit := iterateUntil hinit (baseAdvStep_inSpace hB p) hdone
    (Q := fun q => B q + B q)
    (fun q => (Classical.choose_spec (baseAdvStep_exists_done p (init q))).1)
    (fun q => (Classical.choose_spec (baseAdvStep_exists_done p (init q))).2)
    (fun q j hj => Nat.add_le_add (hlen q j hj) (hlen q j hj))
    hlen
  refine (hit.of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl).weaken (.of_le_linear (192 * (r + 16) + 1)
    (192 * (r * (2 * (encNat (maxConstProg p)).length + 12) +
      (encNat (programPCBound p + 1)).length + 2 * (encNat (maxConstProg p)).length + 40))
    fun q => ?_)
  set c := r * (2 * (encNat (maxConstProg p)).length + 12) +
    (encNat (programPCBound p + 1)).length + 2 * (encNat (maxConstProg p)).length + 40
  have hb1 : B q ≤ 64 * (r + 16) * (encIn q).length + 64 * c := length_encBaseSt_linear_bound p q
  have hexp1 : (192 * (r + 16) + 1) * (encIn q).length =
      3 * (64 * (r + 16) * (encIn q).length) + (encIn q).length := by ring
  have hexp2 : 192 * c = 3 * (64 * c) := by ring
  generalize B q = bq at hb1 ⊢
  generalize (encIn q).length = eLen at hb1 hexp1 ⊢
  omega

/-! ### Local `iterateUntil` helper 2: `oracleScanRun` -/

private structure OracleScanSt where
  tau : ℕ
  addr : ℕ
  twoPowW : ℕ
  remL : List HPVFrame
  curIdx : ℕ
  done : Bool
  ans : Option ℕ

private instance : Inhabited OracleScanSt :=
  ⟨⟨0, 0, 0, [], 0, false, none⟩⟩

private enc_structure encOracleScanSt : OracleScanSt where
  tau : encNat,
  addr : encNat,
  twoPowW : encNat,
  remL : (encList encHPVFrame),
  curIdx : encNat,
  done : encBool,
  ans : (encSilentOption encNat)

private def oracleScanStep (st : OracleScanSt) : OracleScanSt :=
  if st.done then st
  else if st.remL.isEmpty then { st with done := true, ans := none }
  else
    let g := st.remL.headD default
    if g.kind = 3 then
      let jmp := min (g.i + 1) st.remL.tail.length
      { st with remL := st.remL.tail.drop (g.i + 1), curIdx := st.curIdx + jmp + 1 }
    else if !g.layerActive then { st with remL := st.remL.tail, curIdx := st.curIdx + 1 }
    else if g.kind = 2 then
      let lk := codeLookup g.R st.twoPowW g.i g.code st.tau
      if lk.isSome then { st with done := true, ans := lk }
      else if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
        { st with done := true, ans := some g.mw.val }
      else { st with remL := st.remL.tail, curIdx := st.curIdx + 1 }
    else if g.kind = 1 then
      if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
        { st with done := true, ans := some g.mw.val }
      else { st with done := true, ans := none }
    else { st with remL := st.remL.tail, curIdx := st.curIdx + 1 }

private lemma codeLookup_le_code (hi V : ℕ) :
    ∀ M code tau v, codeLookup hi V M code tau = some v → v ≤ code := by
  intro M
  induction M with
  | zero =>
    intro code tau v h
    cases h
  | succ M ih =>
    intro code tau v h
    simp only [codeLookup] at h
    split_ifs at h with hhit
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact (Nat.mod_le _ _).trans (Nat.mod_le _ _)
    · exact (ih _ _ _ h).trans (Nat.div_le_self _ _)

private lemma length_encNat_le_encHPVFrame_code (g : HPVFrame) :
    (encNat g.code).length ≤ (encHPVFrame g).length ∧
      (encNat g.mw.val).length ≤ (encHPVFrame g).length := by
  have hc := encHPVFrame_code_length_le g
  have hm := (encWriteInfo_val_length_le g.mw).trans (encHPVFrame_mw_length_le g)
  exact ⟨hc, hm⟩

private lemma oracleScanStep_inSpace :
    ComputableInSpaceWithOutput oracleScanStep encOracleScanSt encOracleScanSt
      fun st => (encOracleScanSt st).length := by
  have hid := budget_id (enc := encOracleScanSt) (.refl _)
  have hg :
    ComputableInSpaceWithOutput (fun st => st.remL.headD default) encOracleScanSt encHPVFrame
      fun st => (encOracleScanSt st).length :=
    budget_headD default (encOracleScanSt_remL_budget hid)
  have hlk_arg : ComputableInSpaceWithOutput
      (fun st : OracleScanSt =>
        (((st.remL.headD default).R, st.twoPowW),
          ((st.remL.headD default).i, (st.remL.headD default).code, st.tau)))
      encOracleScanSt
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))
      fun st => (encOracleScanSt st).length := by
    have _ := hg
    space
  have hlk : ComputableInSpaceWithOutput
      (fun st : OracleScanSt =>
        codeLookup (st.remL.headD default).R st.twoPowW (st.remL.headD default).i
          (st.remL.headD default).code st.tau)
      encOracleScanSt (encSilentOption encNat) fun st => (encOracleScanSt st).length :=
    budget_comp_linear codeLookup_inSpace hlk_arg
  have _ := hlk
  space [oracleScanStep]

private lemma oracleScan_cons_spec {rem0 : List HPVFrame}
    {st : OracleScanSt} {g : HPVFrame} {rest : List HPVFrame}
    (hd : st.done ≠ true) (hrem : st.remL = g :: rest)
    (hlen : (encList encHPVFrame st.remL).length ≤ (encList encHPVFrame rem0).length) :
    if (oracleScanStep st).done then
      ((oracleScanStep st).ans.elim 0 (fun v => (encNat v).length)) ≤
        (encList encHPVFrame rem0).length ∧
      (oracleScanStep st).remL = st.remL ∧ (oracleScanStep st).curIdx = st.curIdx
    else
      ((oracleScanStep st).remL = rest.drop (g.i + 1) ∧
        (oracleScanStep st).curIdx = st.curIdx + min (g.i + 1) rest.length + 1 ∧
        (oracleScanStep st).ans = st.ans) ∨
      ((oracleScanStep st).remL = rest ∧ (oracleScanStep st).curIdx = st.curIdx + 1 ∧
        (oracleScanStep st).ans = st.ans) := by
  have hmem_g : (encHPVFrame g).length ≤ (encList encHPVFrame rem0).length :=
    (hrem ▸ length_le_encList_of_mem encHPVFrame List.mem_cons_self).trans hlen
  have hstep : oracleScanStep st =
      if g.kind = 3 then
        { st with remL := rest.drop (g.i + 1), curIdx := st.curIdx + min (g.i + 1) rest.length + 1 }
      else if !g.layerActive then { st with remL := rest, curIdx := st.curIdx + 1 }
      else if g.kind = 2 then
        let lk := codeLookup g.R st.twoPowW g.i g.code st.tau
        if lk.isSome then { st with done := true, ans := lk }
        else if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
          { st with done := true, ans := some g.mw.val }
        else { st with remL := rest, curIdx := st.curIdx + 1 }
      else if g.kind = 1 then
        if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
          { st with done := true, ans := some g.mw.val }
        else { st with done := true, ans := none }
      else { st with remL := rest, curIdx := st.curIdx + 1 } := by
    unfold oracleScanStep
    rw [ite_eq_right hd, ite_eq_right (by simp [hrem]), hrem]
    rfl
  rw [hstep]
  have hrfl : ¬ (st.done = true) := hd
  by_cases h3 : g.kind = 3
  · rw [ite_eq_left h3]
    dsimp only
    rw [ite_eq_right hrfl]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · by_cases hact : (!g.layerActive) = true
    · rw [ite_eq_right h3, ite_eq_left hact]
      dsimp only
      rw [ite_eq_right hrfl]
      exact Or.inr ⟨rfl, rfl, rfl⟩
    · by_cases h2 : g.kind = 2
      · simp only [↓reduceIte, hact, h2]
        cases hlk : codeLookup g.R st.twoPowW g.i g.code st.tau with
        | some v =>
          simp only [Option.isSome_some, ↓reduceIte]
          exact ⟨((length_encNat_mono (codeLookup_le_code _ _ _ _ _ _ hlk)).trans
            (length_encNat_le_encHPVFrame_code g).1).trans hmem_g, rfl, rfl⟩
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          by_cases hmw2 : (g.mw.hasWrite && decide (st.addr = g.mw.addr)) = true
          · simp only [hmw2, ↓reduceIte]
            exact ⟨(length_encNat_le_encHPVFrame_code g).2.trans hmem_g, rfl, rfl⟩
          · simp only [hmw2, hrfl]
            exact Or.inr ⟨rfl, rfl, rfl⟩
      · by_cases h1 : g.kind = 1
        · simp only [↓reduceIte, hact, h1]
          by_cases hmw1 : (g.mw.hasWrite && decide (st.addr = g.mw.addr)) = true
          · simp only [hmw1, ↓reduceIte]
            exact ⟨(length_encNat_le_encHPVFrame_code g).2.trans hmem_g, rfl, rfl⟩
          · simp only [hmw1]
            exact ⟨Nat.zero_le _, rfl, rfl⟩
        · simp only [h3, ↓reduceIte, hact, h2, h1, hrfl]
          exact Or.inr ⟨rfl, rfl, rfl⟩

private lemma oracleScan_cons_step {idx0 : ℕ} {rem0 : List HPVFrame}
    {st : OracleScanSt} {g : HPVFrame} {rest : List HPVFrame} {k : ℕ}
    (hd : st.done ≠ true) (hrem : st.remL = g :: rest) (hk : st.remL.length ≤ k + 1)
    (hidx : st.curIdx + st.remL.length ≤ idx0 + rem0.length)
    (hlen : (encList encHPVFrame st.remL).length ≤ (encList encHPVFrame rem0).length)
    (hans : st.ans.elim 0 (fun v => (encNat v).length) ≤ (encList encHPVFrame rem0).length)
    (hdone' : (oracleScanStep st).done ≠ true) :
    (oracleScanStep st).remL.length ≤ k ∧
    (oracleScanStep st).curIdx + (oracleScanStep st).remL.length ≤ idx0 + rem0.length ∧
    (encList encHPVFrame (oracleScanStep st).remL).length ≤ (encList encHPVFrame rem0).length ∧
    (oracleScanStep st).ans.elim 0 (fun v => (encNat v).length) ≤
      (encList encHPVFrame rem0).length ∧
    (oracleScanStep st).remL.length < st.remL.length := by
  have hdrop_le (m : ℕ) : (encList encHPVFrame (rest.drop m)).length ≤
      (encList encHPVFrame rem0).length := by
    have hrest_le : (encList encHPVFrame rest).length ≤ (encList encHPVFrame rem0).length := by
      rw [hrem, ← List.singleton_append (x := g) (l := rest), encList_append,
        List.length_append] at hlen
      omega
    exact (length_encList_drop_le encHPVFrame rest m).trans hrest_le
  simp only [hrem, List.length_cons] at hk hidx ⊢
  have hsp := oracleScan_cons_spec hd hrem hlen
  rw [ite_eq_right hdone'] at hsp
  rcases hsp with ⟨hr, hc, ha⟩ | ⟨hr, hc, ha⟩
  · rw [hr, hc, ha]
    simp only [List.length_drop]
    have hm1 : min (g.i + 1) rest.length ≤ g.i + 1 := min_le_left _ _
    have hm2 : min (g.i + 1) rest.length ≤ rest.length := min_le_right _ _
    exact ⟨by omega, by omega, hdrop_le _, hans, by omega⟩
  · rw [hr, hc, ha]
    exact ⟨by omega, by omega, hdrop_le 0, hans, by omega⟩

private lemma oracleScanStep_iterate_nil (idx0 : ℕ) (rem0 : List HPVFrame) (st : OracleScanSt)
    (hrem : st.remL = []) (hidx : st.curIdx + st.remL.length ≤ idx0 + rem0.length)
    (hlen : (encList encHPVFrame st.remL).length ≤ (encList encHPVFrame rem0).length)
    (hans : (st.ans.elim 0 (fun v => (encNat v).length)) ≤ (encList encHPVFrame rem0).length) :
    ∃ n ≤ st.remL.length + 1,
      (oracleScanStep^[n] st).done = true ∧
      (∀ j < n, (oracleScanStep^[j] st).done = false) ∧
      ∀ j ≤ n,
        (oracleScanStep^[j] st).curIdx ≤ idx0 + rem0.length ∧
        (encList encHPVFrame (oracleScanStep^[j] st).remL).length ≤
          (encList encHPVFrame rem0).length ∧
        ((oracleScanStep^[j] st).ans.elim 0 (fun v => (encNat v).length)) ≤
          (encList encHPVFrame rem0).length := by
  by_cases hd : st.done = true
  · exact ⟨0, Nat.zero_le _, hd, fun j hj => by omega, fun j hj => by
      obtain rfl : j = 0 := by omega
      dsimp only [Function.iterate_zero_apply]
      exact ⟨by omega, hlen, hans⟩⟩
  · have hst1 : oracleScanStep st = { st with done := true, ans := none } := by
      simp [oracleScanStep, hd, hrem]
    refine ⟨1, by simp [hrem], by simp [hst1],
      fun j hj => by
        obtain rfl : j = 0 := by omega
        exact Bool.eq_false_iff.mpr hd,
      fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj0
    · simpa only [Function.iterate_one, hst1] using ⟨by omega, hlen, Nat.zero_le _⟩
    · obtain rfl : j = 0 := by omega
      dsimp only [Function.iterate_zero_apply]
      exact ⟨by omega, hlen, hans⟩

private lemma oracleScanStep_iterate_aux (idx0 : ℕ) (rem0 : List HPVFrame) :
    ∀ (k : ℕ) (st : OracleScanSt), st.remL.length ≤ k →
      st.curIdx + st.remL.length ≤ idx0 + rem0.length →
      (encList encHPVFrame st.remL).length ≤ (encList encHPVFrame rem0).length →
      (st.ans.elim 0 (fun v => (encNat v).length)) ≤ (encList encHPVFrame rem0).length →
      ∃ n ≤ st.remL.length + 1,
        (oracleScanStep^[n] st).done = true ∧
        (∀ j < n, (oracleScanStep^[j] st).done = false) ∧
        ∀ j ≤ n,
          (oracleScanStep^[j] st).curIdx ≤ idx0 + rem0.length ∧
          (encList encHPVFrame (oracleScanStep^[j] st).remL).length ≤
            (encList encHPVFrame rem0).length ∧
          ((oracleScanStep^[j] st).ans.elim 0 (fun v => (encNat v).length)) ≤
            (encList encHPVFrame rem0).length := by
  intro k
  induction k with
  | zero =>
    intro st hk hidx hlen hans
    exact oracleScanStep_iterate_nil idx0 rem0 st
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)) hidx hlen hans
  | succ k ih =>
    intro st hk hidx hlen hans
    by_cases hd : st.done = true
    · exact ⟨0, Nat.zero_le _, hd, fun j hj => by omega, fun j hj => by
        obtain rfl : j = 0 := by omega
        dsimp only [Function.iterate_zero_apply]
        exact ⟨by omega, hlen, hans⟩⟩
    cases hrem : st.remL with
    | nil => simpa only [hrem] using oracleScanStep_iterate_nil idx0 rem0 st hrem hidx hlen hans
    | cons g rest =>
      by_cases hdone' : (oracleScanStep st).done = true
      · have hsp := oracleScan_cons_spec hd hrem hlen
        rw [ite_eq_left hdone'] at hsp
        obtain ⟨hans', hsr, hsi⟩ := hsp
        refine ⟨1, by simp, hdone',
          fun j hj => by
            obtain rfl : j = 0 := by omega
            exact Bool.eq_false_iff.mpr hd,
          fun j hj => ?_⟩
        rcases eq_or_lt_of_le hj with rfl | hj0
        · simpa only [Function.iterate_one, hsr, hsi] using ⟨by omega, hlen, hans'⟩
        · obtain rfl : j = 0 := by omega
          dsimp only [Function.iterate_zero_apply]
          exact ⟨by omega, hlen, hans⟩
      · have hnext := oracleScan_cons_step hd hrem hk hidx hlen hans hdone'
        obtain ⟨n, hn, hdn, hlt, hbnd⟩ :=
          ih (oracleScanStep st) hnext.1 hnext.2.1 hnext.2.2.1 hnext.2.2.2.1
        have hlen_lt : (oracleScanStep st).remL.length < st.remL.length := hnext.2.2.2.2
        rw [hrem] at hlen_lt
        refine ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply], ?_, fun j hj => ?_⟩
        · rintro (_ | j) hj'
          · exact Bool.eq_false_iff.mpr hd
          · rw [Function.iterate_succ_apply]
            exact hlt j (by omega)
        · rcases j with _ | j
          · dsimp only [Function.iterate_zero_apply]
            exact ⟨by omega, hlen, hans⟩
          · rw [Function.iterate_succ_apply]
            exact hbnd j (by omega)

private lemma oracleScanStep_iterate (tau addr twoPowW : ℕ) (rem0 : List HPVFrame) (idx0 : ℕ) :
    let st0 : OracleScanSt := ⟨tau, addr, twoPowW, rem0, idx0, false, none⟩
    ∃ n ≤ rem0.length + 1,
      (oracleScanStep^[n] st0).done = true ∧
      (∀ j < n, (oracleScanStep^[j] st0).done = false) ∧
      ∀ j ≤ n,
        (oracleScanStep^[j] st0).curIdx ≤ idx0 + rem0.length ∧
        (encList encHPVFrame (oracleScanStep^[j] st0).remL).length ≤
          (encList encHPVFrame rem0).length ∧
        ((oracleScanStep^[j] st0).ans.elim 0 (fun v => (encNat v).length)) ≤
          (encList encHPVFrame rem0).length :=
  oracleScanStep_iterate_aux idx0 rem0 rem0.length ⟨tau, addr, twoPowW, rem0, idx0, false, none⟩
    le_rfl le_rfl le_rfl (by simp)

private noncomputable def oracleScanRun (tau addr twoPowW : ℕ) (rem0 : List HPVFrame) (idx0 : ℕ) :
    OracleScanSt :=
  let st0 : OracleScanSt := ⟨tau, addr, twoPowW, rem0, idx0, false, none⟩
  (oracleScanStep^[Classical.choose (oracleScanStep_iterate tau addr twoPowW rem0 idx0)]) st0

private lemma oracleScanStep_ite_params {P : Prop} [Decidable P] {a b : OracleScanSt}
    {t ad tp : ℕ}
    (ha : a.tau = t ∧ a.addr = ad ∧ a.twoPowW = tp)
    (hb : b.tau = t ∧ b.addr = ad ∧ b.twoPowW = tp) :
    (if P then a else b).tau = t ∧
    (if P then a else b).addr = ad ∧
    (if P then a else b).twoPowW = tp := by
  by_cases h : P <;> simp only [h, ↓reduceIte] <;> assumption

private lemma oracleScanStep_params (st : OracleScanSt) :
    (oracleScanStep st).tau = st.tau ∧
    (oracleScanStep st).addr = st.addr ∧
    (oracleScanStep st).twoPowW = st.twoPowW := by
  unfold oracleScanStep
  dsimp only
  exact oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ <|
    oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ <|
    oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ <|
    oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ <|
    oracleScanStep_ite_params
      (oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ <|
        oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩) <|
    oracleScanStep_ite_params
      (oracleScanStep_ite_params ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
      ⟨rfl, rfl, rfl⟩

private lemma oracleScanStep_preserves_params (tau addr twoPowW : ℕ) (rem0 : List HPVFrame)
    (idx0 j : ℕ) :
    let st := oracleScanStep^[j] ⟨tau, addr, twoPowW, rem0, idx0, false, none⟩
    st.tau = tau ∧ st.addr = addr ∧ st.twoPowW = twoPowW := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply']
    have hs := oracleScanStep_params
      (oracleScanStep^[j] ⟨tau, addr, twoPowW, rem0, idx0, false, none⟩)
    exact ⟨hs.1.trans h1, hs.2.1.trans h2, hs.2.2.trans h3⟩

private lemma oracleScanRun_hlen (q : ((ℕ × ℕ) × ℕ) × (List HPVFrame × ℕ)) (j : ℕ)
    (hj : j ≤ Classical.choose (oracleScanStep_iterate q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)) :
    (encOracleScanSt (oracleScanStep^[j]
      ⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1, q.2.2, false, none⟩)).length ≤
      32 * ((encProd (encProd (encProd encNat encNat) encNat)
        (encProd (encList encHPVFrame) encNat) q).length + 1) := by
  obtain ⟨_, _, _, hbnd⟩ := Classical.choose_spec
    (oracleScanStep_iterate q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
  obtain ⟨hidx, hrem, hans⟩ := hbnd j hj
  obtain ⟨htau, haddr, htp⟩ := oracleScanStep_preserves_params q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 j
  have hrl : q.2.1.length ≤ (encList encHPVFrame q.2.1).length := by
    rw [length_encList]
    clear hidx hrem hans
    induction q.2.1 with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hidx_len :
      (encNat (oracleScanStep^[j]
        ⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1, q.2.2, false, none⟩).curIdx).length ≤
      (encNat q.2.2).length + (encList encHPVFrame q.2.1).length + 1 := by
    have hll := length_encNat_le_self q.2.1.length
    exact (length_encNat_mono hidx).trans
      ((length_encNat_add_le_add q.2.2 q.2.1.length).trans (by omega))
  have hans_len : (encSilentOption encNat (oracleScanStep^[j]
        (⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1, q.2.2, false, none⟩ : OracleScanSt)).ans).length ≤
      (encList encHPVFrame q.2.1).length + 1 := by
    cases ha : (oracleScanStep^[j] ⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1, q.2.2, false, none⟩).ans with
    | none => simp
    | some v =>
      simp only [ha, Option.elim_some] at hans
      simp only [encSilentOption_some, List.length_cons]
      omega
  enc_len [encOracleScanSt_apply, encOracleScanStFields, htau, haddr, htp]

private lemma oracleScanRun_inSpace :
    ComputableInSpaceWithOutput
      (fun q : ((ℕ × ℕ) × ℕ) × (List HPVFrame × ℕ) =>
        oracleScanRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd (encList encHPVFrame) encNat))
      encOracleScanSt
      fun q => (encProd (encProd (encProd encNat encNat) encNat)
        (encProd (encList encHPVFrame) encNat) q).length := by
  let encIn :=
    encProd (encProd (encProd encNat encNat) encNat) (encProd (encList encHPVFrame) encNat)
  let init (q : ((ℕ × ℕ) × ℕ) × (List HPVFrame × ℕ)) : OracleScanSt :=
    ⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1, q.2.2, false, none⟩
  have hinit : ComputableInSpaceWithOutput init encIn encOracleScanSt fun q => (encIn q).length :=
    by
    space [init]
  have hdone : ComputableInSpaceWithOutput OracleScanSt.done encOracleScanSt encBool
      fun st => (encOracleScanSt st).length := by space
  have hspec := fun q : ((ℕ × ℕ) × ℕ) × (List HPVFrame × ℕ) =>
    oracleScanStep_iterate q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2
  let B (q : ((ℕ × ℕ) × ℕ) × (List HPVFrame × ℕ)) := 32 * ((encIn q).length + 1)
  have hit := iterateUntil hinit oracleScanStep_inSpace hdone
    (Q := fun q => B q + B q)
    (B := B)
    (fun q => (Classical.choose_spec (hspec q)).2.1)
    (fun q => (Classical.choose_spec (hspec q)).2.2.1)
    (fun q j hj => Nat.add_le_add (oracleScanRun_hlen q j hj) (oracleScanRun_hlen q j hj))
    (fun q j hj => oracleScanRun_hlen q j hj)
  exact (hit.of_enc_eq fun _ => rfl).weaken (.of_le_linear 128 128 fun q => by
    dsimp only [B, encIn]
    omega)

/-! ### Local `iterateUntil` helper 3: `nextCodeRun` -/

private structure NextCodeSt where
  hi : ℕ
  twoPowW : ℕ
  M : ℕ
  lo : ℕ
  bound : ℕ
  code : ℕ

private instance : Inhabited NextCodeSt :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

private enc_structure encNextCodeSt : NextCodeSt where
  hi : encNat,
  twoPowW : encNat,
  M : encNat,
  lo : encNat,
  bound : encNat,
  code : encNat

private def nextCodeDone (st : NextCodeSt) : Bool :=
  decide (st.bound ≤ st.code) || codeStrictInc st.hi st.twoPowW st.M st.code st.lo

private def nextCodeStep (st : NextCodeSt) : NextCodeSt :=
  if nextCodeDone st then st else { st with code := st.code + 1 }

private lemma nextCodeStep_iterate (hi twoPowW M lo bound code0 : ℕ) :
    let st0 : NextCodeSt := ⟨hi, twoPowW, M, lo, bound, code0⟩
    ∃ n ≤ bound - code0,
      nextCodeDone (nextCodeStep^[n] st0) = true ∧
      (∀ j < n, nextCodeDone (nextCodeStep^[j] st0) = false) ∧
      ∀ j ≤ n,
        (nextCodeStep^[j] st0).hi = hi ∧ (nextCodeStep^[j] st0).twoPowW = twoPowW ∧
        (nextCodeStep^[j] st0).M = M ∧ (nextCodeStep^[j] st0).lo = lo ∧
        (nextCodeStep^[j] st0).bound = bound ∧
        (nextCodeStep^[j] st0).code ≤ max code0 bound := by
  intro st0
  suffices ∀ rem code, bound ≤ code + rem →
      ∃ n ≤ rem,
        nextCodeDone (nextCodeStep^[n] ⟨hi, twoPowW, M, lo, bound, code⟩) = true ∧
        (∀ j < n, nextCodeDone (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩) = false) ∧
        ∀ j ≤ n,
          (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩).hi = hi ∧
          (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩).twoPowW = twoPowW ∧
          (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩).M = M ∧
          (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩).lo = lo ∧
          (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩).bound = bound ∧
          (nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code⟩).code ≤ max code bound from
    this (bound - code0) code0 (by omega)
  intro rem
  induction rem with
  | zero =>
    intro code hc
    have hdn : nextCodeDone ⟨hi, twoPowW, M, lo, bound, code⟩ = true := by
      simp [nextCodeDone, show bound ≤ code by omega]
    exact ⟨0, le_rfl, hdn, fun j hj => by omega, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact ⟨rfl, rfl, rfl, rfl, rfl, le_max_left _ _⟩⟩
  | succ rem ih =>
    intro code hc
    set s0 : NextCodeSt := ⟨hi, twoPowW, M, lo, bound, code⟩
    by_cases hdn : nextCodeDone s0 = true
    · exact ⟨0, Nat.zero_le _, hdn, fun j hj => by omega, fun j hj => by
        obtain rfl : j = 0 := by omega
        exact ⟨rfl, rfl, rfl, rfl, rfl, le_max_left _ _⟩⟩
    · have hlt_b : code < bound := by
        by_contra hge
        have hb : s0.bound ≤ s0.code := by
          dsimp only [s0]
          omega
        exact hdn (by simp [nextCodeDone, hb])
      have hs1 : nextCodeStep s0 = ⟨hi, twoPowW, M, lo, bound, code + 1⟩ := by
        simp [nextCodeStep, s0, hdn]
      obtain ⟨n, hn, hd', hlt', hbnd⟩ := ih (code + 1) (by omega)
      refine ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply, hs1], ?_, fun j hj => ?_⟩
      · rintro (_ | j) hj'
        · exact Bool.eq_false_iff.mpr hdn
        · rw [Function.iterate_succ_apply, hs1]
          exact hlt' j (by omega)
      · rcases j with _ | j
        · exact ⟨rfl, rfl, rfl, rfl, rfl, le_max_left _ _⟩
        · rw [Function.iterate_succ_apply, hs1]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbnd j (by omega)
          exact ⟨h1, h2, h3, h4, h5, h6.trans (by omega)⟩

private abbrev NextCodeArgs := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ

private abbrev encNextCodeArgs : NextCodeArgs ↪ List Bool :=
  encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat

private def NextCodeSt.initial (hi twoPowW M lo code0 : ℕ) : NextCodeSt where
  hi := hi
  twoPowW := twoPowW
  M := M
  lo := lo
  bound := (hi * twoPowW) ^ M
  code := code0

-- Decode the left-associated product only at the boundary of the space certificate.
private def nextCodeInitial (q : NextCodeArgs) : NextCodeSt :=
  NextCodeSt.initial q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2

private noncomputable def nextCodeSteps (st : NextCodeSt) : ℕ :=
  Classical.choose (nextCodeStep_iterate st.hi st.twoPowW st.M st.lo st.bound st.code)

private noncomputable def nextCodeRun (hi twoPowW M lo code0 : ℕ) : NextCodeSt :=
  let st := NextCodeSt.initial hi twoPowW M lo code0
  (nextCodeStep^[nextCodeSteps st]) st

private lemma nextCodeDone_inSpace :
    ComputableInSpaceWithOutput nextCodeDone encNextCodeSt encBool fun st =>
      (encNextCodeSt st).length := by
  have harg : ComputableInSpaceWithOutput
      (fun st : NextCodeSt => ((st.hi, st.twoPowW), (st.M, st.code, st.lo)))
      encNextCodeSt
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))
      fun st => (encNextCodeSt st).length := by
    space
  have hsc : ComputableInSpaceWithOutput
      (fun st : NextCodeSt => codeStrictInc st.hi st.twoPowW st.M st.code st.lo)
      encNextCodeSt encBool fun st => (encNextCodeSt st).length :=
    budget_comp_linear codeStrictInc_inSpace harg
  have _ := hsc
  space [nextCodeDone]

private lemma nextCodeStep_inSpace :
    ComputableInSpaceWithOutput nextCodeStep encNextCodeSt encNextCodeSt
      fun st => (encNextCodeSt st).length := by
  have _ := nextCodeDone_inSpace
  space [nextCodeStep]

private lemma nextCodeRun_hlen (q : NextCodeArgs) (j : ℕ)
    (hj : j ≤ nextCodeSteps (nextCodeInitial q)) :
    let st := nextCodeInitial q
    (encNextCodeSt (nextCodeStep^[j] st)).length ≤
      32 * ((st.M + 1) * ((encNat st.hi).length + (encNat st.twoPowW).length + 2) +
        (encNextCodeArgs q).length + 1) := by
  rcases q with ⟨⟨⟨⟨hi, twoPowW⟩, M⟩, lo⟩, code0⟩
  dsimp only [nextCodeInitial, NextCodeSt.initial, encNextCodeArgs]
  let st0 := NextCodeSt.initial hi twoPowW M lo code0
  obtain ⟨_, _, _, hbnd⟩ := Classical.choose_spec
    (nextCodeStep_iterate hi twoPowW M lo ((hi * twoPowW) ^ M) code0)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbnd j hj
  have hpow_len : (encNat ((hi * twoPowW) ^ M)).length ≤
      M * ((encNat hi).length + (encNat twoPowW).length) + 1 := by
    have hp := length_encNat_pow_le (hi * twoPowW) M
    have hm := length_encNat_mul_le hi twoPowW
    exact hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) 1)
  have hcode_len : (encNat (nextCodeStep^[j] st0).code).length ≤
      (encNat code0).length + (encNat ((hi * twoPowW) ^ M)).length := by
    refine (length_encNat_mono h6).trans ?_
    rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
    rcases le_total code0 ((hi * twoPowW) ^ M) with hle | hle
    · rw [max_eq_right hle]
      omega
    · rw [max_eq_left hle]
      omega
  dsimp only [st0, NextCodeSt.initial] at hcode_len
  simp only [encNextCodeSt_apply, encNextCodeStFields, length_encProd]
  rw [h1, h2, h3, h4, h5]
  have hmul : M * ((encNat hi).length + (encNat twoPowW).length) ≤
      (M + 1) * ((encNat hi).length + (encNat twoPowW).length + 2) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right _ _)
  omega

private lemma nextCodeRun_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => nextCodeRun q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat)
      encNextCodeSt
      fun q => (q.1.1.2 + 1) * ((encNat q.1.1.1.1).length + (encNat q.1.1.1.2).length + 2) +
        (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat q).length := by
  let encIn := encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat
  let S (q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :=
    (q.1.1.2 + 1) * ((encNat q.1.1.1.1).length + (encNat q.1.1.1.2).length + 2) + (encIn q).length
  have hS : (fun q => (encIn q).length) ≼ S := .of_le fun _ => Nat.le_add_left _ _
  have hid := budget_id hS
  have hbase := budget_natMul (fst' (fst' (fst' (fst' hid)))) (snd' (fst' (fst' (fst' hid))))
  have hexp := snd' (fst' (fst' hid))
  have hpow :
    ComputableInSpaceWithOutput (fun q => (q.1.1.1.1 * q.1.1.1.2) ^ q.1.1.2) encIn encNat S := by
    refine budget_natPow_variable hbase hexp (.of_le_linear 4 4 fun q => ?_)
    have hmul := length_encNat_mul_le q.1.1.1.1 q.1.1.1.2
    have hM : (encNat q.1.1.2).length ≤ (encIn q).length := by
      enc_len [encIn]
    dsimp only [S]
    have hmul1 : (q.1.1.2 + 1) * (encNat (q.1.1.1.1 * q.1.1.1.2)).length ≤
        (q.1.1.2 + 1) * ((encNat q.1.1.1.1).length + (encNat q.1.1.1.2).length + 2) :=
      Nat.mul_le_mul_left _ (hmul.trans (Nat.le_add_right _ _))
    have hmul2 : q.1.1.2 * (encNat (q.1.1.1.1 * q.1.1.1.2)).length ≤
        (q.1.1.2 + 1) * (encNat (q.1.1.1.1 * q.1.1.1.2)).length :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  have hp0 := budget_prod hid hpow
  have hmk : ComputableInSpaceWithOutput
      (fun x : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        (⟨x.1.1.1.1.1, x.1.1.1.1.2, x.1.1.1.2, x.1.1.2, x.2, x.1.2⟩ : NextCodeSt))
      (encProd encIn encNat) encNextCodeSt fun x => (encProd encIn encNat x).length := by
    space
  have hinit := budget_comp_linear hmk hp0
  have hspec := fun q : NextCodeArgs =>
    let st := nextCodeInitial q
    nextCodeStep_iterate st.hi st.twoPowW st.M st.lo st.bound st.code
  let B (q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :=
    32 * ((q.1.1.2 + 1) * ((encNat q.1.1.1.1).length + (encNat q.1.1.1.2).length + 2) +
      (encIn q).length + 1)
  have hit := iterateUntil hinit nextCodeStep_inSpace nextCodeDone_inSpace
    (Q := fun q => B q + B q)
    (B := B)
    (fun q => (Classical.choose_spec (hspec q)).2.1)
    (fun q => (Classical.choose_spec (hspec q)).2.2.1)
    (fun q j hj => Nat.add_le_add (nextCodeRun_hlen q j hj) (nextCodeRun_hlen q j hj))
    (fun q j hj => nextCodeRun_hlen q j hj)
  exact (hit.of_enc_eq fun _ => rfl).weaken (.of_le_linear 128 128 fun q => by
    dsimp only [B, S, encIn]
    omega)

/-! ### Recursive body `hpvBody` and its `ComputableInSpaceWithOutput` certificate -/

/-- Initialize a `tryC2` frame from a failing `base` frame. -/
@[expose] def tryC2Init (f : HPVFrame) : HPVFrame :=
  { f with
    kind := 1, layerActive := false, subPhase := 0, i := 0, j := 0, code := 0, q := 0,
    auxCPU := TMCPU.defaultCPU, mw := WriteInfo.none, auxVal := 0, auxBool := false }

/-- Initialize a `tryC1` frame from a failing `tryC2` frame. -/
@[expose] def tryC1Init (f : HPVFrame) : HPVFrame :=
  { f with
    kind := 2, layerActive := false, subPhase := 0, i := 0, j := 0, code := 0, q := 0,
    auxCPU := TMCPU.defaultCPU, mw := WriteInfo.none, auxVal := 0, auxBool := false }

/-- Enter `tryC1` search if `L + 2 ≤ R` and `4 ≤ budget`, else fail. -/
@[expose] def tryC1Start (f : HPVFrame) (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if f.L + 2 ≤ f.R ∧ 4 ≤ f.budget then
    (.inl (tryC1Init f, evalFrame f.L f.L 0 (f.budget - 2) f.σL), s)
  else (.inr HPVRet.fail, s)

/-- Enter `tryC2` search if `L + 2 ≤ R` and `6 ≤ budget`, else fall back to `tryC1Start`. -/
@[expose] def tryC2Start (f : HPVFrame) (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if f.L + 2 ≤ f.R ∧ 6 ≤ f.budget then
    (.inl (tryC2Init f, evalFrame f.L f.L 0 2 f.σL), s)
  else tryC1Start f s

private def baseFinish (f : HPVFrame) (s : ℕ × ℕ)
    (st : BaseLocalSt) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if st.status = 1 then
    (.inl ({ f with
        subPhase := st.phase, i := st.d, j := st.stepIdx,
        auxCPU := st.curCPU, auxBool := st.curWrote, auxVal := st.curVal, q := st.chkAddr },
      oracleFrame st.qTau st.qAddr 0), s)
  else if st.status = 2 then
    (.inr ⟨true, st.curWrote, st.curVal, st.curCPU⟩, s)
  else tryC2Start f s

/-- Run Base Mode's `baseAdvRun` loop from local state frame `f` while preserving header `f0`. -/
noncomputable def baseRun {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ) :
    ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  baseFinish f0 s (baseAdvRun p (s, f))

/-- Dispatch step for Base Mode (`kind = 0`). -/
@[expose] noncomputable def baseBody {B : Basis} {r : ℕ} (p : Program B r)
    (c : HPVFrame × Option HPVRet)
    (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let f := c.1
  if c.2.isSome then
    let ret := c.2.getD HPVRet.fail
    let adv := stepAdvanceTMMin p (s, f.auxCPU, ret.val)
    if adv.1.faulted then tryC2Start f s
    else
      let addrT := if f.subPhase = 2 then f.targetA else f.q
      let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
      let f' := { f with
        j := f.j + 1, auxCPU := adv.1,
        auxBool := if hit then true else f.auxBool,
        auxVal := if hit then adv.2.val else f.auxVal }
      baseRun p f f' s
  else if f.R ≤ f.L then
    (.inr (if f.σL.faulted then HPVRet.fail else ⟨true, false, 0, f.σL⟩), s)
  else if f.budget < 2 then
    (.inr HPVRet.fail, s)
  else
    let f0 := { f with
      subPhase := 0, i := 0, j := 0, auxCPU := f.σL, auxBool := false, auxVal := 0, q := 0 }
    baseRun p f f0 s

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
noncomputable def tryC1StartCode (f : HPVFrame) (s : ℕ × ℕ) (σMid1 : TMCPU) (mw : WriteInfo)
    (startCode : ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let tMid := f.L + f.j
  let Bchild := f.budget - 2 - f.i
  let ncs := if f.kind = 2 then nextCodeRun f.R s.2 f.i (tMid + 1) startCode else default
  if ncs.bound ≤ ncs.code then tryC1Next f s
  else if f.R ≤ tMid + 1 then
    (.inl ({ f with
        layerActive := true, subPhase := 6, code := ncs.code, q := 0,
        auxCPU := σMid1, mw := mw },
      evalFrame (tMid + 1) f.R f.targetA Bchild σMid1), s)
  else
    (.inl ({ f with
        layerActive := true, subPhase := 3, code := ncs.code, q := 0,
        auxCPU := σMid1, mw := mw },
      evalFrame (tMid + 1) (tMid + 1) 0 Bchild σMid1), s)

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
@[expose] noncomputable def tryC1Mid {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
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
@[expose] noncomputable def tryC1Verify {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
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
@[expose] noncomputable def tryC1Body {B : Basis} {r : ℕ} (p : Program B r)
    (c : HPVFrame × Option HPVRet)
    (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if c.1.kind = 2 then
    let f := c.1
    let ret := c.2.getD HPVRet.fail
    if f.subPhase < 3 then tryC1Mid p f s ret else tryC1Verify p f s ret
  else (.inr HPVRet.fail, s)

private def oracleScanFinish (L targetA : ℕ) (s : ℕ × ℕ) (memVal : ℕ)
    (st : OracleScanSt) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  if st.ans.isSome then (.inr ⟨true, true, st.ans.getD 0, TMCPU.defaultCPU⟩, s)
  else if st.remL.isEmpty then (.inr ⟨true, true, memVal, TMCPU.defaultCPU⟩, s)
  else
    let g := st.remL.headD default
    (.inl (oracleFrame L targetA st.curIdx,
      evalFrame g.L (g.L + g.j) targetA (g.i + 2) g.σL), s)

/-- Run the stack-scanning oracle loop from waiting stack suffix `l.drop k` at index `k`. -/
noncomputable def oracleDispatch (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool)
    (l : List HPVFrame) (k : ℕ) :
    ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  oracleScanFinish tau addr s (initMem x addr) (oracleScanRun tau addr s.2 (l.drop k) k)

private noncomputable def oracleBody (c : HPVFrame × Option HPVRet) (l : List HPVFrame) (s : ℕ × ℕ)
    (x : List Bool) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let f := c.1
  if c.2.isSome then
    let r1 := c.2.getD HPVRet.fail
    if r1.wrote then (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, s)
    else oracleDispatch f.L f.targetA s x l (f.i + 1)
  else
    oracleDispatch f.L f.targetA s x l 0

/-- Single-step explicit-stack body implementing `evalHPV` and `oracleHPV` for `recWithRuns`. -/
noncomputable def hpvBody {B : Basis} {r : ℕ} (p : Program B r) :
    (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) →
    ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)
  | (((c, l), s), a) =>
    if c.1.kind = 0 then baseBody p c s
    else if c.1.kind = 1 then tryC2Body p c s
    else if c.1.kind = 2 then tryC1Body p c s
    else if c.1.kind = 3 then oracleBody c l s a.1
    else (.inr HPVRet.fail, s)

/-! ### `ComputableInSpaceWithOutput` certificate for `hpvBody` -/

private lemma hpvBodyRegCov :
    CoversContext
      (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat))
      (encProd encBits encNat) hpvBodyBudget :=
  .of_le fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by
    dsimp only [hpvBodyBudget]
    omega

private lemma tryC1Start_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC1Start q.1.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  space [tryC1Start, tryC1Init, evalFrame, HPVRet.fail, TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC2Start_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC2Start q.1.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  have _ := tryC1Start_inSpace
  space [tryC2Start, tryC2Init, evalFrame, TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC2Next_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC2Next q.1.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  have _ := tryC1Start_inSpace
  space [tryC2Next, evalFrame]

private lemma baseFinish_inSpace
    (st : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) → BaseLocalSt)
    (hst : ComputableInSpaceWithOutput st
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encBaseLocalSt hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q => baseFinish q.1.1.1.1 q.1.2 (st q))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  have _ := hst
  have _ := tryC2Start_inSpace
  space [baseFinish, oracleFrame, TMCPU.defaultCPU, WriteInfo.none]

private lemma baseBody_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        baseBody p q.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have hadv : ComputableInSpaceWithOutput
      (fun q => stepAdvanceTMMin p (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val))
      encIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    have _ := hregs
    space [HPVRet.fail]
  have hrun : ComputableInSpaceWithOutput
      (fun q => baseAdvRun p (q.1.2, { q.1.1.1.1 with
        j := q.1.1.1.1.j + 1
        auxCPU := (stepAdvanceTMMin p (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val)).1
        auxBool := if (stepAdvanceTMMin p
              (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val)).2.hasWrite &&
            decide ((stepAdvanceTMMin p
                (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val)).2.addr =
              if q.1.1.1.1.subPhase = 2 then q.1.1.1.1.targetA else q.1.1.1.1.q) then
            true else q.1.1.1.1.auxBool
        auxVal := if (stepAdvanceTMMin p
              (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val)).2.hasWrite &&
            decide ((stepAdvanceTMMin p
                (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val)).2.addr =
              if q.1.1.1.1.subPhase = 2 then q.1.1.1.1.targetA else q.1.1.1.1.q) then
            (stepAdvanceTMMin p
              (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val)).2.val
          else q.1.1.1.1.auxVal }))
      encIn encBaseLocalSt hpvBodyBudget := by
    refine budget_comp_linear (baseAdvRun_inSpace hB p) ?_
    have _ := hregs
    have _ := hadv
    space [HPVRet.fail]
  have hrun0 : ComputableInSpaceWithOutput
      (fun q => baseAdvRun p (q.1.2, { q.1.1.1.1 with
        subPhase := 0, i := 0, j := 0, auxCPU := q.1.1.1.1.σL,
        auxBool := false, auxVal := 0, q := 0 }))
      encIn encBaseLocalSt hpvBodyBudget := by
    refine budget_comp_linear (baseAdvRun_inSpace hB p) ?_
    have _ := hregs
    space
  have hf1 := baseFinish_inSpace _ hrun
  have hf0 := baseFinish_inSpace _ hrun0
  have _ := hregs
  have _ := hadv
  have _ := hf1
  have _ := hf0
  have _ := tryC2Start_inSpace
  space [baseBody, baseRun, HPVRet.fail]

private lemma bodyStepHelpers_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
      (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
    ComputableInSpaceWithOutput (fun q => stepQueryTM p (q.1.1.1.2.getD HPVRet.fail).endCPU)
      encIn (encSilentOption encNat) hpvBodyBudget ∧
    ComputableInSpaceWithOutput
      (fun q => stepAdvanceTMMin p (q.1.2, (q.1.1.1.2.getD HPVRet.fail).endCPU, 0))
      encIn (encProd encTMCPU encWriteInfo) hpvBodyBudget ∧
    ComputableInSpaceWithOutput (fun q =>
        stepAdvanceTMMin p (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val))
      encIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have hsq : ComputableInSpaceWithOutput
      (fun q => stepQueryTM p (q.1.1.1.2.getD HPVRet.fail).endCPU)
      encIn (encSilentOption encNat) hpvBodyBudget := by
    refine budget_comp_linear (stepQueryTM_inSpace p) ?_
    have _ := hregs
    space [HPVRet.fail]
  have hadv1 : ComputableInSpaceWithOutput
      (fun q => stepAdvanceTMMin p (q.1.2, (q.1.1.1.2.getD HPVRet.fail).endCPU, 0))
      encIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    have _ := hregs
    space [HPVRet.fail]
  have hadv2 : ComputableInSpaceWithOutput
      (fun q => stepAdvanceTMMin p (q.1.2, q.1.1.1.1.auxCPU, (q.1.1.1.2.getD HPVRet.fail).val))
      encIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    have _ := hregs
    space [HPVRet.fail]
  exact ⟨hsq, hadv1, hadv2⟩

private lemma tryC2Body_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC2Body p q.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hregs := budget_registers hpvBodyRegCov
  obtain ⟨hsq, hadv1, hadv2⟩ := bodyStepHelpers_inSpace hB p
  have _ := hregs
  have _ := hsq
  have _ := hadv1
  have _ := hadv2
  have _ := tryC2Next_inSpace
  space [tryC2Body, combineRet, evalFrame, oracleFrame, HPVRet.fail, TMCPU.defaultCPU,
    WriteInfo.none]

private lemma nextCodeRunGuarded_inSpace
    (startCode : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) → ℕ)
    (hs : ComputableInSpaceWithOutput startCode
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        if q.1.1.1.1.kind = 2 then
          nextCodeRun q.1.1.1.1.R q.1.2.2 q.1.1.1.1.i (q.1.1.1.1.L + q.1.1.1.1.j + 1) (startCode q)
        else default)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNextCodeSt hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  let encArgs := encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  let args (q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ)) :=
    ((((q.1.1.1.1.R, q.1.2.2), q.1.1.1.1.i), q.1.1.1.1.L + q.1.1.1.1.j + 1), startCode q)
  have hargs : ComputableInSpaceWithOutput args encIn encArgs hpvBodyBudget := by
    have _ := hregs
    have _ := hs
    space [args]
  obtain ⟨ca, hca⟩ := hargs.length_le
  have hraw := nextCodeRun_inSpace.comp hargs
  have hc : ComputableInSpaceWithOutput (fun q => decide (q.1.1.1.1.kind = 2))
      encIn encBool hpvBodyBudget := by
    have _ := hregs
    space
  refine ((hc.ite hraw
      (budget_const (encB := encNextCodeSt) (Bs := fun _ => 0) default)).of_enc_eq fun q => by
    simp only [decide_eq_true_eq, args]).weaken ⟨ca + 3, fun q => ?_⟩
  have hle := hca q
  by_cases hk : q.1.1.1.1.kind = 2
  · have hex : (q.1.1.1.1.i + 1) * ((encNat q.1.1.1.1.R).length + (encNat q.1.2.2).length + 2) ≤
        hpvBodyBudget q := by
      rcases q with ⟨⟨⟨_, _⟩, _⟩, _⟩
      dsimp only [hpvBodyBudget, frameExtra]
      rw [ite_eq_left hk]
      omega
    simp only [hk, decide_eq_true_eq, ↓reduceIte]
    dsimp only [args, encArgs] at hle ⊢
    rw [Nat.add_mul ca 3]
    omega
  · have hdk : decide (q.1.1.1.1.kind = 2) = false := decide_eq_false hk
    simp only [hdk, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_mul]
    omega

private lemma tryC1Next_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC1Next q.1.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  space [tryC1Next, evalFrame, HPVRet.fail]

private lemma tryC1Mid_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        if q.1.1.1.1.kind = 2 then
          tryC1Mid p q.1.1.1.1 q.1.2 (q.1.1.1.2.getD HPVRet.fail)
        else (.inr HPVRet.fail, q.1.2))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  obtain ⟨hsq, hadv1, hadv2⟩ := bodyStepHelpers_inSpace hB p
  have hnc := nextCodeRunGuarded_inSpace (fun _ => 0) (budget_const 0)
  have _ := hregs
  have _ := hsq
  have _ := hadv1
  have _ := hadv2
  have _ := hnc
  have _ := tryC1Next_inSpace
  space [tryC1Mid, tryC1StartCode, evalFrame, oracleFrame, HPVRet.fail,
    TMCPU.defaultCPU, WriteInfo.none]

private lemma tryC1NextQ_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC1NextQ q.1.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  space [tryC1NextQ, evalFrame]

private lemma tryC1Verify_lk_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        codeLookup q.1.1.1.1.R q.1.2.2 q.1.1.1.1.i q.1.1.1.1.code
          (q.1.1.1.1.L + q.1.1.1.1.j + 1 + q.1.1.1.1.q))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encSilentOption encNat) hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  exact budget_comp_linear codeLookup_inSpace (f := fun q : (((HPVFrame × Option HPVRet) ×
      List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) => ((q.1.1.1.1.R, q.1.2.2),
    (q.1.1.1.1.i, q.1.1.1.1.code, q.1.1.1.1.L + q.1.1.1.1.j + 1 + q.1.1.1.1.q))) <| by
    have _ := hregs
    space

private lemma tryC1StartCode_c1_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC1StartCode q.1.1.1.1 q.1.2 q.1.1.1.1.auxCPU q.1.1.1.1.mw (q.1.1.1.1.code + 1))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have hnc := nextCodeRunGuarded_inSpace (fun q => q.1.1.1.1.code + 1) <| by
    have _ := hregs
    space
  have _ := hregs
  have _ := hnc
  have _ := tryC1Next_inSpace
  space [tryC1StartCode, evalFrame]

private lemma tryC1Verify_sub34_inSpace {B : Basis} {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        let f := q.1.1.1.1
        let ret := q.1.1.1.2.getD HPVRet.fail
        let tau2 := f.L + f.j + 1 + f.q
        let lk := codeLookup f.R q.1.2.2 f.i f.code tau2
        if f.subPhase = 3 then
          if !ret.ok || ret.endCPU.faulted then tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
          else if (stepQueryTM p ret.endCPU).isSome then
            (.inl
              ({ f with
                  layerActive := true, subPhase := 4,
                  auxVal := (stepQueryTM p ret.endCPU).getD 0 },
                evalFrame (f.L + f.j + 1) tau2 ((stepQueryTM p ret.endCPU).getD 0)
                  (f.budget - 2 - f.i) f.auxCPU),
              q.1.2)
          else if lk.isNone then tryC1NextQ f q.1.2
          else tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
        else
          if !ret.ok then tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
          else if ret.wrote || (f.mw.hasWrite && decide (f.auxVal = f.mw.addr)) then
            if lk.isNone then tryC1NextQ f q.1.2
            else tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
          else
            (.inl ({ f with layerActive := false, subPhase := 5 },
              evalFrame f.L (f.L + f.j) f.auxVal (f.budget - 2 - f.i) f.σL), q.1.2))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have hsq :
    ComputableInSpaceWithOutput (fun q => stepQueryTM p (q.1.1.1.2.getD HPVRet.fail).endCPU)
      encIn (encSilentOption encNat) hpvBodyBudget := by
    refine budget_comp_linear (stepQueryTM_inSpace p) ?_
    have _ := hregs
    space [HPVRet.fail]
  have hlk := tryC1Verify_lk_inSpace
  have hsc := tryC1StartCode_c1_inSpace
  have htnq := tryC1NextQ_inSpace
  have h3 : ComputableInSpaceWithOutput (fun q =>
      let f := q.1.1.1.1; let ret := q.1.1.1.2.getD HPVRet.fail
      let tau2 := f.L + f.j + 1 + f.q
      if !ret.ok || ret.endCPU.faulted then tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
      else if (stepQueryTM p ret.endCPU).isSome then
        (.inl
          ({ f with
              layerActive := true, subPhase := 4,
              auxVal := (stepQueryTM p ret.endCPU).getD 0 },
            evalFrame (f.L + f.j + 1) tau2 ((stepQueryTM p ret.endCPU).getD 0)
              (f.budget - 2 - f.i) f.auxCPU),
          q.1.2)
      else if (codeLookup f.R q.1.2.2 f.i f.code tau2).isNone then tryC1NextQ f q.1.2
      else tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)) encIn
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
    have _ := hregs
    have _ := hsq
    have _ := hlk
    have _ := hsc
    have _ := htnq
    space [evalFrame, HPVRet.fail]
  have h4 : ComputableInSpaceWithOutput (fun q =>
      let f := q.1.1.1.1; let ret := q.1.1.1.2.getD HPVRet.fail
      let lk := codeLookup f.R q.1.2.2 f.i f.code (f.L + f.j + 1 + f.q)
      if !ret.ok then tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
      else if ret.wrote || (f.mw.hasWrite && decide (f.auxVal = f.mw.addr)) then
        if lk.isNone then tryC1NextQ f q.1.2 else tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
      else
        (.inl ({ f with layerActive := false, subPhase := 5 },
          evalFrame f.L (f.L + f.j) f.auxVal (f.budget - 2 - f.i) f.σL), q.1.2))
      encIn (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
    have _ := hregs
    have _ := hlk
    have _ := hsc
    have _ := htnq
    space [evalFrame, HPVRet.fail]
  have hc3 : ComputableInSpaceWithOutput (fun q => decide (q.1.1.1.1.subPhase = 3))
      encIn encBool hpvBodyBudget := by
    have _ := hregs
    space
  refine ((budget_ite hc3 h3 h4).of_enc_eq fun q => ?_)
  by_cases hs3 : q.1.1.1.1.subPhase = 3
  · simp [hs3]
  · simp [hs3]

private lemma tryC1Verify_inSpace {B : Basis} {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        if q.1.1.1.1.kind = 2 then
          tryC1Verify p q.1.1.1.1 q.1.2 (q.1.1.1.2.getD HPVRet.fail)
        else (.inr HPVRet.fail, q.1.2))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  let encOut := encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat)
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have hlk := tryC1Verify_lk_inSpace
  have hsc := tryC1StartCode_c1_inSpace
  have htnq := tryC1NextQ_inSpace
  have h34 := tryC1Verify_sub34_inSpace p
  have h5 : ComputableInSpaceWithOutput (fun q =>
      let f := q.1.1.1.1; let ret := q.1.1.1.2.getD HPVRet.fail
      let lk := codeLookup f.R q.1.2.2 f.i f.code (f.L + f.j + 1 + f.q)
      if !ret.ok then tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)
      else if decide (lk = if ret.wrote then some ret.val else none) then tryC1NextQ f q.1.2
      else tryC1StartCode f q.1.2 f.auxCPU f.mw (f.code + 1)) encIn encOut hpvBodyBudget := by
    have _ := hregs
    have _ := hlk
    have _ := hsc
    have _ := htnq
    space [HPVRet.fail]
  have h6e : ComputableInSpaceWithOutput (fun q =>
      let f := q.1.1.1.1; let ret := q.1.1.1.2.getD HPVRet.fail
      if f.subPhase = 6 then
        combineRet f q.1.2 (fun f' s' => tryC1StartCode f' s' f'.auxCPU f'.mw (f'.code + 1))
          7 (f.budget - 2 - f.i) ret
      else (.inr ⟨true, ret.wrote, ret.val, f.auxCPU⟩, q.1.2)) encIn encOut hpvBodyBudget := by
    have _ := hregs
    have _ := hsc
    space [combineRet, evalFrame, HPVRet.fail]
  have hck : ComputableInSpaceWithOutput (fun q => decide (q.1.1.1.1.kind = 2))
      encIn encBool hpvBodyBudget := by
    have _ := hregs
    space
  have h34c : ComputableInSpaceWithOutput (fun q => decide (q.1.1.1.1.subPhase = 3) ||
      decide (q.1.1.1.1.subPhase = 4)) encIn encBool hpvBodyBudget := by
    have _ := hregs
    space
  have hc5 : ComputableInSpaceWithOutput (fun q => decide (q.1.1.1.1.subPhase = 5))
      encIn encBool hpvBodyBudget := by
    have _ := hregs
    space
  have hnone : ComputableInSpaceWithOutput (fun q => (.inr HPVRet.fail, q.1.2))
      encIn encOut hpvBodyBudget := by
    have _ := hregs
    space [HPVRet.fail]
  refine (budget_ite hck (budget_ite h34c h34 (budget_ite hc5 h5 h6e)) hnone).of_enc_eq fun q => ?_
  by_cases hk : q.1.1.1.1.kind = 2
  · by_cases hs3 : q.1.1.1.1.subPhase = 3
    · simp [hk, hs3, tryC1Verify]
    · by_cases hs4 : q.1.1.1.1.subPhase = 4
      · simp [hk, hs4, tryC1Verify]
      · by_cases hs5 : q.1.1.1.1.subPhase = 5
        · simp [hk, hs5, tryC1Verify]
        · by_cases hs6 : q.1.1.1.1.subPhase = 6
          · simp [hk, hs6, tryC1Verify]
          · simp [hk, hs3, hs4, hs5, hs6, tryC1Verify]
  · simp [hk]

private lemma tryC1Body_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        tryC1Body p q.1.1.1 q.1.2)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have hm := tryC1Mid_inSpace hB p
  have hv := tryC1Verify_inSpace p
  have hc : ComputableInSpaceWithOutput (fun q => decide (q.1.1.1.1.subPhase < 3))
      encIn encBool hpvBodyBudget := by
    have _ := hregs
    space
  refine ((budget_ite hc hm hv).of_enc_eq fun q => ?_)
  dsimp only [tryC1Body]
  by_cases hk : q.1.1.1.1.kind = 2
  · by_cases hs : q.1.1.1.1.subPhase < 3 <;> simp [hk, hs]
  · simp [hk]

private lemma oracleScanFinish_inSpace :
    ComputableInSpaceWithOutput
      (fun p : ((((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × ℕ) ×
        OracleScanSt =>
        oracleScanFinish p.1.1.1.1.1.L p.1.1.1.1.1.targetA p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) encNat) encOracleScanSt)
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      fun p => (encProd (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) encNat) encOracleScanSt p).length := by
  let encMid := encProd (encProd (encProd (encProd
      (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
    (encProd encNat encNat)) encNat) encOracleScanSt
  have hid := budget_id (enc := encMid) (.refl _)
  have hst : ComputableInSpaceWithOutput
      (fun p : ((((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × ℕ) ×
        OracleScanSt => p.2)
      encMid encOracleScanSt fun p => (encMid p).length :=
    snd _ _
  have hg : ComputableInSpaceWithOutput
      (fun p : ((((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × ℕ) ×
        OracleScanSt => p.2.remL.headD default)
      encMid encHPVFrame fun p => (encMid p).length :=
    budget_headD default (encOracleScanSt_remL_budget hst)
  have _ := hid
  have _ := hg
  space [oracleScanFinish, oracleFrame, evalFrame, TMCPU.defaultCPU]

private lemma oracleInitMem_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        initMem q.2.1 q.1.1.1.1.targetA)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNat hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have htA : ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        q.1.1.1.1.targetA)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNat hpvBodyBudget :=
    encHPVFrame_targetA_budget (fst' (fst' (fst' hregs)))
  refine budget_let (S := fun a => Nat.log2 (encProd encBits encNat a).length)
    htA initMem_ctx_inSpace hpvBodyRegCov ?_
  exact .of_le fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by
    dsimp only [hpvBodyBudget]
    omega

private lemma oracleScanArg_inSpace
    (k : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) → ℕ)
    (hk : ComputableInSpaceWithOutput k
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q => (((q.1.1.1.1.L, q.1.1.1.1.targetA), q.1.2.2), (q.1.1.2.drop (k q), k q)))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encProd (encProd encNat encNat) encNat) (encProd (encList encHPVFrame) encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have h1 := fst' hregs
  have hf := fst' (fst' h1)
  have hl := snd' h1
  have hL := encHPVFrame_L_budget hf
  have hA := encHPVFrame_targetA_budget hf
  have hS := snd' (snd' hregs)
  have hdrop := budget_listDrop hl hk
  exact budget_prod (budget_prod (budget_prod hL hA) hS) (budget_prod hdrop hk)

private lemma oracleScan_inSpace
    (k : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) → ℕ)
    (hk : ComputableInSpaceWithOutput k
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q => oracleScanRun q.1.1.1.1.L q.1.1.1.1.targetA q.1.2.2
        (q.1.1.2.drop (k q)) (k q))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encOracleScanSt hpvBodyBudget :=
  @budget_comp_linear _ _ _
    (encProd (encProd (encProd
        (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
      (encProd encNat encNat)) (encProd encBits encNat))
    (encProd (encProd (encProd encNat encNat) encNat) (encProd (encList encHPVFrame) encNat))
    encOracleScanSt hpvBodyBudget
    (fun q => (((q.1.1.1.1.L, q.1.1.1.1.targetA), q.1.2.2), (q.1.1.2.drop (k q), k q)))
    (fun a : ((ℕ × ℕ) × ℕ) × (List HPVFrame × ℕ) =>
      oracleScanRun a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2)
    oracleScanRun_inSpace (oracleScanArg_inSpace k hk)

private lemma oracleDispatch_inSpace
    (k : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) → ℕ)
    (hk : ComputableInSpaceWithOutput k
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q => oracleDispatch q.1.1.1.1.L q.1.1.1.1.targetA q.1.2 q.2.1 q.1.1.2 (k q))
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  let encR := encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)
  let encIn := encProd encR (encProd encBits encNat)
  let encMid := encProd (encProd encR encNat) encOracleScanSt
  let encOut := encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat)
  have hf : ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        ((q.1, initMem q.2.1 q.1.1.1.1.targetA),
          oracleScanRun q.1.1.1.1.L q.1.1.1.1.targetA q.1.2.2 (q.1.1.2.drop (k q)) (k q)))
      encIn encMid hpvBodyBudget :=
    budget_prod (budget_prod (budget_registers hpvBodyRegCov) oracleInitMem_inSpace)
      (oracleScan_inSpace k hk)
  exact (@budget_comp_linear _ _ _ encIn encMid encOut hpvBodyBudget
    _ _ oracleScanFinish_inSpace hf).of_enc_eq fun q => by
    simp only [oracleDispatch]
    rfl

private lemma oracleRetOut_inSpace :
    ComputableInSpaceWithOutput
      (fun p : HPVRet × (ℕ × ℕ) =>
        (Sum.inr (α := HPVFrame × HPVFrame) ⟨true, true, p.1.val, TMCPU.defaultCPU⟩, p.2))
      (encProd encHPVRet (encProd encNat encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      fun p => (encProd encHPVRet (encProd encNat encNat) p).length := by
  have _ := budget_id (enc := encProd encHPVRet (encProd encNat encNat)) (.refl _)
  space [TMCPU.defaultCPU]

private lemma oracleBody_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        oracleBody q.1.1.1 q.1.1.2 q.1.2 q.2.1)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have h1 := fst' hregs
  have hf := fst' (fst' h1)
  have hret := snd' (fst' h1)
  have hpair := snd' hregs
  have hi := budget_comp_lin natSucc linear_succ (encHPVFrame_i_budget hf)
  have hd1 := oracleDispatch_inSpace (fun q => q.1.1.1.1.i + 1) hi
  have hd0 := oracleDispatch_inSpace (fun _ => 0) (budget_const 0)
  have hc1 := budget_optionIsSome hret
  have hgetD := budget_optionGetD HPVRet.fail hret
  have hc2 := encHPVRet_wrote_budget hgetD
  have hbr1 := budget_comp_linear oracleRetOut_inSpace (budget_prod hgetD hpair)
  exact (budget_ite hc1 (budget_ite hc2 hbr1 hd1) hd0).of_enc_eq fun _ => rfl

/-- `hpvBody p` is computable within `hpvBodyBudget` for any `LinearSpaceBasis B`. -/
theorem hpvBody_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput (hpvBody p)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  let encIn := encProd (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet))
    (encList encHPVFrame)) (encProd encNat encNat)) (encProd encBits encNat)
  have hcov := hpvBodyRegCov
  have hregs := budget_registers hcov
  have _ := hregs
  have _ := baseBody_inSpace hB p
  have _ := tryC2Body_inSpace hB p
  have _ := tryC1Body_inSpace hB p
  have _ := oracleBody_inSpace
  have hmain : ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        if q.1.1.1.1.kind = 0 then baseBody p q.1.1.1 q.1.2
        else if q.1.1.1.1.kind = 1 then tryC2Body p q.1.1.1 q.1.2
        else if q.1.1.1.1.kind = 2 then tryC1Body p q.1.1.1 q.1.2
        else if q.1.1.1.1.kind = 3 then oracleBody q.1.1.1 q.1.1.2 q.1.2 q.2.1
        else (.inr HPVRet.fail, q.1.2))
      encIn (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
    space [HPVRet.fail]
  exact hmain.of_enc_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp only [hpvBody]

/-! ### Step-unfolding and loop specification lemmas for `hpvBody` -/

private lemma iterate_choose_of_done {S : Type} (step : S → S) (done : S → Bool) {st : S}
    {P : ℕ → Prop} (h : ∃ n, P n) (hm : ∀ j < Classical.choose h, done (step^[j] st) = false)
    (hst : done st = true) :
    step^[Classical.choose h] st = st := by
  rcases hch : Classical.choose h with _ | n
  · rfl
  · rw [hch] at hm
    exact absurd (hm 0 (Nat.zero_lt_succ n)) (by simp [hst])

private lemma iterate_choose_of_not_done {S : Type} (step : S → S) (done : S → Bool) {st : S}
    (hst : done st = false) {P0 P1 : ℕ → Prop} (h0 : ∃ n, P0 n) (h1 : ∃ n, P1 n)
    (hd0 : done (step^[Classical.choose h0] st) = true)
    (hm0 : ∀ j < Classical.choose h0, done (step^[j] st) = false)
    (hd1 : done (step^[Classical.choose h1] (step st)) = true)
    (hm1 : ∀ j < Classical.choose h1, done (step^[j] (step st)) = false) :
    step^[Classical.choose h0] st = step^[Classical.choose h1] (step st) := by
  rcases hch0 : Classical.choose h0 with _ | m
  · exact absurd (hch0 ▸ hd0) (by simp [hst])
  · rw [hch0] at hd0 hm0
    rw [Function.iterate_succ_apply] at hd0 ⊢
    rcases le_total m (Classical.choose h1) with hle | hle
    · have hlt : Classical.choose h1 ≤ m := by
        by_contra hc
        exact Bool.false_ne_true ((hm1 m (by omega)).symm.trans hd0)
      rw [Nat.le_antisymm hle hlt]
    · have hlt : m ≤ Classical.choose h1 := by
        by_contra hc
        exact Bool.false_ne_true ((hm0 (Classical.choose h1 + 1) (by omega)).symm.trans
          (by simpa only [Function.iterate_succ_apply] using hd1))
      rw [Nat.le_antisymm hlt hle]

private lemma baseAdvRun_step_aux {B : Basis} {r : ℕ} (p : Program B r) (a b : ℕ) (f : HPVFrame)
    {st1 : BaseLocalSt}
    (hst1 : baseAdvStep p ⟨a, b, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
      f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩ = st1) :
    (baseAdvStep p)^[Classical.choose (baseAdvStep_exists_done p ⟨a, b, f.L, f.R, f.targetA,
        f.σL, f.subPhase, f.i, f.j, f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩)]
      ⟨a, b, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j, f.auxCPU, f.auxBool, f.auxVal,
        f.q, 0, 0, 0⟩ =
    (baseAdvStep p)^[Classical.choose (baseAdvStep_exists_done p st1)] st1 := by
  have hnd : baseAdvDone ⟨a, b, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i,
      f.j, f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩ = false := by
    simp [baseAdvDone]
  have hs0 := Classical.choose_spec (baseAdvStep_exists_done p ⟨a, b, f.L, f.R,
    f.targetA, f.σL, f.subPhase, f.i, f.j, f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩)
  have hs1 := Classical.choose_spec (baseAdvStep_exists_done p st1)
  have h1 := iterate_choose_of_not_done (baseAdvStep p) baseAdvDone hnd
    (baseAdvStep_exists_done p _) (baseAdvStep_exists_done p st1) hs0.1 hs0.2
    (hst1 ▸ hs1.1) (fun j hj => hst1 ▸ hs1.2 j hj)
  rwa [hst1] at h1

private lemma baseAdvRun_step {B : Basis} {r : ℕ} (p : Program B r) (q : (ℕ × ℕ) × HPVFrame)
    {st1 : BaseLocalSt} (hst1 : baseAdvStep p ⟨q.1.1, q.1.2, q.2.L, q.2.R, q.2.targetA, q.2.σL,
      q.2.subPhase, q.2.i, q.2.j, q.2.auxCPU, q.2.auxBool, q.2.auxVal, q.2.q, 0, 0, 0⟩ = st1)
    (hst1_eq : st1 = ⟨q.1.1, q.1.2, st1.L, st1.R, st1.targetA, st1.σL, st1.phase, st1.d,
      st1.stepIdx, st1.curCPU, st1.curWrote, st1.curVal, st1.chkAddr, 0, 0, 0⟩) :
    baseAdvRun p q = baseAdvRun p (q.1, { q.2 with
      L := st1.L, R := st1.R, targetA := st1.targetA, σL := st1.σL, subPhase := st1.phase,
      i := st1.d, j := st1.stepIdx, auxCPU := st1.curCPU, auxBool := st1.curWrote,
      auxVal := st1.curVal, q := st1.chkAddr }) := by
  rcases q with ⟨⟨a, b⟩, f⟩
  unfold baseAdvRun
  dsimp only
  have h1 := baseAdvRun_step_aux p a b f hst1
  have hst_eq : (⟨a, b, st1.L, st1.R, st1.targetA, st1.σL, st1.phase, st1.d,
      st1.stepIdx, st1.curCPU, st1.curWrote, st1.curVal, st1.chkAddr, 0, 0, 0⟩ : BaseLocalSt) =
      st1 := hst1_eq.symm
  change (baseAdvStep p)^[_] _ = (baseAdvStep p)^[_] _
  simp only [hst_eq]
  exact h1

private lemma baseAdvRun_term {B : Basis} {r : ℕ} (p : Program B r) (q : (ℕ × ℕ) × HPVFrame)
    {st1 : BaseLocalSt} (hst1 : baseAdvStep p ⟨q.1.1, q.1.2, q.2.L, q.2.R, q.2.targetA, q.2.σL,
      q.2.subPhase, q.2.i, q.2.j, q.2.auxCPU, q.2.auxBool, q.2.auxVal, q.2.q, 0, 0, 0⟩ = st1)
    (hd1 : baseAdvDone st1 = true) :
    baseAdvRun p q = st1 := by
  rcases q with ⟨⟨a, b⟩, f⟩
  unfold baseAdvRun
  dsimp only
  have hs1 := Classical.choose_spec (baseAdvStep_exists_done p st1)
  have h1 := baseAdvRun_step_aux p a b f hst1
  rwa [iterate_choose_of_done (baseAdvStep p) baseAdvDone _ hs1.2 hd1] at h1

private lemma baseAdvStep_eq_body {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
    (s : ℕ × ℕ) (hp : f.subPhase ≤ 2) (hLR : f.L < f.R) (hi : f.i ≤ f.R - f.L)
    (hi2 : f.subPhase ≠ 2 → f.i < f.R - f.L)
    (hj : f.j ≤ if f.subPhase = 2 then f.R - f.L else f.i) :
    let st0 : BaseLocalSt := ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
      f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩
    baseAdvStep p st0 =
      baseAdvStepBody p st0 (if f.subPhase = 2 then f.R - f.L else f.i) := by
  intro st0
  unfold baseAdvStep
  dsimp only [st0]
  have h1 : ¬ (2 < f.subPhase ∨ f.R ≤ f.L ∨ f.R - f.L < f.i ∨
      (if f.subPhase = 2 then f.R - f.L else f.i) < f.j) := by omega
  have h2 : ¬ (f.subPhase ≠ 2 ∧ f.R - f.L ≤ f.i) :=
    fun ⟨hne, hle⟩ => absurd (hi2 hne) (not_lt.mpr hle)
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h1, h2]

/-- Unfolding `baseRun` when `f.j < lim`. -/
theorem baseRun_step_lt {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase ≤ 2) (hLR : f.L < f.R) (hi : f.i ≤ f.R - f.L)
    (hi2 : f.subPhase ≠ 2 → f.i < f.R - f.L)
    (hj : f.j < if f.subPhase = 2 then f.R - f.L else f.i) :
    baseRun p f0 f s =
      let sq := stepQueryTM p f.auxCPU
      if sq.isSome then
        (.inl ({ f0 with
            subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
            auxBool := f.auxBool, auxVal := f.auxVal, q := f.q },
          oracleFrame (f.L + f.j) (sq.getD 0) 0), s)
      else
        let adv := stepAdvanceTMMin p (s, f.auxCPU, 0)
        if adv.1.faulted then tryC2Start f0 s
        else
          let addrT := if f.subPhase = 2 then f.targetA else f.q
          let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
          baseRun p f0 { f with
            j := f.j + 1, auxCPU := adv.1,
            auxBool := if hit then true else f.auxBool,
            auxVal := if hit then adv.2.val else f.auxVal } s := by
  let st0 : BaseLocalSt := ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
    f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩
  have hstep : baseAdvStep p st0 =
      baseAdvStepBody p st0 (if f.subPhase = 2 then f.R - f.L else f.i) :=
    baseAdvStep_eq_body p f s hp hLR hi hi2 hj.le
  unfold baseRun
  by_cases hsq : (stepQueryTM p f.auxCPU).isSome = true
  · have hstep' : baseAdvStep p st0 = { st0 with
        status := 1, qTau := f.L + f.j,
        qAddr := (stepQueryTM p f.auxCPU).getD 0 } := by
      rw [hstep]
      simp [baseAdvStepBody, st0, hj, hsq]
    rw [baseAdvRun_term p (s, f) hstep' (by simp [baseAdvDone])]
    simp [baseFinish, st0, hsq]
  · by_cases hflt : (stepAdvanceTMMin p (s, f.auxCPU, 0)).1.faulted = true
    · have hstep' : baseAdvStep p st0 = { st0 with status := 3 } := by
        rw [hstep]
        simp [baseAdvStepBody, st0, hj, hsq, hflt]
      rw [baseAdvRun_term p (s, f) hstep' (by simp [baseAdvDone])]
      simp [baseFinish, hsq, hflt]
    · have hstep' : baseAdvStep p st0 = { st0 with
          stepIdx := f.j + 1
          curCPU := (stepAdvanceTMMin p (s, f.auxCPU, 0)).1
          curWrote := if (stepAdvanceTMMin p (s, f.auxCPU, 0)).2.hasWrite &&
              decide ((stepAdvanceTMMin p (s, f.auxCPU, 0)).2.addr =
                if f.subPhase = 2 then f.targetA else f.q) then true else f.auxBool
          curVal := if (stepAdvanceTMMin p (s, f.auxCPU, 0)).2.hasWrite &&
              decide ((stepAdvanceTMMin p (s, f.auxCPU, 0)).2.addr =
                if f.subPhase = 2 then f.targetA else f.q) then
              (stepAdvanceTMMin p (s, f.auxCPU, 0)).2.val else f.auxVal } := by
        rw [hstep]
        simp [baseAdvStepBody, st0, hj, hsq, hflt]
      have hrun := baseAdvRun_step p (s, f) hstep' rfl
      simp only [hsq, Bool.false_eq_true, ↓reduceIte, hflt]
      exact congrArg (baseFinish f0 s) hrun

private lemma baseRun_step_fault {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame)
    (s : ℕ × ℕ) {st0 : BaseLocalSt}
    (hst0 : st0 = ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
      f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩)
    (hstep : baseAdvStep p st0 = { st0 with status := 3 }) :
    baseFinish f0 s (baseAdvRun p (s, f)) = tryC2Start f0 s := by
  subst hst0
  rw [baseAdvRun_term p (s, f) hstep (by simp [baseAdvDone])]
  simp [baseFinish]

private lemma baseRun_step_nextI {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame)
    (s : ℕ × ℕ) {nextPhase : ℕ} {st0 : BaseLocalSt}
    (hst0 : st0 = ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
      f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩)
    (h1 : f.i + 1 < f.R - f.L → baseAdvStep p st0 =
      { st0 with
        phase := nextPhase, d := f.i + 1, stepIdx := 0, curCPU := f.σL,
        curWrote := false, curVal := 0 })
    (h2 : ¬ f.i + 1 < f.R - f.L → baseAdvStep p st0 =
      { st0 with
        phase := 2, stepIdx := 0, curCPU := f.σL,
        curWrote := false, curVal := 0, chkAddr := f.targetA }) :
    baseFinish f0 s (baseAdvRun p (s, f)) =
      if f.i + 1 < f.R - f.L then
        baseRun p f0 { f with
          subPhase := nextPhase, i := f.i + 1, j := 0, auxCPU := f.σL,
          auxBool := false, auxVal := 0 } s
      else
        baseRun p f0 { f with
          subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
          auxVal := 0, q := f.targetA } s := by
  subst hst0
  by_cases hi1 : f.i + 1 < f.R - f.L
  · rw [ite_eq_left hi1]
    exact congrArg (baseFinish f0 s) (baseAdvRun_step p (s, f) (h1 hi1) rfl)
  · rw [ite_eq_right hi1]
    exact congrArg (baseFinish f0 s) (baseAdvRun_step p (s, f) (h2 hi1) rfl)

/-- Unfolding `baseRun` at `f.j = lim` in `subPhase = 0`. -/
theorem baseRun_step_phase0 {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase = 0) (hLR : f.L < f.R) (hi : f.i < f.R - f.L) (hj : f.j = f.i) :
    baseRun p f0 f s =
      if f.auxCPU.faulted then tryC2Start f0 s
      else
        let sq := stepQueryTM p f.auxCPU
        if sq.isSome then
          baseRun p f0 { f with
            subPhase := 1, j := 0, auxCPU := f.σL, auxBool := false,
            auxVal := 0, q := sq.getD 0 } s
        else if f.i + 1 < f.R - f.L then
          baseRun p f0 { f with
            i := f.i + 1, j := 0, auxCPU := f.σL, auxBool := false,
            auxVal := 0 } s
        else
          baseRun p f0 { f with
            subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
            auxVal := 0, q := f.targetA } s := by
  let st0 : BaseLocalSt := ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
    f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩
  have hstep : baseAdvStep p st0 = baseAdvStepBody p st0 f.i := by
    have h := baseAdvStep_eq_body p f s (by omega) hLR hi.le (fun _ => hi) (by simp [hp, hj])
    have h02 : (0 : ℕ) ≠ 2 := by decide
    simpa only [st0, hp, h02, ↓reduceIte] using h
  unfold baseRun
  by_cases hflt : f.auxCPU.faulted = true
  · rw [ite_eq_left hflt]
    exact baseRun_step_fault p f0 f s rfl (by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hflt])
  · simp only [hflt, Bool.false_eq_true, ↓reduceIte]
    by_cases hsq : (stepQueryTM p f.auxCPU).isSome = true
    · have hstep' : baseAdvStep p st0 = { st0 with
          phase := 1, stepIdx := 0, curCPU := f.σL,
          curWrote := false, curVal := 0, chkAddr := (stepQueryTM p f.auxCPU).getD 0 } := by
        rw [hstep]
        simp [baseAdvStepBody, st0, hp, hj, hflt, hsq]
      rw [ite_eq_left hsq]
      exact congrArg (baseFinish f0 s) (baseAdvRun_step p (s, f) hstep' rfl)
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
      exact baseRun_step_nextI p f0 f s (nextPhase := f.subPhase) rfl
        (fun hi1 => by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hflt, hsq, hi1])
        (fun hi1 => by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hflt, hsq, hi1])

/-- Unfolding `baseRun` at `f.j = lim` in `subPhase = 1`. -/
theorem baseRun_step_phase1 {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase = 1) (hLR : f.L < f.R) (hi : f.i < f.R - f.L) (hj : f.j = f.i) :
    baseRun p f0 f s =
      if f.auxCPU.faulted || f.auxBool then tryC2Start f0 s
      else if f.i + 1 < f.R - f.L then
        baseRun p f0 { f with
          subPhase := 0, i := f.i + 1, j := 0, auxCPU := f.σL,
          auxBool := false, auxVal := 0 } s
      else
        baseRun p f0 { f with
          subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
          auxVal := 0, q := f.targetA } s := by
  let st0 : BaseLocalSt := ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
    f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩
  have hstep : baseAdvStep p st0 = baseAdvStepBody p st0 f.i := by
    have h := baseAdvStep_eq_body p f s (by omega) hLR hi.le (fun _ => hi) (by simp [hp, hj])
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simpa only [st0, hp, h12, ↓reduceIte] using h
  unfold baseRun
  by_cases hbad : (f.auxCPU.faulted || f.auxBool) = true
  · rw [ite_eq_left hbad]
    exact baseRun_step_fault p f0 f s rfl (by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hbad])
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    exact baseRun_step_nextI p f0 f s (nextPhase := 0) rfl
      (fun hi1 => by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hbad, hi1])
      (fun hi1 => by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hbad, hi1])

/-- Unfolding `baseRun` at `f.j = f.R - f.L` in `subPhase = 2`. -/
theorem baseRun_step_phase2 {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase = 2) (hLR : f.L < f.R) (hi : f.i ≤ f.R - f.L) (hj : f.j = f.R - f.L) :
    baseRun p f0 f s =
      if f.auxCPU.faulted then tryC2Start f0 s
      else (.inr ⟨true, f.auxBool, f.auxVal, f.auxCPU⟩, s) := by
  let st0 : BaseLocalSt := ⟨s.1, s.2, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
    f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩
  have hstep : baseAdvStep p st0 = baseAdvStepBody p st0 (f.R - f.L) := by
    have h := baseAdvStep_eq_body p f s (by omega) hLR hi
      (fun hne => absurd hp hne) (by simp [hp, hj])
    simpa only [st0, hp, ↓reduceIte] using h
  unfold baseRun
  by_cases hflt : f.auxCPU.faulted = true
  · rw [ite_eq_left hflt]
    exact baseRun_step_fault p f0 f s rfl (by rw [hstep]; simp [baseAdvStepBody, st0, hp, hj, hflt])
  · have hstep' : baseAdvStep p st0 = { st0 with status := 2 } := by
      rw [hstep]
      simp [baseAdvStepBody, st0, hp, hj, hflt]
    rw [baseAdvRun_term p (s, f) hstep' (by simp [baseAdvDone])]
    simp [baseFinish, hflt, st0]

/-- `tryC2Start` ignores local execution fields overwritten on mode entry. -/
theorem baseLocal_tryC2_eq (f0 f : HPVFrame) (s : ℕ × ℕ) :
    tryC2Start { f0 with
        subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
        auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } s = tryC2Start f0 s := by
  simp [tryC2Start, tryC2Init, tryC1Start, tryC1Init]

/-- `baseRun` ignores `f0`'s local execution fields when continuing with `f'`. -/
theorem baseRun_with_eq {B : Basis} {r : ℕ} (p : Program B r) (f0 f f' : HPVFrame) (s : ℕ × ℕ) :
    baseRun p { f0 with
      subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
      auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } f' s = baseRun p f0 f' s := by
  have htry := baseLocal_tryC2_eq f0 f s
  unfold baseRun baseFinish
  split_ifs
  · rfl
  · rfl
  · exact htry

private lemma nextCodeStep_add {hi twoPowW M lo bound code0 : ℕ} :
    ∀ j, (∀ i < j, nextCodeDone (nextCodeStep^[i] ⟨hi, twoPowW, M, lo, bound, code0⟩) = false) →
      nextCodeStep^[j] ⟨hi, twoPowW, M, lo, bound, code0⟩ = ⟨hi, twoPowW, M, lo, bound, code0 + j⟩
  | 0, _ => rfl
  | j + 1, hm => by
    have hprev := nextCodeStep_add j fun i hi' => hm i (by omega)
    have hnd := hm j (Nat.lt_succ_self j)
    rw [Function.iterate_succ_apply', hprev]
    rw [hprev] at hnd
    simp [nextCodeStep, hnd, Nat.add_assoc]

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
  have hmin2 := Classical.choose_spec
    (nextCodeStep_iterate f.R s.2 f.i (f.L + f.j + 1) bound startCode)
  have hrun_eq : nextCodeRun f.R s.2 f.i (f.L + f.j + 1) startCode =
      ⟨f.R, s.2, f.i, f.L + f.j + 1, bound,
        startCode + Classical.choose (nextCodeStep_iterate f.R s.2 f.i (f.L + f.j + 1)
          bound startCode)⟩ := by
    unfold nextCodeRun
    exact nextCodeStep_add _ fun i hi' => hmin2.2.2.1 i hi'
  set n := Classical.choose (nextCodeStep_iterate f.R s.2 f.i (f.L + f.j + 1) bound startCode)
  have hlt : ∀ code', startCode ≤ code' → code' < min bound (startCode + n) →
      codeStrictInc f.R s.2 f.i code' (f.L + f.j + 1) = false := by
    intro code' hle1 hlt1
    have hnd := hmin2.2.2.1 (code' - startCode) (by omega)
    rw [nextCodeStep_add (code' - startCode) fun i hi' => hmin2.2.2.1 i (by omega)] at hnd
    have hcc : startCode + (code' - startCode) = code' := by omega
    rw [hcc] at hnd
    simp only [nextCodeDone, Bool.or_eq_false_eq_eq_false_and_eq_false] at hnd
    exact hnd.2
  by_cases hbd : bound ≤ startCode + n
  · refine Or.inl ⟨fun code' h1 h2 => hlt code' h1 (by omega), ?_⟩
    simp [tryC1StartCode, hk, hrun_eq, hbd]
  · have hdn := hmin2.2.1
    rw [nextCodeStep_add n fun i hi' => hmin2.2.2.1 i hi'] at hdn
    simp only [nextCodeDone, Bool.or_eq_true, decide_eq_true_eq, hbd, false_or] at hdn
    refine Or.inr ⟨startCode + n, Nat.le_add_right _ _, by omega, hdn,
      fun code' h1 h2 => hlt code' h1 (by omega), ?_⟩
    simp [tryC1StartCode, hk, hrun_eq, hbd]

/-- `tryC1StartCode` ignores `layerActive`, `subPhase`, `code`, and `q`,
overwriting them in every branch. -/
theorem tryC1StartCode_congr {f g : HPVFrame} (hk : f.kind = g.kind) (hL : f.L = g.L)
    (hR : f.R = g.R) (hT : f.targetA = g.targetA) (hB : f.budget = g.budget)
    (hS : f.σL = g.σL) (hI : f.i = g.i) (hJ : f.j = g.j) (hAB : f.auxBool = g.auxBool)
    {s : ℕ × ℕ} {σMid1 : TMCPU} {mw : WriteInfo} {startCode : ℕ}
    (hav : f.auxVal = g.auxVal) (hac : f.auxCPU = g.auxCPU) (hmw : f.mw = g.mw) :
    tryC1StartCode f s σMid1 mw startCode = tryC1StartCode g s σMid1 mw startCode := by
  cases f; cases g
  dsimp only at hk hL hR hT hB hS hI hJ hAB hav hac hmw
  subst hk hL hR hT hB hS hI hJ hAB hav hac hmw
  rfl

private lemma oracleScanRun_term {tau addr twoPowW : ℕ} {remL : List HPVFrame} {curIdx : ℕ}
    {st1 : OracleScanSt}
    (h1 : oracleScanStep ⟨tau, addr, twoPowW, remL, curIdx, false, none⟩ = st1)
    (hd : st1.done = true) :
    oracleScanRun tau addr twoPowW remL curIdx = st1 := by
  unfold oracleScanRun
  have hs0 := Classical.choose_spec (oracleScanStep_iterate tau addr twoPowW remL curIdx)
  have htriv : ∃ n, (oracleScanStep^[n] st1).done = true ∧
      ∀ j < n, (oracleScanStep^[j] st1).done = false :=
    ⟨0, hd, fun _ hj => by omega⟩
  have hs1 := Classical.choose_spec htriv
  have h1' := iterate_choose_of_not_done oracleScanStep OracleScanSt.done rfl
    (oracleScanStep_iterate tau addr twoPowW remL curIdx) htriv
    hs0.2.1 hs0.2.2.1 (h1 ▸ hs1.1) (fun j hj => h1 ▸ hs1.2 j hj)
  rw [h1, iterate_choose_of_done oracleScanStep OracleScanSt.done htriv hs1.2 hd] at h1'
  exact h1'

private lemma oracleScanRun_step {tau addr twoPowW : ℕ} {remL remL' : List HPVFrame}
    {curIdx curIdx' : ℕ}
    (h1 : oracleScanStep ⟨tau, addr, twoPowW, remL, curIdx, false, none⟩ =
      ⟨tau, addr, twoPowW, remL', curIdx', false, none⟩) :
    oracleScanRun tau addr twoPowW remL curIdx =
      oracleScanRun tau addr twoPowW remL' curIdx' := by
  unfold oracleScanRun
  have hs0 := Classical.choose_spec (oracleScanStep_iterate tau addr twoPowW remL curIdx)
  have hs1 := Classical.choose_spec (oracleScanStep_iterate tau addr twoPowW remL' curIdx')
  have hs1_1 :
      (oracleScanStep^[Classical.choose (oracleScanStep_iterate tau addr twoPowW remL' curIdx')]
        (oracleScanStep ⟨tau, addr, twoPowW, remL, curIdx, false, none⟩)).done = true := by
    rw [h1]
    exact hs1.2.1
  have hs1_2 : ∀ j < Classical.choose (oracleScanStep_iterate tau addr twoPowW remL' curIdx'),
      (oracleScanStep^[j]
        (oracleScanStep ⟨tau, addr, twoPowW, remL, curIdx, false, none⟩)).done = false := by
    intro j hj
    rw [h1]
    exact hs1.2.2.1 j hj
  have h1' := iterate_choose_of_not_done oracleScanStep OracleScanSt.done rfl
    (oracleScanStep_iterate tau addr twoPowW remL curIdx)
    (oracleScanStep_iterate tau addr twoPowW remL' curIdx')
    hs0.2.1 hs0.2.2.1 hs1_1 hs1_2
  rw [h1] at h1'
  exact h1'

/-- Step `l.drop (k + 1)` to `rest` given `l.drop k = g :: rest`. -/
theorem oracleStack_drop_succ {l : List HPVFrame} {k : ℕ} {g : HPVFrame} {rest : List HPVFrame}
    (hl : l.drop k = g :: rest) : l.drop (k + 1) = rest := by
  have := List.drop_add_one_eq_tail_drop (l := l) (i := k)
  rw [hl, List.tail_cons] at this
  exact this

/-- Advance `l.drop` across `min m rest.length + 1` steps given `l.drop k = g :: rest`. -/
theorem oracleStack_drop_jump {l : List HPVFrame} {k m : ℕ} {g : HPVFrame} {rest : List HPVFrame}
    (hl : l.drop k = g :: rest) :
    l.drop (k + min m rest.length + 1) = rest.drop m := by
  have hrest := oracleStack_drop_succ hl
  by_cases hlt : m ≤ rest.length
  · rw [min_eq_left hlt, show k + m + 1 = (k + 1) + m by omega, ← List.drop_drop, hrest]
  · have hge : rest.length ≤ m := by omega
    rw [min_eq_right hge, show k + rest.length + 1 = (k + 1) + rest.length by omega,
      ← List.drop_drop, hrest, List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le hge]

/-- Unfolding `oracleDispatch` when `l.drop k = []`. -/
theorem oracleDispatch_nil (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) (hl : l.drop k = []) :
    oracleDispatch tau addr s x l k =
      (.inr ⟨true, true, initMem x addr, TMCPU.defaultCPU⟩, s) := by
  unfold oracleDispatch
  have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
      ⟨tau, addr, s.2, l.drop k, k, true, none⟩ := by
    simp [oracleScanStep, hl]
  rw [oracleScanRun_term hstep rfl]
  simp [oracleScanFinish, hl]

/-- Unfolding `oracleDispatch` when `l.drop k` heads with an `oracle` frame (`kind = 3`). -/
theorem oracleDispatch_cons_oracle (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind = 3) :
    oracleDispatch tau addr s x l k =
      oracleDispatch tau addr s x l (k + min (g.i + 1) rest.length + 1) := by
  unfold oracleDispatch
  have hdrop_jmp : l.drop (k + min (g.i + 1) rest.length + 1) = rest.drop (g.i + 1) :=
    oracleStack_drop_jump hl
  have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
      ⟨tau, addr, s.2, l.drop (k + min (g.i + 1) rest.length + 1),
        k + min (g.i + 1) rest.length + 1, false, none⟩ := by
    rw [hdrop_jmp]
    simp [oracleScanStep, hl, h3]
  exact congrArg (oracleScanFinish tau addr s (initMem x addr)) (oracleScanRun_step hstep)

/-- Unfolding `oracleDispatch` when `l.drop k` heads with an inactive or non-layer frame. -/
theorem oracleDispatch_cons_skip (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind ≠ 3)
    (hskip : !g.layerActive = true ∨ g.kind ≠ 2 ∧ g.kind ≠ 1) :
    oracleDispatch tau addr s x l k = oracleDispatch tau addr s x l (k + 1) := by
  unfold oracleDispatch
  have hrest := oracleStack_drop_succ hl
  have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
      ⟨tau, addr, s.2, l.drop (k + 1), k + 1, false, none⟩ := by
    rw [hrest]
    rcases hskip with ha | ⟨h2, h1⟩
    · have ha' : g.layerActive = false := by
        revert ha
        cases g.layerActive <;> simp
      simp [oracleScanStep, hl, h3, ha']
    · simp only [oracleScanStep, Bool.false_eq_true, ↓reduceIte, hl, List.isEmpty_cons,
        List.headD_cons, h3, h2, h1, List.tail_cons]
      split_ifs <;> rfl
  exact congrArg (oracleScanFinish tau addr s (initMem x addr)) (oracleScanRun_step hstep)

/-- Unfolding `oracleDispatch` on an active `tryC1` layer (`kind = 2`). -/
theorem oracleDispatch_cons_c1 (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h2 : g.kind = 2) :
    oracleDispatch tau addr s x l k =
      let lk := codeLookup g.R s.2 g.i g.code tau
      if lk.isSome then (.inr ⟨true, true, lk.getD 0, TMCPU.defaultCPU⟩, s)
      else if g.mw.hasWrite && decide (addr = g.mw.addr) then
        (.inr ⟨true, true, g.mw.val, TMCPU.defaultCPU⟩, s)
      else oracleDispatch tau addr s x l (k + 1) := by
  unfold oracleDispatch
  have hrest := oracleStack_drop_succ hl
  by_cases hlk : (codeLookup g.R s.2 g.i g.code tau).isSome = true
  · have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
        ⟨tau, addr, s.2, l.drop k, k, true, codeLookup g.R s.2 g.i g.code tau⟩ := by
      simp [oracleScanStep, hl, ha, h2, hlk]
    simp only [hlk, ↓reduceIte, oracleScanRun_term hstep rfl, oracleScanFinish]
  · simp only [hlk, Bool.false_eq_true, ↓reduceIte]
    by_cases hmw : (g.mw.hasWrite && decide (addr = g.mw.addr)) = true
    · have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
          ⟨tau, addr, s.2, l.drop k, k, true, some g.mw.val⟩ := by
        simp [oracleScanStep, hl, ha, h2, hlk, hmw]
      rw [ite_eq_left hmw, oracleScanRun_term hstep rfl]
      simp [oracleScanFinish]
    · have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
          ⟨tau, addr, s.2, l.drop (k + 1), k + 1, false, none⟩ := by
        rw [hrest]
        simp [oracleScanStep, hl, ha, h2, hlk, hmw]
      rw [ite_eq_right hmw]
      exact congrArg (oracleScanFinish tau addr s (initMem x addr)) (oracleScanRun_step hstep)

/-- Unfolding `oracleDispatch` on an active `tryC2` layer (`kind = 1`). -/
theorem oracleDispatch_cons_c2 (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h1 : g.kind = 1) :
    oracleDispatch tau addr s x l k =
      if g.mw.hasWrite && decide (addr = g.mw.addr) then
        (.inr ⟨true, true, g.mw.val, TMCPU.defaultCPU⟩, s)
      else (.inl (oracleFrame tau addr k, evalFrame g.L (g.L + g.j) addr (g.i + 2) g.σL), s) := by
  unfold oracleDispatch
  by_cases hmw : (g.mw.hasWrite && decide (addr = g.mw.addr)) = true
  · have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
        ⟨tau, addr, s.2, l.drop k, k, true, some g.mw.val⟩ := by
      simp [oracleScanStep, hl, ha, h1, hmw]
    rw [ite_eq_left hmw, oracleScanRun_term hstep rfl]
    simp [oracleScanFinish]
  · have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
        ⟨tau, addr, s.2, l.drop k, k, true, none⟩ := by
      simp [oracleScanStep, hl, ha, h1, hmw]
    rw [ite_eq_right hmw, oracleScanRun_term hstep rfl]
    simp [oracleScanFinish, oracleFrame, hl]

/-- Unfolding `hpvBody` on an `oracle` frame (`kind = 3`). -/
theorem hpvBody_oracle {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame) (o : Option HPVRet)
    (l : List HPVFrame) (s : ℕ × ℕ) (a : List Bool × ℕ) (h3 : f.kind = 3) :
    hpvBody p ((((f, o), l), s), a) =
      match o with
      | none => oracleDispatch f.L f.targetA s a.1 l 0
      | some r1 =>
        if r1.wrote then (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, s)
        else oracleDispatch f.L f.targetA s a.1 l (f.i + 1) := by
  cases o <;> simp [hpvBody, oracleBody, h3]

/-- Definitional unfolding of `hpvBody` into its four frame-role handlers. -/
theorem hpvBody_eq {B : Basis} {r : ℕ} (p : Program B r)
    (c : HPVFrame × Option HPVRet) (l : List HPVFrame) (s : ℕ × ℕ) (a : List Bool × ℕ) :
    hpvBody p (((c, l), s), a) =
      if c.1.kind = 0 then baseBody p c s
      else if c.1.kind = 1 then tryC2Body p c s
      else if c.1.kind = 2 then tryC1Body p c s
      else if c.1.kind = 3 then
        if c.2.isSome then
          let r1 := c.2.getD HPVRet.fail
          if r1.wrote then (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, s)
          else oracleDispatch c.1.L c.1.targetA s a.1 l (c.1.i + 1)
        else oracleDispatch c.1.L c.1.targetA s a.1 l 0
      else (.inr HPVRet.fail, s) := by
  unfold hpvBody oracleBody
  rfl

end Cslib.WordRAM.HPV

