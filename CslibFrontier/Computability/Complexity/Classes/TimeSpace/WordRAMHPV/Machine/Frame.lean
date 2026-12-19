/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Evaluator
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Explicit-stack frame, return record, oracle environment, and step wrappers for `evalHPV`

Defines the return record `HPVRet`, the call-stack frame `HPVFrame`, the stack-derived ancestor
oracle environment `oracleEnv`, the workspace budget `hpvBodyBudget`, the width-capped single-step
wrapper `stepAdvanceTMMin`, and the mode-entry helpers `tryC2Init`, `tryC1Init`, `tryC1Start`,
and `tryC2Start`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM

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

/-- Extra workspace budget charged to `tryC1` frames for `natPow` and cross-load search. -/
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

/-! ### Width-capped `stepAdvanceTMMin` and mode-entry constructors -/

/-- Execute one step of `p` with width capped by `twoPowW.size` so workspace stays linear. -/
@[expose] def stepAdvanceTMMin {B : Basis} {r : ℕ} (p : Program B r) :
    (ℕ × ℕ) × TMCPU × ℕ → TMCPU × WriteInfo
  | ((w, twoPowW), rest) => stepAdvanceTM p ((min w twoPowW.size, twoPowW), rest)

private lemma min_width_two_pow_size (w : ℕ) : min w (2 ^ w).size = w := by
  have hsz : (2 ^ w).size = w + 1 := by
    rw [← length_encNat_eq_size, length_encNat_two_pow]
  omega

/-- `stepAdvanceTMMin` agrees with `stepAdvance` and preserves `ValidRegs` at `twoPowW = 2 ^ w`. -/
theorem stepAdvanceTMMin_eq {B : Basis} {r : ℕ} (p : Program B r) {w lv : ℕ} {s : TMCPU}
    (hs : s.ValidRegs r) :
    let res := stepAdvanceTMMin p ((w, 2 ^ w), s, lv)
    let adv := stepAdvance p w (s.toCPU r) lv
    res.1.toCPU r = adv.1 ∧ res.2 = adv.2 ∧ res.1.ValidRegs r := by
  simpa only [stepAdvanceTMMin, min_width_two_pow_size] using
    stepAdvanceTM_eq p (twoPowW := 2 ^ w) rfl hs

/-- `stepAdvanceTMMin` preserves `WordsLt` and does not increase register count at `2 ^ w`. -/
theorem stepAdvanceTMMin_wordsLt {B : Basis} {r w lv : ℕ} {p : Program B r} {s : TMCPU}
    (hsw : s.WordsLt w (programPCBound p)) (hlv : lv < 2 ^ w) :
    let res := stepAdvanceTMMin p ((w, 2 ^ w), s, lv)
    res.1.WordsLt w (programPCBound p) ∧ res.2.WordsLt w ∧
      res.1.regs.length ≤ s.regs.length := by
  simpa only [stepAdvanceTMMin, min_width_two_pow_size] using
    stepAdvanceTM_wordsLt (p := p) rfl hsw hlv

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

end Cslib.WordRAM.HPV
