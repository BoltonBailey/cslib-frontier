/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.Instance
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.StackDispatch
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PowClog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic counter program and streaming threshold driver for `MatPowThreshold`

Assembles the 117-instruction, 28-register catalytic counter program
`Cslib.Complexity.matPowThresholdCatProgram` from `ArithBlocks` and `StackDispatch`, verifies its
LSB-to-MSB streaming 1-carry-bit threshold loop with exact bit-for-bit catalytic tape restoration
(`Cslib.Complexity.matPowThresholdCatProgram_reaches`), and concludes
`Cslib.Complexity.MatPowThreshold_mem_CL` (`MatPowThreshold ∈ CL encMatPowThreshold`).

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.CounterProgram.Expr
open _root_.Turing.CounterProgram (Expr)
open Cslib.Catalytic Cslib.Complexity.MatrixPowering
open CatalyticCounterProgram (Reaches)

/-! ### Program definition, block placements, and polynomial catalytic tape length -/

private noncomputable def matPowThresholdCatPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X + 1) * Polynomial.X *
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2)

private theorem matPowThresholdCatPoly_eval (N : ℕ) :
    matPowThresholdCatPoly.eval N = (2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2) := by
  simp [matPowThresholdCatPoly]

/-- Complete 117-instruction, 28-register catalytic counter program deciding `MatPowThreshold`
over `ZMod (2 ^ m)` with exact bit-for-bit catalytic tape restoration. -/
def matPowThresholdCatProgram : CatalyticCounterProgram where
  registers := 28
  code :=
    -- 0..9: unary header reader (n, s, t, steps, thr into regs 0..4)
    [ .inRead (reg 0) 1 2 2,
      .assign 0 (add (reg 0) (const 1)) 0,
      .inRead (add (add (reg 0) (const 1)) (reg 1)) 3 4 4,
      .assign 1 (add (reg 1) (const 1)) 2,
      .inRead (add (add (add (reg 0) (reg 1)) (const 2)) (reg 2)) 5 6 6,
      .assign 2 (add (reg 2) (const 1)) 4,
      .inRead (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (reg 3)) 7 8 8,
      .assign 3 (add (reg 3) (const 1)) 6,
      .inRead (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (const 4)) (reg 4))
        9 10 10,
      .assign 4 (add (reg 4) (const 1)) 8,
      -- 10..19: setup hdr, d = clog 2 steps, pow2 = 2^d, clogN = clog 2 n, m
      .assign 5 (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (reg 4)) (const 5)) 11,
      .assign 7 (const 1) 12,
      .lt (reg 7) (reg 3) 13 15,
      .assign 6 (add (reg 6) (const 1)) 14,
      .assign 7 (mul (const 2) (reg 7)) 12,
      .assign 25 (const 1) 16,
      .lt (reg 25) (reg 0) 17 19,
      .assign 24 (add (reg 24) (const 1)) 18,
      .assign 25 (mul (const 2) (reg 25)) 16,
      .assign 8 (add (add (mul (reg 7) (add (reg 24) (const 1))) (reg 4)) (const 2)) 20,
      -- 20..45: outer LSB-to-MSB streaming extraction & threshold comparison loop
      .lt (reg 9) (reg 8) 21 43,
      .catRead (matAddrExpr (const 0) (reg 1) (reg 2) (reg 9)) 22 23 23,
      .assign 10 (const 1) 24,
      .assign 10 (const 0) 24,
      .assign 15 (const 10) 25,
      .assign 16 (const 0) 26,
      .assign 14 (const 0) 46,
      .lt (const 0) (reg 14) 42 28,
      .catRead (matAddrExpr (const 0) (reg 1) (reg 2) (reg 9)) 29 30 30,
      .assign 25 (const 1) 31,
      .assign 25 (const 0) 31,
      .assign 26 (mod (add (add (reg 25) (reg 10)) (reg 11)) (const 2)) 32,
      .assign 11 (div (add (add (reg 10) (reg 26)) (reg 11)) (const 2)) 33,
      .lt (const 0) (reg 26) 34 39,
      .lt (reg 9) (reg 4) 35 36,
      .assign 12 (const 1) 39,
      .lt (reg 4) (reg 9) 38 37,
      .lt (const 0) (reg 12) 38 39,
      .assign 13 (const 1) 39,
      .assign 15 (const 1) 40,
      .assign 16 (const 0) 41,
      .assign 14 (const 1) 46,
      .assign 9 (add (reg 9) (const 1)) 20,
      .lt (const 0) (reg 13) 44 45,
      .halt true,
      .halt false ] ++
    matDispatchBlock 46 27 74 92 ++ matLeafBlock 74 73 ++ matAddMulBlock 92 46

private abbrev MProg := matPowThresholdCatProgram
private abbrev MReach (I : MatPowThresholdInstance) (B : ℕ) :=
  MProg.Reaches I.encode (MProg.Running B)
private abbrev MOk (B : ℕ) := RegOk MProg B

private theorem code_length : MProg.code.length = 117 := by
  simp [MProg, matPowThresholdCatProgram]

private theorem codeAt_blocks :
    MProg.CodeAt 46 (matDispatchBlock 46 27 74 92) ∧
    MProg.CodeAt 74 (matLeafBlock 74 73) ∧
    MProg.CodeAt 92 (matAddMulBlock 92 46) := by
  have h : MProg.CodeAt 0 MProg.code :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨[], by simp⟩
  dsimp only [MProg, matPowThresholdCatProgram] at h
  simp only [CatalyticCounterProgram.codeAt_append, List.length_append, List.length_cons,
    List.length_nil, length_matDispatchBlock, length_matLeafBlock] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

private theorem reaches_catRead_toReg {w : List Bool} {B lbl onT onF next dst idx : ℕ}
    {addr : Expr} {regs : List ℕ} {cat : List Bool}
    (hi : MProg.instr lbl = .catRead addr onT onF onF)
    (hiT : MProg.instr onT = .assign dst (const 1) next)
    (hiF : MProg.instr onF = .assign dst (const 0) next)
    (h1B : 1 ≤ B) (hOk : MOk B regs) (haddr : addr.eval regs = idx) (hidx : idx < cat.length) :
    let rg' := regs.set dst (cat.getD idx false).toNat
    MProg.Reaches w (MProg.Running B) ⟨lbl, regs, cat⟩ ⟨next, rg', cat⟩ ∧ MOk B rg' := by
  have hs := Reaches.catRead (P := MProg) (w := w) (cat := cat) hOk.le hOk.len hi
  rw [haddr, List.getElem?_eq_getElem hidx] at hs
  cases hb : cat[idx] <;> simp only [hb] at hs
  · obtain ⟨ha, hOk'⟩ := reaches_assign (w := w) (cat := cat) hOk hiF 0 rfl (Nat.zero_le _)
    simpa [List.getD_eq_getElem?_getD, hidx, hb] using ⟨hs.trans ha, hOk'⟩
  · obtain ⟨ha, hOk'⟩ := reaches_assign (w := w) (cat := cat) hOk hiT 1 rfl h1B
    simpa [List.getD_eq_getElem?_getD, hidx, hb] using ⟨hs.trans ha, hOk'⟩

private theorem reaches_unaryField {w pre : List Bool} {B lbl rIdx target : ℕ} {addr : Expr}
    {rg : List ℕ} {τ : List Bool}
    (hiRead : MProg.instr lbl = .inRead addr (lbl + 1) (lbl + 2) (lbl + 2))
    (hiInc : MProg.instr (lbl + 1) = .assign rIdx (add (reg rIdx) (const 1)) lbl)
    (hrIdx : rIdx < MProg.registers) (hlenB : w.length ≤ B) (hOk : MOk B rg)
    (h0 : rg.getD rIdx 0 = 0)
    (haddr : ∀ rg', (∀ i < rIdx, rg'.getD i 0 = rg.getD i 0) →
      addr.eval rg' = pre.length + rg'.getD rIdx 0)
    (henc : ∃ suf, w = pre ++ (List.unaryCode target ++ suf)) :
    MProg.Reaches w (MProg.Running B) ⟨lbl, rg, τ⟩ ⟨lbl + 2, rg.set rIdx target, τ⟩ ∧
    MOk B (rg.set rIdx target) := by
  obtain ⟨suf, hw⟩ := henc
  have hget {j : ℕ} (hj : j ≤ target) : w[pre.length + j]? = some (decide (j < target)) := by
    rw [hw, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.unaryCode, List.append_assoc]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
    · rw [List.getElem?_append_right (by simp)]
      simp
  rcases Reaches.unaryRead (P := MProg) (w := w) (B := B) hiRead hiInc hrIdx (by omega)
      (fun rg' => ∀ i < rIdx, rg'.getD i 0 = rg.getD i 0)
      (fun _ _ h i hi => (getD_set_ne (by omega)).trans (h i hi)) haddr rg τ hOk.le hOk.len h0
      (fun _ _ => rfl) with ⟨u, _, hpt, hpf, hrun, hBu⟩ | ⟨hall, _, _⟩
  · have hu : u = target := by
      rcases lt_trichotomy u target with hlt | rfl | hgt
      · exact absurd (hpf.symm.trans (hget hlt.le)) (by simp [hlt])
      · rfl
      · exact absurd ((hpt target hgt).symm.trans (hget le_rfl)) (by simp)
    exact hu ▸ ⟨hrun, hBu, by simp [hOk.len]⟩
  · have hf := hget le_rfl
    exact absurd ((hall target (List.getElem?_eq_some_iff.mp hf).1).symm.trans hf) (by simp)

private theorem reaches_clog_loop {w : List Bool} {B lInit rTarget rLog rPow target : ℕ}
    (hiInit : MProg.instr lInit = .assign rPow (const 1) (lInit + 1))
    (hi0 : MProg.instr (lInit + 1) = .lt (reg rPow) (reg rTarget) (lInit + 2) (lInit + 4))
    (hi1 : MProg.instr (lInit + 2) = .assign rLog (add (reg rLog) (const 1)) (lInit + 3))
    (hi2 : MProg.instr (lInit + 3) = .assign rPow (mul (const 2) (reg rPow)) (lInit + 1))
    (hLog : rLog < MProg.registers) (hPow : rPow < MProg.registers)
    (hneLT : rLog ≠ rTarget) (hnePT : rPow ≠ rTarget) (hneLP : rLog ≠ rPow)
    (hpB : 2 ^ Nat.clog 2 target ≤ B) (regs : List ℕ) (cat : List Bool)
    (hOk : MOk B regs) (hT : regs.getD rTarget 0 = target) (hL0 : regs.getD rLog 0 = 0) :
    ∃ rg',
      MProg.Reaches w (MProg.Running B) ⟨lInit, regs, cat⟩ ⟨lInit + 4, rg', cat⟩ ∧
      MOk B rg' ∧ (∀ i, i ≠ rLog → i ≠ rPow → rg'.getD i 0 = regs.getD i 0) ∧
      rg'.getD rLog 0 = Nat.clog 2 target ∧ rg'.getD rPow 0 = 2 ^ Nat.clog 2 target := by
  let Post (rg rg' : List ℕ) := MOk B rg' ∧
    (∀ i, i ≠ rLog → i ≠ rPow → rg'.getD i 0 = rg.getD i 0) ∧
    rg'.getD rLog 0 = Nat.clog 2 target ∧ rg'.getD rPow 0 = 2 ^ Nat.clog 2 target
  have hdB : Nat.clog 2 target ≤ B := Nat.lt_two_pow_self.le.trans hpB
  have hloop : ∀ (rem k : ℕ) (rg : List ℕ),
      k + rem = Nat.clog 2 target → MOk B rg →
      rg.getD rTarget 0 = target → rg.getD rLog 0 = k → rg.getD rPow 0 = 2 ^ k →
      ∃ rg', MProg.Reaches w (MProg.Running B) ⟨lInit + 1, rg, cat⟩ ⟨lInit + 4, rg', cat⟩ ∧
        Post rg rg' := by
    intro rem
    induction rem with
    | zero =>
      intro k rg hk hOk0 hTg hLg hPg
      obtain rfl : k = Nat.clog 2 target := by omega
      have hge := Nat.le_pow_clog (by decide : 1 < 2) target
      exact ⟨rg, reaches_lt hOk0 hi0 (by simp only [eval_reg, hPg, hTg,
        show ¬ 2 ^ Nat.clog 2 target < target by omega, ↓reduceIte]),
        hOk0, fun _ _ _ => rfl, hLg, hPg⟩
    | succ rem ih =>
      intro k rg hk hOk0 hTg hLg hPg
      have hlt : 2 ^ k < target := by
        by_contra hge
        have := (Nat.clog_le_iff_le_pow (by decide)).mpr (show target ≤ 2 ^ k by omega)
        omega
      have hs0 := reaches_lt (w := w) (cat := cat) hOk0 hi0 (dst := lInit + 2)
        (by simp only [eval_reg, hPg, hTg, hlt, ↓reduceIte])
      obtain ⟨hs1, hOk1⟩ := reaches_assign (w := w) (cat := cat) hOk0 hi1 (k + 1)
        (by simp only [eval_add, eval_reg, eval_const, hLg]) (by omega)
      obtain ⟨hs2, hOk2⟩ := reaches_assign (w := w) (cat := cat) hOk1 hi2 (2 ^ (k + 1))
        (by simp only [eval_mul, eval_const, eval_reg, getD_set_ne hneLP, hPg, pow_succ'])
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans hpB)
      obtain ⟨rg', htail, hOk', hne', hL', hP'⟩ := ih (k + 1) _ (by omega) hOk2
        ((getD_set_ne hnePT).trans ((getD_set_ne hneLT).trans hTg))
        ((getD_set_ne hneLP.symm).trans (hOk0.getD_set_self hLog)) (hOk1.getD_set_self hPow)
      exact ⟨rg', (hs0.trans (hs1.trans hs2)).trans htail, hOk',
        fun i h1 h2 => (hne' i h1 h2).trans ((getD_set_ne h2.symm).trans (getD_set_ne h1.symm)),
        hL', hP'⟩
  obtain ⟨hsInit, hOk0⟩ := reaches_assign (w := w) (cat := cat) hOk hiInit 1 rfl
    (Nat.one_le_two_pow.trans hpB)
  obtain ⟨rg', hrun, hOk', hne', hL', hP'⟩ :=
    hloop (Nat.clog 2 target) 0 _ (Nat.zero_add _) hOk0
      ((getD_set_ne hnePT).trans hT) ((getD_set_ne hneLP.symm).trans hL0) (hOk.getD_set_self hPow)
  exact ⟨rg', hsInit.trans hrun, hOk',
    fun i h1 h2 => (hne' i h1 h2).trans (getD_set_ne h2.symm), hL', hP'⟩

/-! ### Pure streaming 2-bit threshold automaton and `ZMod (2 ^ m)` value recovery -/

private def thrLoStep (thr bitIdx : ℕ) (b lo : Bool) : Bool :=
  lo || (b && decide (bitIdx < thr))

private def thrAnsStep (thr bitIdx : ℕ) (b lo ans : Bool) : Bool :=
  ans || (b && (decide (thr < bitIdx) || (decide (bitIdx = thr) && lo)))

private def streamThrState (thr x : ℕ) : ℕ → Bool × Bool
  | 0 => (false, false)
  | k + 1 =>
    let s := streamThrState thr x k
    let b := x.testBit k
    (thrLoStep thr k b s.1, thrAnsStep thr k b s.1 s.2)

private theorem streamThrState_fst_iff (thr x : ℕ) :
    ∀ k, (streamThrState thr x k).1 = true ↔ ∃ j < k, j < thr ∧ x.testBit j = true
  | 0 => by simp [streamThrState]
  | k + 1 => by
    simp only [streamThrState, thrLoStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      streamThrState_fst_iff thr x k]
    grind

private theorem streamThrState_snd_iff (thr x : ℕ) :
    ∀ k, (streamThrState thr x k).2 = true ↔
      (∃ j < k, thr < j ∧ x.testBit j = true) ∨
        (thr < k ∧ x.testBit thr = true ∧ ∃ j < thr, x.testBit j = true)
  | 0 => by simp [streamThrState]
  | k + 1 => by
    simp only [streamThrState, thrAnsStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      streamThrState_snd_iff thr x k, streamThrState_fst_iff thr x k]
    grind

private theorem streamThrState_two_pow_lt_iff {m thr x : ℕ} (hx : x < 2 ^ m) (hthr : thr < m) :
    (streamThrState thr x m).2 = true ↔ 2 ^ thr < x := by
  rw [streamThrState_snd_iff, two_pow_lt_iff_testBit hx]
  simp [hthr]

private theorem toMatrix_pow_lt_two_pow_bitWidth (I : MatPowThresholdInstance) (u v : Fin I.n) :
    (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v < 2 ^ I.bitWidth :=
  natMatrix_pow_lt_two_pow (I.toMatrix ℕ)
    (fun a b => Nat.le_of_lt_succ (I.entry a b).isLt)
    (by
      dsimp only [MatPowThresholdInstance.bitWidth]
      omega) u v

private theorem zmod_toMatrix_pow_val (I : MatPowThresholdInstance) (u v : Fin I.n) :
    ((I.toMatrix (ZMod (2 ^ I.bitWidth)) ^ (2 ^ Nat.clog 2 I.steps)) u v).val =
      (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v := by
  have : NeZero (2 ^ I.bitWidth) := ⟨(Nat.two_pow_pos _).ne'⟩
  have hmat : I.toMatrix (ZMod (2 ^ I.bitWidth)) =
      (I.toMatrix ℕ).map (Nat.castRingHom (ZMod (2 ^ I.bitWidth))) :=
    Matrix.ext fun _ _ => rfl
  rw [hmat, ← Matrix.map_pow, Matrix.map_apply]
  change (((I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v : ℕ) : ZMod (2 ^ I.bitWidth)).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (toMatrix_pow_lt_two_pow_bitWidth I u v)]

private theorem bool_xor3_toNat (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) % 2 = (a ^^ b ^^ c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_maj3_toNat (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) / 2 = ((a && b) || (a && c) || (b && c)).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ### Outer streaming extraction and threshold comparison loop (`20 → 43`) -/

private theorem reaches_matPow_call (I : MatPowThresholdInstance) {B l0 c15 c14 : ℕ}
    (hMB : MatPowBounds I B) (topSign : Bool)
    (hi0 : MProg.instr l0 = .assign 15 (const c15) (l0 + 1))
    (hi1 : MProg.instr (l0 + 1) = .assign 16 (const 0) (l0 + 2))
    (hi2 : MProg.instr (l0 + 2) = .assign 14 (const c14) 46)
    (hc15 : c15 = encodeMatPowStack [⟨false, topSign, ⟨0, by decide⟩⟩])
    (hc14B : c14 ≤ B) (rgIn : List ℕ) (ctIn : List Bool) (hOkIn : MOk B rgIn)
    (hI : InstanceRegs I rgIn)
    (hctIn : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ ctIn.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    ∃ rgOut ctOut,
      MReach I B ⟨l0, rgIn, ctIn⟩ ⟨27, rgOut, ctOut⟩ ∧ MOk B rgOut ∧
      (∀ i < 14, rgOut.getD i 0 = rgIn.getD i 0) ∧ rgOut.getD 14 0 = c14 ∧
      MatTapeSpec I.n d m ctIn ctOut
        (Function.update (decodeMatRegFile 0 I.n d m ctIn) ⟨0, by omega⟩
          (decodeMatRegFile 0 I.n d m ctIn ⟨0, by omega⟩ +
            signedOne topSign * (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)))) := by
  intro d m
  obtain ⟨hs0, hOk1⟩ := reaches_assign (w := I.encode) (cat := ctIn) hOkIn hi0 c15 rfl
    (hc15 ▸ encodeMatPowStack_le_bound (by simp) hMB.pow37_le)
  obtain ⟨hs1, hOk2⟩ := reaches_assign (w := I.encode) (cat := ctIn) hOk1 hi1 0 rfl (Nat.zero_le _)
  obtain ⟨hs2, hOkC⟩ := reaches_assign (w := I.encode) (cat := ctIn) hOk2 hi2 c14 rfl hc14B
  let rC := ((rgIn.set 15 c15).set 16 0).set 14 c14
  have hC_lt14 (i : ℕ) (hi : i < 14) : rC.getD i 0 = rgIn.getD i 0 :=
    (getD_set_ne (by omega)).trans ((getD_set_ne (by omega)).trans (getD_set_ne (by omega)))
  obtain ⟨rgOut, ctOut, hmp, hOkOut, hregOut, htape⟩ :=
    reaches_matPow I le_rfl codeAt_blocks.1 codeAt_blocks.2.1 codeAt_blocks.2.2 hMB topSign rC ctIn
      hOkC (hI.of_eq 14 (by decide) hC_lt14)
      ((getD_set_ne (by decide)).trans
        ((getD_set_ne (by decide)).trans ((hOkIn.getD_set_self (by decide)).trans hc15)))
      ((getD_set_ne (by decide)).trans (hOk1.getD_set_self (by decide))) hctIn
  exact ⟨rgOut, ctOut, ((hs0.trans hs1).trans hs2).trans hmp, hOkOut,
    fun i hi => (hregOut i (by omega)).trans (hC_lt14 i hi),
    (hregOut 14 (by decide)).trans (hOk2.getD_set_self (by decide)), htape⟩

private theorem reaches_outerBit_threshold (I : MatPowThresholdInstance) {B bitIdx : ℕ}
    (h1B : 1 ≤ B) (xBit lo ans : Bool) (rg33 : List ℕ) (catPlus : List Bool) (hOk33 : MOk B rg33)
    (h4 : rg33.getD 4 0 = I.thr) (h9 : rg33.getD 9 0 = bitIdx)
    (h26 : rg33.getD 26 0 = xBit.toNat) (h12 : rg33.getD 12 0 = lo.toNat)
    (h13 : rg33.getD 13 0 = ans.toNat) :
    ∃ rg39, MReach I B ⟨33, rg33, catPlus⟩ ⟨39, rg39, catPlus⟩ ∧ MOk B rg39 ∧
      (∀ i < 12, rg39.getD i 0 = rg33.getD i 0) ∧
      rg39.getD 12 0 = (thrLoStep I.thr bitIdx xBit lo).toNat ∧
      rg39.getD 13 0 = (thrAnsStep I.thr bitIdx xBit lo ans).toNat := by
  have hs33 := reaches_lt (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 33 = _)
    (dst := if xBit then 34 else 39) (by cases xBit <;> simp [-List.getD_eq_getElem?_getD, h26])
  cases xBit with
  | false =>
    exact ⟨rg33, by simpa only [Bool.false_eq_true, ↓reduceIte] using hs33, hOk33,
      fun _ _ => rfl, by simpa [thrLoStep] using h12, by simpa [thrAnsStep] using h13⟩
  | true =>
    simp only [↓reduceIte] at hs33
    have hs34 := reaches_lt (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 34 = _)
      (dst := if bitIdx < I.thr then 35 else 36) (by simp only [eval_reg, h9, h4])
    obtain ⟨hs38, hOk38⟩ :=
      reaches_assign (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 38 = _) 1 rfl h1B
    rcases lt_trichotomy bitIdx I.thr with hlt | rfl | hgt
    · obtain ⟨hs35, hOk35⟩ :=
        reaches_assign (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 35 = _) 1 rfl h1B
      exact ⟨rg33.set 12 1, (hs33.trans (by simpa [hlt] using hs34)).trans hs35, hOk35,
        fun _ hi => getD_set_ne (by omega),
        (hOk33.getD_set_self (by decide)).trans (by simp [thrLoStep, hlt]),
        (getD_set_ne (by decide)).trans (h13.trans (by simp [thrAnsStep,
          show ¬ I.thr < bitIdx by omega, show bitIdx ≠ I.thr by omega]))⟩
    · have hs36 := reaches_lt (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 36 = _)
        (dst := 37) (by simp only [eval_reg, h4, h9, Nat.lt_irrefl, ↓reduceIte])
      have hs37 := reaches_lt (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 37 = _)
        (dst := if lo then 38 else 39) (by cases lo <;> simp [-List.getD_eq_getElem?_getD, h12])
      have hto37 := (hs33.trans (by simpa using hs34)).trans hs36
      cases lo
      · exact ⟨rg33, hto37.trans (by simpa using hs37), hOk33, fun _ _ => rfl,
          h12.trans (by simp [thrLoStep]), h13.trans (by simp [thrAnsStep])⟩
      · exact ⟨rg33.set 13 1, (hto37.trans (by simpa using hs37)).trans hs38, hOk38,
          fun _ hi => getD_set_ne (by omega),
          (getD_set_ne (by decide)).trans (h12.trans (by simp [thrLoStep])),
          (hOk33.getD_set_self (by decide)).trans (by simp [thrAnsStep])⟩
    · have hs36 := reaches_lt (w := I.encode) (cat := catPlus) hOk33 (rfl : MProg.instr 36 = _)
        (dst := 38) (by simp only [eval_reg, h4, h9, hgt, ↓reduceIte])
      have hnotlt : ¬ bitIdx < I.thr := by omega
      exact ⟨rg33.set 13 1, ((hs33.trans (by simpa [hnotlt] using hs34)).trans hs36).trans hs38,
        hOk38, fun _ hi => getD_set_ne (by omega),
        (getD_set_ne (by decide)).trans (h12.trans (by simp [thrLoStep, hnotlt])),
        (hOk33.getD_set_self (by decide)).trans (by simp [thrAnsStep, hgt])⟩

private theorem reaches_outerBit_extract (I : MatPowThresholdInstance) {B bitIdx : ℕ}
    (h1B : 1 ≤ B) (baseVal powVal : ZMod (2 ^ I.bitWidth))
    (snap : Bool) (hsnap : snap = baseVal.val.testBit bitIdx) (rg27a : List ℕ) (catPlus : List Bool)
    (hOk27a : MOk B rg27a) (hI : InstanceRegs I rg27a) (h9 : rg27a.getD 9 0 = bitIdx)
    (h10 : rg27a.getD 10 0 = snap.toNat)
    (h11 : rg27a.getD 11 0 = (extractCarry baseVal.val (baseVal + powVal).val bitIdx).toNat)
    (h14 : rg27a.getD 14 0 = 0)
    (haddr_lt : flatMatAddr 0 I.n I.bitWidth 0 I.s I.t bitIdx < catPlus.length)
    (hafter : catPlus.getD (flatMatAddr 0 I.n I.bitWidth 0 I.s I.t bitIdx) false =
      (baseVal + powVal).val.testBit bitIdx) :
    let xBit := extractBit baseVal.val (baseVal + powVal).val bitIdx
    let carryNext := extractCarry baseVal.val (baseVal + powVal).val (bitIdx + 1)
    let after := catPlus.getD (flatMatAddr 0 I.n I.bitWidth 0 I.s I.t bitIdx) false
    let rg33 := ((rg27a.set 25 after.toNat).set 26 xBit.toNat).set 11 carryNext.toNat
    MReach I B ⟨27, rg27a, catPlus⟩ ⟨33, rg33, catPlus⟩ ∧ MOk B rg33 ∧
    (∀ i < 14, i ≠ 11 → rg33.getD i 0 = rg27a.getD i 0) ∧
    rg33.getD 11 0 = carryNext.toNat ∧ rg33.getD 26 0 = xBit.toNat := by
  intro xBit carryNext after rg33
  let carryCur := extractCarry baseVal.val (baseVal + powVal).val bitIdx
  have hs27a := reaches_lt (w := I.encode) (cat := catPlus) hOk27a (rfl : MProg.instr 27 = _)
    (dst := 28) (by simp only [eval_const, eval_reg, h14, Nat.lt_irrefl, ↓reduceIte])
  obtain ⟨h28_31, hOk31⟩ := reaches_catRead_toReg (w := I.encode) (rfl : MProg.instr 28 = _)
    rfl rfl h1B hOk27a
    (by simp only [eval_matAddrExpr, eval_const, eval_reg, hI.r0, hI.r1, hI.r2, hI.r8, h9])
    haddr_lt
  have hxf : (after.toNat + snap.toNat + carryCur.toNat) % 2 = xBit.toNat := by
    rw [show xBit = (after ^^ snap ^^ carryCur) by
      simp only [xBit, extractBit, after, hsnap, carryCur, hafter]]
    exact bool_xor3_toNat after snap carryCur
  have hcf : (snap.toNat + xBit.toNat + carryCur.toNat) / 2 = carryNext.toNat := by
    rw [show carryNext = ((snap && xBit) || (snap && carryCur) || (xBit && carryCur)) by
      simp [carryNext, extractCarry, hsnap, xBit, extractBit, carryCur]]
    exact bool_maj3_toNat snap xBit carryCur
  dsimp only [after, carryCur] at hxf hcf
  obtain ⟨hs31, hOk32⟩ := reaches_assign (w := I.encode) (cat := catPlus) hOk31
    (rfl : MProg.instr 31 = _) xBit.toNat
    (by simp only [eval_mod, eval_add, eval_reg, eval_const,
      hOk27a.getD_set_self (i := 25) (by decide), getD_set_ne (show 25 ≠ 10 by decide),
      getD_set_ne (show 25 ≠ 11 by decide), h10, h11, hxf]) (by cases xBit <;> simp [h1B])
  obtain ⟨hs32, hOk33⟩ := reaches_assign (w := I.encode) (cat := catPlus) hOk32
    (rfl : MProg.instr 32 = _) carryNext.toNat
    (by simp only [eval_div, eval_add, eval_reg, eval_const, getD_set_ne (show 26 ≠ 10 by decide),
      getD_set_ne (show 25 ≠ 10 by decide), hOk31.getD_set_self (i := 26) (by decide),
      getD_set_ne (show 26 ≠ 11 by decide), getD_set_ne (show 25 ≠ 11 by decide), h10, h11, hcf])
    (by cases carryNext <;> simp [h1B])
  exact ⟨((hs27a.trans h28_31).trans hs31).trans hs32, hOk33,
    fun _ hi hne => (getD_set_ne hne.symm).trans ((getD_set_ne (by omega)).trans
      (getD_set_ne (by omega))),
    hOk32.getD_set_self (by decide),
    (getD_set_ne (by decide)).trans (hOk31.getD_set_self (by decide))⟩

private theorem reaches_outerBit_restore (I : MatPowThresholdInstance) {B bitIdx : ℕ}
    (hMB : MatPowBounds I B) (hbit : bitIdx < I.bitWidth) (τ catPlus : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length)
    (htape : MatTapeSpec I.n (Nat.clog 2 I.steps) I.bitWidth τ catPlus
      (Function.update (decodeMatRegFile 0 I.n (Nat.clog 2 I.steps) I.bitWidth τ) ⟨0, by omega⟩
        (decodeMatRegFile 0 I.n (Nat.clog 2 I.steps) I.bitWidth τ ⟨0, by omega⟩ +
          signedOne true * I.toMatrix (ZMod (2 ^ I.bitWidth)) ^ (2 ^ Nat.clog 2 I.steps))))
    (rg39 : List ℕ) (hOk39 : MOk B rg39) (hI : InstanceRegs I rg39) (h9 : rg39.getD 9 0 = bitIdx) :
    ∃ rgNext, MReach I B ⟨39, rg39, catPlus⟩ ⟨20, rgNext, τ⟩ ∧ MOk B rgNext ∧
      (∀ i < 14, i ≠ 9 → rgNext.getD i 0 = rg39.getD i 0) ∧ rgNext.getD 9 0 = bitIdx + 1 := by
  have hm2B := hMB.two_bitWidth_le
  obtain ⟨rg27b, catRest, hmp_sub, hOk27b, hreg27b, h27b_14, htape_rest⟩ :=
    reaches_matPow_call I (l0 := 39) (c15 := 1) (c14 := 1) hMB false rfl rfl rfl (by decide)
      hMB.one_le rg39 catPlus hOk39 hI (htape.len.symm ▸ hcat_fits)
  have hcat_eq : catRest = τ :=
    (htape.trans (by simpa [htape.mats, Function.update_idem, signedOne, add_assoc] using
      htape_rest)).cat_eq
  rw [hcat_eq] at hmp_sub
  have hs27b := reaches_lt (w := I.encode) (cat := τ) hOk27b (rfl : MProg.instr 27 = _) (dst := 42)
    (by simp only [eval_const, eval_reg, h27b_14, Nat.zero_lt_one, ↓reduceIte])
  obtain ⟨hs42, hOkNext⟩ := reaches_assign (w := I.encode) (cat := τ) hOk27b
    (rfl : MProg.instr 42 = _) (bitIdx + 1)
    (by simp only [eval_add, eval_reg, eval_const, hreg27b 9 (by decide), h9]) (by omega)
  exact ⟨rg27b.set 9 (bitIdx + 1), (hmp_sub.trans hs27b).trans hs42, hOkNext,
    fun i hi hne => (getD_set_ne hne.symm).trans (hreg27b i hi), hOk27b.getD_set_self (by decide)⟩

private theorem getD_flatMatAddr_eq_testBit {n d m r u v b : ℕ} {ct : List Bool}
    (hr : r < 2 * d + 1) (hu : u < n) (hv : v < n) (hb : b < m) {x : ZMod (2 ^ m)}
    (hx : decodeMatRegFile 0 n d m ct ⟨r, hr⟩ ⟨u, hu⟩ ⟨v, hv⟩ = x) :
    ct.getD (flatMatAddr 0 n m r u v b) false = x.val.testBit b := by
  simpa [← hx, decodeMatRegFile, flatMatEntryBits, toBits] using
    (congrFun (toBits_ofBits (flatMatEntryBits 0 n m ct r u v)) ⟨b, hb⟩).symm

private theorem reaches_outerBit (I : MatPowThresholdInstance) {B : ℕ}
    (hMB : MatPowBounds I B) (τ : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let baseVal : ZMod (2 ^ m) := decodeMatRegFile 0 I.n d m τ ⟨0, by omega⟩ I.s I.t
    let powVal : ZMod (2 ^ m) := (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)) I.s I.t
    ∀ (rem bitIdx : ℕ) (rg : List ℕ),
      bitIdx + rem = m → MOk B rg → InstanceRegs I rg → rg.getD 9 0 = bitIdx →
      rg.getD 11 0 = (extractCarry baseVal.val (baseVal + powVal).val bitIdx).toNat →
      rg.getD 12 0 = (streamThrState I.thr powVal.val bitIdx).1.toNat →
      rg.getD 13 0 = (streamThrState I.thr powVal.val bitIdx).2.toNat →
      ∃ rg', MReach I B ⟨20, rg, τ⟩ ⟨43, rg', τ⟩ ∧ MOk B rg' ∧
        rg'.getD 13 0 = (streamThrState I.thr powVal.val m).2.toNat := by
  intro d m baseVal powVal rem
  induction rem with
  | zero =>
    intro bitIdx rg hbm hOk_ hI_ h9_ _ _ h13_
    obtain rfl : bitIdx = m := by omega
    exact ⟨rg, reaches_lt hOk_ (rfl : MProg.instr 20 = _) (dst := 43)
      (by simp only [eval_reg, h9_, hI_.r8, m, Nat.lt_irrefl, ↓reduceIte]), hOk_, h13_⟩
  | succ rem ih =>
    intro bitIdx rg hbm hOk_ hI_ h9_ h11_ h12_ h13_
    have hbit : bitIdx < m := by omega
    have haddr_lt : flatMatAddr 0 I.n m 0 I.s I.t bitIdx < τ.length :=
      (flatMatAddr_lt (by omega) I.s.isLt I.t.isLt hbit).trans_le hcat_fits
    have hs20 := reaches_lt (w := I.encode) (cat := τ) hOk_ (rfl : MProg.instr 20 = _) (dst := 21)
      (by simp only [eval_reg, h9_, hI_.r8, m, hbit, ↓reduceIte])
    obtain ⟨h21_24, hOk24⟩ := reaches_catRead_toReg (w := I.encode) (rfl : MProg.instr 21 = _)
      rfl rfl hMB.one_le hOk_
      (by simp only [eval_matAddrExpr, eval_const, eval_reg, hI_.r0, hI_.r1, hI_.r2, hI_.r8,
        h9_, m]) haddr_lt
    obtain ⟨rg27a, catPlus, hmp_plus, hOk27a, hreg27a, h27a_14, htape_plus⟩ :=
      reaches_matPow_call I (l0 := 24) (c15 := 10) (c14 := 0) hMB true rfl rfl rfl (by decide)
        (Nat.zero_le _) _ τ hOk24 (hI_.of_eq 10 (by decide) fun _ hi => getD_set_ne (by omega))
        hcat_fits
    have h27a_pres (i : ℕ) (hi : i < 14) (hne : i ≠ 10) : rg27a.getD i 0 = rg.getD i 0 :=
      (hreg27a i hi).trans (getD_set_ne hne.symm)
    obtain ⟨h27_33, hOk33, h33_pres, h33_11, h33_26⟩ :=
      reaches_outerBit_extract I hMB.one_le baseVal powVal _
        (getD_flatMatAddr_eq_testBit (by omega) I.s.isLt I.t.isLt hbit rfl) rg27a catPlus
        hOk27a (hI_.of_eq 10 (by decide) fun i hi => h27a_pres i (by omega) (by omega))
        ((h27a_pres 9 (by decide) (by decide)).trans h9_)
        ((hreg27a 10 (by decide)).trans (hOk_.getD_set_self (by decide)))
        ((h27a_pres 11 (by decide) (by decide)).trans h11_) h27a_14
        (htape_plus.len.symm ▸ haddr_lt)
        (getD_flatMatAddr_eq_testBit (by omega) I.s.isLt I.t.isLt hbit (by
          simpa [baseVal, powVal, signedOne] using
            congrFun (congrFun (congrFun htape_plus.mats ⟨0, by omega⟩) I.s) I.t))
    have h33_eq (i : ℕ) (hi : i < 14) (h10 : i ≠ 10) (h11 : i ≠ 11) : _ = rg.getD i 0 :=
      (h33_pres i hi h11).trans (h27a_pres i hi h10)
    obtain ⟨rg39, hrun33_39, hOk39, h39_lt12, h39_12, h39_13⟩ :=
      reaches_outerBit_threshold I hMB.one_le (powVal.val.testBit bitIdx)
        (streamThrState I.thr powVal.val bitIdx).1 (streamThrState I.thr powVal.val bitIdx).2
        _ catPlus hOk33 ((h33_eq 4 (by decide) (by decide) (by decide)).trans hI_.r4)
        ((h33_eq 9 (by decide) (by decide) (by decide)).trans h9_)
        (h33_26.trans (congrArg Bool.toNat (extractBit_zmod_add baseVal powVal ⟨bitIdx, hbit⟩)))
        ((h33_eq 12 (by decide) (by decide) (by decide)).trans h12_)
        ((h33_eq 13 (by decide) (by decide) (by decide)).trans h13_)
    have h39_lt10 (i : ℕ) (hi : i < 10) : rg39.getD i 0 = rg.getD i 0 :=
      (h39_lt12 i (by omega)).trans (h33_eq i (by omega) (by omega) (by omega))
    obtain ⟨rgNext, hrest39, hOkN, hN_pres, hN_9⟩ :=
      reaches_outerBit_restore I hMB hbit τ catPlus hcat_fits htape_plus rg39 hOk39
        (hI_.of_eq 10 (by decide) h39_lt10) ((h39_lt10 9 (by decide)).trans h9_)
    obtain ⟨rg', htail, hOk', h13'⟩ :=
      ih (bitIdx + 1) rgNext (by omega) hOkN
        (hI_.of_eq 9 (by decide) fun i hi =>
          (hN_pres i (by omega) (by omega)).trans (h39_lt10 i (by omega))) hN_9
        ((hN_pres 11 (by decide) (by decide)).trans ((h39_lt12 11 (by decide)).trans h33_11))
        ((hN_pres 12 (by decide) (by decide)).trans h39_12)
        ((hN_pres 13 (by decide) (by decide)).trans h39_13)
    exact ⟨rg', (((((hs20.trans h21_24).trans hmp_plus).trans h27_33).trans hrun33_39).trans
      hrest39).trans htail, hOk', h13'⟩

/-! ### Polynomial bounds, header/setup verification, and `MatPowThreshold ∈ CL` -/

private theorem matPowThreshold_bounds (I : MatPowThresholdInstance) :
    let B := (I.encode.length + 1) ^ 18
    let d := Nat.clog 2 I.steps
    MatPowBounds I B ∧ I.encode.length ≤ B ∧ 2 ^ d ≤ B ∧ 2 ^ Nat.clog 2 I.n ≤ B ∧
      (2 * d + 1) * I.n * I.n * I.bitWidth ≤ matPowThresholdCatPoly.eval I.encode.length := by
  intro B d
  set N := I.encode.length
  let clogN := Nat.clog 2 I.n
  have hN_eq : N = I.headerLen + 2 * I.n ^ 2 := I.length_encode
  have hhdr_eq : I.headerLen = I.n + I.s + I.t + I.steps + I.thr + 5 := rfl
  have hN_ge5 : 5 ≤ N := by omega
  have hd_le : d ≤ I.steps := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hclogN_le : clogN ≤ I.n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have h2d_lt : 2 ^ d < 2 * I.steps := Nat.pow_clog_lt_mul Nat.one_lt_two I.stepsPos.ne'
  have h2clogN_lt : 2 ^ clogN < 2 * I.n := Nat.pow_clog_lt_mul Nat.one_lt_two I.n_pos.ne'
  have h37B : 37 ^ (d + 1) ≤ B := calc
    37 ^ (d + 1) ≤ (2 ^ 6) ^ (d + 1) := Nat.pow_le_pow_left (by decide) _
    _ = (2 * 2 ^ d) ^ 6 := by rw [← pow_mul, mul_comm 6, pow_mul, pow_succ' 2 d]
    _ ≤ (4 * N) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    _ = 4096 * N ^ 6 := by ring
    _ ≤ (N + 1) ^ 12 * (N + 1) ^ 6 := Nat.mul_le_mul
        ((show 4096 ≤ 6 ^ 12 by decide).trans (Nat.pow_le_pow_left (by omega) 12))
        (Nat.pow_le_pow_left (Nat.le_succ N) 6)
    _ = (N + 1) ^ 18 := by ring
  have hB_ge : N ^ 3 + 3 * N ^ 2 + 3 * N + 1 ≤ B := by
    simpa only [show (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 by ring] using
      Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by decide : 3 ≤ 18)
  have hm_le : I.bitWidth ≤ 2 * N ^ 2 + 3 * N + 2 := by
    have : 2 ^ d * (clogN + 1) ≤ (2 * N) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [MatPowThresholdInstance.bitWidth]
    nlinarith
  have hpoly : (2 * d + 1) * I.n * I.n * I.bitWidth ≤ matPowThresholdCatPoly.eval N := by
    rw [matPowThresholdCatPoly_eval, mul_assoc (2 * d + 1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by nlinarith)) hm_le
  exact ⟨⟨by nlinarith only [hm_le, hB_ge, hN_ge5], h37B⟩, by nlinarith only [hB_ge, hN_ge5],
    by nlinarith only [h2d_lt, hN_eq, hhdr_eq, hB_ge, hN_ge5],
    by dsimp only [clogN] at h2clogN_lt
       nlinarith only [h2clogN_lt, hN_eq, hhdr_eq, hB_ge, hN_ge5], hpoly⟩

private theorem reaches_read_header (I : MatPowThresholdInstance) {B : ℕ} (τ : List Bool)
    (hlenB : I.encode.length ≤ B) :
    ∃ r10, MReach I B (MProg.initCfg τ) ⟨10, r10, τ⟩ ∧ MOk B r10 ∧
      r10.getD 0 0 = I.n ∧ r10.getD 1 0 = I.s ∧ r10.getD 2 0 = I.t ∧
      r10.getD 3 0 = I.steps ∧ r10.getD 4 0 = I.thr ∧ ∀ i, 5 ≤ i → r10.getD i 0 = 0 := by
  let r0 : List ℕ := List.replicate 28 0
  let r1 := r0.set 0 I.n
  let r2 := r1.set 1 I.s
  let r3 := r2.set 2 I.t
  let r4 := r3.set 3 I.steps
  let r5 := r4.set 4 I.thr
  let u0 := List.unaryCode I.n
  let u1 := u0 ++ List.unaryCode I.s
  let u2 := u1 ++ List.unaryCode I.t
  let u3 := u2 ++ List.unaryCode I.steps
  have hadd (a b c : ℕ) : a + c + (b + 1) = a + b + (c + 1) := by omega
  have hu0 : u0.length = I.n + 1 := List.length_unaryCode _
  have hu1 : u1.length = I.n + I.s + 2 := by
    rw [List.length_append, hu0, List.length_unaryCode, hadd]
  have hu2 : u2.length = I.n + I.s + I.t + 3 := by
    rw [List.length_append, hu1, List.length_unaryCode, hadd]
  have hu3 : u3.length = I.n + I.s + I.t + I.steps + 4 := by
    rw [List.length_append, hu2, List.length_unaryCode, hadd]
  have hOk0 : MOk B r0 := ⟨fun x hx => (List.mem_replicate.mp hx).2 ▸ Nat.zero_le _, rfl⟩
  obtain ⟨hr0, hOk1⟩ := reaches_unaryField (w := I.encode) (pre := []) (lbl := 0) (rIdx := 0)
    (target := I.n) (rg := r0) (τ := τ) rfl rfl (by decide) hlenB hOk0 rfl (fun _ _ => by simp)
    (by simp [MatPowThresholdInstance.encode, List.append_assoc])
  obtain ⟨hr1, hOk2⟩ := reaches_unaryField (w := I.encode) (pre := u0) (lbl := 2) (rIdx := 1)
    (target := I.s) (rg := r1) (τ := τ) rfl rfl (by decide) hlenB hOk1 rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, hu0, h 0 (by decide)]
      rfl)
    (by simp [u0, MatPowThresholdInstance.encode, List.append_assoc])
  obtain ⟨hr2, hOk3⟩ := reaches_unaryField (w := I.encode) (pre := u1) (lbl := 4) (rIdx := 2)
    (target := I.t) (rg := r2) (τ := τ) rfl rfl (by decide) hlenB hOk2 rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, hu1, h 0 (by decide), h 1 (by decide)]
      rfl)
    (by simp [u1, u0, MatPowThresholdInstance.encode, List.append_assoc])
  obtain ⟨hr3, hOk4⟩ := reaches_unaryField (w := I.encode) (pre := u2) (lbl := 6) (rIdx := 3)
    (target := I.steps) (rg := r3) (τ := τ) rfl rfl (by decide) hlenB hOk3 rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, hu2, h 0 (by decide), h 1 (by decide),
        h 2 (by decide)]
      rfl)
    (by simp [u2, u1, u0, MatPowThresholdInstance.encode, List.append_assoc])
  obtain ⟨hr4, hOk5⟩ := reaches_unaryField (w := I.encode) (pre := u3) (lbl := 8) (rIdx := 4)
    (target := I.thr) (rg := r4) (τ := τ) rfl rfl (by decide) hlenB hOk4 rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, hu3, h 0 (by decide), h 1 (by decide),
        h 2 (by decide), h 3 (by decide)]
      rfl)
    (by simp [u3, u2, u1, u0, MatPowThresholdInstance.encode, List.append_assoc])
  refine ⟨r5, (((hr0.trans hr1).trans hr2).trans hr3).trans hr4, hOk5, rfl, rfl, rfl, rfl, rfl,
    fun i hi => ?_⟩
  simp only [r5, r4, r3, r2, r1, getD_set_ne (show 4 ≠ i by omega),
    getD_set_ne (show 3 ≠ i by omega), getD_set_ne (show 2 ≠ i by omega),
    getD_set_ne (show 1 ≠ i by omega), getD_set_ne (show 0 ≠ i by omega),
    r0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem reaches_setup_params (I : MatPowThresholdInstance) {B : ℕ} (τ : List Bool)
    (hmB : I.bitWidth ≤ B) (hhdrB : I.headerLen ≤ B)
    (h2dB : 2 ^ Nat.clog 2 I.steps ≤ B) (h2clogNB : 2 ^ Nat.clog 2 I.n ≤ B)
    (r10 : List ℕ) (hOk10 : MOk B r10)
    (h10_0 : r10.getD 0 0 = I.n) (h10_1 : r10.getD 1 0 = I.s) (h10_2 : r10.getD 2 0 = I.t)
    (h10_3 : r10.getD 3 0 = I.steps) (h10_4 : r10.getD 4 0 = I.thr)
    (h10_hi : ∀ i, 5 ≤ i → r10.getD i 0 = 0) :
    ∃ r20, MReach I B ⟨10, r10, τ⟩ ⟨20, r20, τ⟩ ∧ MOk B r20 ∧ InstanceRegs I r20 ∧
      r20.getD 9 0 = 0 ∧ r20.getD 11 0 = 0 ∧ r20.getD 12 0 = 0 ∧ r20.getD 13 0 = 0 := by
  obtain ⟨hs10, hOk11⟩ := reaches_assign (w := I.encode) (cat := τ) hOk10 (rfl : MProg.instr 10 = _)
    I.headerLen (by simp only [eval_add, eval_reg, eval_const, h10_0, h10_1, h10_2, h10_3, h10_4,
      MatPowThresholdInstance.headerLen]) hhdrB
  obtain ⟨r15, hclog_steps, hOk15, h15_ne, h15_6, h15_7⟩ := reaches_clog_loop
    (w := I.encode) (B := B) (lInit := 11) (rTarget := 3) (rLog := 6) (rPow := 7)
    (target := I.steps) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    h2dB _ τ hOk11 ((getD_set_ne (by decide)).trans h10_3)
    ((getD_set_ne (by decide)).trans (h10_hi 6 (by decide)))
  obtain ⟨r19, hclog_n, hOk19, h19_ne, h19_24, _⟩ := reaches_clog_loop
    (w := I.encode) (B := B) (lInit := 15) (rTarget := 0) (rLog := 24) (rPow := 25)
    (target := I.n) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    h2clogNB r15 τ hOk15
    ((h15_ne 0 (by decide) (by decide)).trans ((getD_set_ne (by decide)).trans h10_0))
    ((h15_ne 24 (by decide) (by decide)).trans ((getD_set_ne (by decide)).trans
      (h10_hi 24 (by decide))))
  have h19_pres (i : ℕ) (hi : i ≤ 4 ∨ 9 ≤ i ∧ i ≤ 13) : r19.getD i 0 = r10.getD i 0 :=
    (h19_ne i (by omega) (by omega)).trans ((h15_ne i (by omega) (by omega)).trans
      (getD_set_ne (by omega)))
  obtain ⟨hs19, hOk20⟩ := reaches_assign (w := I.encode) (cat := τ) hOk19 (rfl : MProg.instr 19 = _)
    I.bitWidth (by simp only [eval_add, eval_mul, eval_reg, eval_const,
      (h19_ne 7 (by decide) (by decide)).trans h15_7, h19_24,
      (h19_pres 4 (by decide)).trans h10_4, MatPowThresholdInstance.bitWidth]) hmB
  have h20 (i : ℕ) (hi : i ≤ 4 ∨ 9 ≤ i ∧ i ≤ 13) :
      (r19.set 8 I.bitWidth).getD i 0 = r10.getD i 0 :=
    (getD_set_ne (by omega)).trans (h19_pres i hi)
  exact ⟨r19.set 8 I.bitWidth, ((hs10.trans hclog_steps).trans hclog_n).trans hs19, hOk20,
    ⟨(h20 0 (by decide)).trans h10_0, (h20 1 (by decide)).trans h10_1,
     (h20 2 (by decide)).trans h10_2, (h20 4 (by decide)).trans h10_4,
     (getD_set_ne (by decide)).trans ((h19_ne 5 (by decide) (by decide)).trans
       ((h15_ne 5 (by decide) (by decide)).trans (hOk10.getD_set_self (by decide)))),
     (getD_set_ne (by decide)).trans ((h19_ne 6 (by decide) (by decide)).trans h15_6),
     hOk19.getD_set_self (by decide)⟩,
    (h20 9 (by decide)).trans (h10_hi 9 (by decide)),
    (h20 11 (by decide)).trans (h10_hi 11 (by decide)),
    (h20 12 (by decide)).trans (h10_hi 12 (by decide)),
    (h20 13 (by decide)).trans (h10_hi 13 (by decide))⟩

/-- Full bounded execution of `matPowThresholdCatProgram`: for any instance `I` and any catalytic
bit-string `τ` of length at least `(2 * ⌈log₂ steps⌉ + 1) * n ^ 2 * I.bitWidth`, the program halts
with `cEnd.cat = τ` (exact bit-for-bit catalytic tape restoration) and exact threshold verdict
`decide (I ∈ MatPowThreshold)`. -/
theorem matPowThresholdCatProgram_reaches (I : MatPowThresholdInstance) (τ : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length) :
    let B := (I.encode.length + 1) ^ 18
    ∃ cEnd,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        (matPowThresholdCatProgram.initCfg τ) cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧
      cEnd.regs.length = matPowThresholdCatProgram.registers ∧
      cEnd.label ≤ matPowThresholdCatProgram.code.length ∧
      cEnd.cat = τ ∧
      matPowThresholdCatProgram.instr cEnd.label =
        .halt (open scoped Classical in decide (I ∈ MatPowThreshold)) := by
  intro B
  let d := Nat.clog 2 I.steps
  let m := I.bitWidth
  obtain ⟨hMB, hlenB, h2dB, h2clogNB, _⟩ := matPowThreshold_bounds I
  obtain ⟨r10, hread, hOk10, h10_0, h10_1, h10_2, h10_3, h10_4, h10_hi⟩ :=
    reaches_read_header I (B := B) τ hlenB
  have hhdrB : I.headerLen ≤ B := by
    have := I.length_encode
    omega
  have hmB : I.bitWidth ≤ B := (Nat.le_mul_of_pos_left _ (by decide)).trans hMB.two_bitWidth_le
  obtain ⟨r20, hsetup, hOk20, hI20, h20_9, h20_11, h20_12, h20_13⟩ :=
    reaches_setup_params I τ hmB hhdrB h2dB h2clogNB r10 hOk10 h10_0 h10_1 h10_2 h10_3 h10_4 h10_hi
  let powVal : ZMod (2 ^ m) := (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)) I.s I.t
  obtain ⟨rg43, hloop, hOk43, h13_43⟩ :=
    reaches_outerBit I hMB τ hcat_fits m 0 r20 (Nat.zero_add m) hOk20 hI20 h20_9 h20_11 h20_12
      h20_13
  have hans_iff : (streamThrState I.thr powVal.val m).2 = true ↔ I ∈ MatPowThreshold := by
    have hthr_lt_m : I.thr < m := by
      dsimp only [m, MatPowThresholdInstance.bitWidth]
      omega
    have hval_eq : powVal.val = (I.toMatrix ℕ ^ (2 ^ d)) I.s I.t := zmod_toMatrix_pow_val I I.s I.t
    rw [mem_MatPowThreshold, ← hval_eq]
    exact streamThrState_two_pow_lt_iff (hval_eq ▸ toMatrix_pow_lt_two_pow_bitWidth I I.s I.t)
      hthr_lt_m
  open scoped Classical in
  have hans_eq : (streamThrState I.thr powVal.val m).2 = decide (I ∈ MatPowThreshold) := by
    cases h : (streamThrState I.thr powVal.val m).2 <;> simp [← hans_iff, h]
  dsimp only [powVal, m, d] at hans_eq
  have hs43 := reaches_lt (w := I.encode) (cat := τ) hOk43 (rfl : MProg.instr 43 = _)
    (dst := if I ∈ MatPowThreshold then 44 else 45)
    (by
      open scoped Classical in
      by_cases hmem : I ∈ MatPowThreshold <;>
        simp [-List.getD_eq_getElem?_getD, h13_43, hans_eq, hmem])
  refine ⟨⟨if I ∈ MatPowThreshold then 44 else 45, rg43, τ⟩,
    ((hread.trans hsetup).trans hloop).trans hs43, hOk43.le, hOk43.len, ?_, rfl, ?_⟩
  · split_ifs <;> simp [code_length]
  · by_cases hmem : I ∈ MatPowThreshold <;>
      simp only [hmem, ↓reduceIte, decide_true, decide_false] <;> rfl

/-- **Catalytic `ZMod (2 ^ m)` matrix powering threshold lies in `CL`**
(`MatPowThreshold ∈ Cslib.Complexity.CL encMatPowThreshold`)
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem MatPowThreshold_mem_CL : MatPowThreshold ∈ CL encMatPowThreshold :=
  matPowThresholdCatProgram.mem_CL 18 matPowThresholdCatPoly fun I τ hlen =>
    matPowThresholdCatProgram_reaches I τ (by
      rw [hlen, encMatPowThreshold_apply]
      exact (matPowThreshold_bounds I).2.2.2.2)

end Cslib.Complexity
