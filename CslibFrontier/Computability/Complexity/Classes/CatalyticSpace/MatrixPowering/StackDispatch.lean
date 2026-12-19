/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.ArithBlocks
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Iterative `matPowIterStep` stack-machine dispatcher for catalytic counter programs

Defines the `CatalyticCounterProgram`-polymorphic 28-instruction base-37 stack dispatcher
`Cslib.Complexity.MatrixPowering.matDispatchBlock` simulating `Cslib.Catalytic.matPowIterStep`
over `ZMod (2 ^ I.bitWidth)`, and proves its full iteration specification
`Cslib.Complexity.MatrixPowering.reaches_matPow`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.MatrixPowering

open _root_.Turing _root_.Turing.CounterProgram.Expr
open _root_.Turing.CounterProgram (Expr)
open Cslib.Catalytic
open CatalyticCounterProgram (Reaches)

/-- 28-instruction iterative `matPowIterStep` base-37 stack dispatcher starting at `base`, exiting
to `ret` when the stack empties, calling `matLeafBlock` at `lLeaf` (which returns to `base + 27`),
and calling `matAddMulBlock` at `lAddMul` (which returns to `base`). -/
def matDispatchBlock (base ret lLeaf lAddMul : ℕ) : List CatInstr :=
  [ .lt (const 0) (reg 15) (base + 1) ret,
    .assign 17 (sub (mod (reg 15) (const 37)) (const 1)) (base + 2),
    .assign 15 (div (reg 15) (const 37)) (base + 3),
    .lt (const 0) (reg 16) (base + 5) (base + 4),
    .assign 18 (const 0) (base + 8),
    .lt (const 0) (div (reg 17) (const 18)) (base + 7) (base + 6),
    .assign 18 (add (mul (const 2) (sub (reg 6) (reg 16))) (const 1)) (base + 8),
    .assign 18 (add (mul (const 2) (sub (reg 6) (reg 16))) (const 2)) (base + 8),
    .lt (const 0) (sub (reg 6) (reg 16)) (base + 10) (base + 9),
    .assign 21 (mod (div (reg 17) (const 9)) (const 2)) lLeaf,
    .assign 19 (add (mul (const 2) (sub (sub (reg 6) (reg 16)) (const 1))) (const 1)) (base + 11),
    .assign 20 (add (mul (const 2) (sub (sub (reg 6) (reg 16)) (const 1))) (const 2)) (base + 12),
    .lt (mod (reg 17) (const 9)) (const 8) (base + 13) (base + 27),
    .lt (const 0) (mod (mod (reg 17) (const 9)) (const 2)) (base + 18) (base + 14),
    .lt (const 0) (mod (div (mod (reg 17) (const 9)) (const 2)) (const 2)) (base + 16) (base + 15),
    .assign 21 (mod (div (reg 17) (const 9)) (const 2)) (base + 17),
    .assign 21 (sub (const 1) (mod (div (reg 17) (const 9)) (const 2))) (base + 17),
    .assign 15 (add (mul (reg 15) (const 37)) (add (reg 17) (const 2))) lAddMul,
    .assign 15 (add (mul (reg 15) (const 37)) (add (reg 17) (const 2))) (base + 19),
    .lt (mod (reg 17) (const 9)) (const 3) (base + 22) (base + 20),
    .lt (mod (reg 17) (const 9)) (const 5) (base + 23) (base + 21),
    .lt (mod (reg 17) (const 9)) (const 7) (base + 24) (base + 25),
    .assign 15 (add (mul (reg 15) (const 37)) (const 10)) (base + 26),
    .assign 15 (add (mul (reg 15) (const 37)) (const 28)) (base + 26),
    .assign 15 (add (mul (reg 15) (const 37)) (const 1)) (base + 26),
    .assign 15 (add (mul (reg 15) (const 37)) (const 19)) (base + 26),
    .assign 16 (add (reg 16) (const 1)) base,
    .assign 16 (sub (reg 16) (const 1)) base ]

/-- Length of `matDispatchBlock`. -/
@[simp] theorem length_matDispatchBlock (base ret lLeaf lAddMul : ℕ) :
    (matDispatchBlock base ret lLeaf lAddMul).length = 28 := by rfl

/-! ### Private frame-register invariant and single-step dispatcher proofs -/

private abbrev DReach (P : CatalyticCounterProgram) (I : MatPowThresholdInstance) (B : ℕ) :=
  P.Reaches I.encode (P.Running B)

private structure FrameRegs (d : ℕ) (rest : List MatPowFrame) (f : MatPowFrame) (rg : List ℕ) :
    Prop where
  r15 : rg.getD 15 0 = encodeMatPowStack rest
  r16 : rg.getD 16 0 = rest.length
  r17 : rg.getD 17 0 = encodeMatPowFrame f
  r18 : rg.getD 18 0 = (matPowTarget d rest.length f.whichTarget).val

private theorem FrameRegs.of_eq {d : ℕ} (k : ℕ) {rest : List MatPowFrame} {f : MatPowFrame}
    {rg rg' : List ℕ} (hk : 19 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0)
    (h : FrameRegs d rest f rg) : FrameRegs d rest f rg' :=
  ⟨(heq 15 (by omega)).trans h.r15, (heq 16 (by omega)).trans h.r16,
   (heq 17 (by omega)).trans h.r17, (heq 18 (by omega)).trans h.r18⟩

private structure StepPost (P : CatalyticCounterProgram) (I : MatPowThresholdInstance) (B : ℕ)
    (regs : List ℕ) (cat : List Bool)
    (res : List MatPowFrame × (Fin (2 * Nat.clog 2 I.steps + 1) →
      Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ I.bitWidth))))
    (regs' : List ℕ) (cat' : List Bool) : Prop where
  ok : RegOk P B regs'
  lt15 : ∀ i < 15, regs'.getD i 0 = regs.getD i 0
  r15 : regs'.getD 15 0 = encodeMatPowStack res.1
  r16 : res.1 ≠ [] → regs'.getD 16 0 = res.1.length - 1
  tape : MatTapeSpec I.n (Nat.clog 2 I.steps) I.bitWidth cat cat' res.2

private theorem StepPost.pre {P I B regs₀ regs cat res regs' cat'}
    (hlt : ∀ i < 15, regs.getD i 0 = regs₀.getD i 0)
    (h : StepPost P I B regs cat res regs' cat') :
    StepPost P I B regs₀ cat res regs' cat' :=
  ⟨h.ok, fun i hi => (h.lt15 i hi).trans (hlt i hi), h.r15, h.r16, h.tape⟩

private theorem encodeStack_push_next (wT sgn : Bool) {ph : ℕ} (hph : ph < 8)
    (rest : List MatPowFrame) :
    encodeMatPowStack rest * 37 + (encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ + 2) =
      encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) := by
  cases wT <;> cases sgn <;> simp [encodeMatPowStack, encodeStackBase, encodeMatPowFrame] <;> omega

private theorem stack_le_B {I : MatPowThresholdInstance} {B : ℕ} (hMB : MatPowBounds I B)
    {st : List MatPowFrame} (h : st.length ≤ Nat.clog 2 I.steps + 1) :
    encodeMatPowStack st ≤ B :=
  encodeMatPowStack_le_bound h hMB.pow37_le

section DispatchHelpers

variable {P : CatalyticCounterProgram} {B base ret lLeaf lAddMul : ℕ}
  (I : MatPowThresholdInstance) (hregP : 28 ≤ P.registers)
  (hcode : P.CodeAt base (matDispatchBlock base ret lLeaf lAddMul))
  (hleafCode : P.CodeAt lLeaf (matLeafBlock lLeaf (base + 27)))
  (haddCode : P.CodeAt lAddMul (matAddMulBlock lAddMul base))
  (hMB : MatPowBounds I B)

include hregP hcode haddCode hMB in
private theorem reaches_matPow_succ_even {k' : ℕ} (wT sgn : Bool) {ph : ℕ} (hph8 : ph < 8)
    (rest : List MatPowFrame) (hk : Nat.clog 2 I.steps - rest.length = k' + 1)
    (r58 : List ℕ) (cat : List Bool) (hOk58 : RegOk P B r58) (hI : InstanceRegs I r58)
    (hF : FrameRegs (Nat.clog 2 I.steps) rest ⟨wT, sgn, ⟨ph, by omega⟩⟩ r58)
    (h19 : r58.getD 19 0 = 2 * k' + 1) (h20 : r58.getD 20 0 = 2 * k' + 2)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let opSgn := if ph / 2 % 2 = 0 then sgn else !sgn
    let dstFin := matPowTarget d rest.length wT
    let res := (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest,
      Function.update (decodeMatRegFile 0 I.n d I.bitWidth cat) dstFin
        (decodeMatRegFile 0 I.n d I.bitWidth cat dstFin +
          signedOne opSgn * (decodeMatRegFile 0 I.n d I.bitWidth cat ⟨2 * k' + 1, by omega⟩ *
            decodeMatRegFile 0 I.n d I.bitWidth cat ⟨2 * k' + 2, by omega⟩)))
    ∃ regs' cat',
      DReach P I B ⟨base + 14, r58, cat⟩ ⟨base, regs', cat'⟩ ∧
      StepPost P I B r58 cat res regs' cat' := by
  intro d opSgn dstFin res
  have hph_m : encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ % 9 = ph := encodeMatPowFrame_mod_9 _
  have hsgn_div : encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ / 9 % 2 = if sgn then 1 else 0 :=
    encodeMatPowFrame_div_9_mod_2 _
  have hdisj := matPowTarget_disjoint wT hk
  have hopB : (if opSgn then 1 else 0) ≤ B := by cases opSgn <;> simp [hMB.one_le]
  have hs14 := reaches_lt (w := I.encode) (cat := cat) hOk58 (hcode 14 (by simp))
    (dst := if ph / 2 % 2 = 0 then base + 15 else base + 16)
    (by
      simp only [eval_const, eval_mod, eval_div, eval_reg, hF.r17, hph_m]
      split_ifs <;> omega)
  have hto17 : DReach P I B ⟨base + 14, r58, cat⟩
      ⟨base + 17, r58.set 21 (if opSgn then 1 else 0), cat⟩ := by
    by_cases hdiv : ph / 2 % 2 = 0
    · exact Reaches.trans (by simpa [hdiv] using hs14) (reaches_assign hOk58 (hcode 15 (by simp)) _
        (by simp only [eval_mod, eval_div, eval_reg, eval_const, hF.r17, hsgn_div, opSgn, hdiv,
          ↓reduceIte]) hopB).1
    · have hsub : 1 - (if sgn then 1 else 0) = if !sgn then 1 else 0 := by cases sgn <;> rfl
      exact Reaches.trans (by simpa [hdiv] using hs14) (reaches_assign hOk58 (hcode 16 (by simp)) _
        (by simp only [eval_sub, eval_const, eval_mod, eval_div, eval_reg, hF.r17, hsgn_div, hsub,
          opSgn, hdiv, ↓reduceIte]) hopB).1
  have hOk17 := hOk58.set (i := 21) hopB
  obtain ⟨hs17, hOk92⟩ := reaches_assign (w := I.encode) (cat := cat) hOk17 (hcode 17 (by simp))
    (encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, getD_set_ne (show 21 ≠ 15 by decide),
      getD_set_ne (show 21 ≠ 17 by decide), hF.r15, hF.r17, encodeStack_push_next wT sgn hph8 rest])
    (stack_le_B hMB (Nat.succ_le_succ (by omega)))
  let r92 := (r58.set 21 (if opSgn then 1 else 0)).set 15
    (encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest))
  have hlt15 (i : ℕ) (hi : i < 15) : r92.getD i 0 = r58.getD i 0 :=
    (getD_set_ne (by omega)).trans (getD_set_ne (by omega))
  obtain ⟨regs', cat', hmul, hOk', hreg', htape⟩ :=
    reaches_matAddMulBlock (w := I.encode) hregP haddCode dstFin.isLt (by omega) (by omega)
      (fun h => hdisj.1 (Fin.ext h)) (fun h => hdisj.2 (Fin.ext h)) hMB.two_bitWidth_le opSgn
      r92 cat hOk92 ((hlt15 0 (by decide)).trans hI.r0) ((hlt15 8 (by decide)).trans hI.r8)
      ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans hF.r18))
      ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans h19))
      ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans h20))
      ((getD_set_ne (by decide)).trans (hOk58.getD_set_self (by omega))) hclen
  exact ⟨regs', cat', (hto17.trans hs17).trans hmul, hOk',
    fun i hi => (hreg' i (by omega)).trans (hlt15 i hi),
    (hreg' 15 (by decide)).trans (hOk17.getD_set_self (by omega)),
    fun _ => (hreg' 16 (by decide)).trans
      ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans hF.r16)), htape⟩

include hregP hcode hMB in
private theorem reaches_matPow_succ_odd (wT sgn : Bool) {ph : ℕ} (hph8 : ph < 8)
    (hodd : ph % 2 = 1) (rest : List MatPowFrame) (hrest : rest.length < Nat.clog 2 I.steps)
    (r58 : List ℕ) (cat : List Bool) (hOk58 : RegOk P B r58)
    (hF : FrameRegs (Nat.clog 2 I.steps) rest ⟨wT, sgn, ⟨ph, by omega⟩⟩ r58) :
    let cw := decide (ph = 3 ∨ ph = 7)
    let cs := decide (ph = 1 ∨ ph = 3)
    let res := (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest,
      decodeMatRegFile 0 I.n (Nat.clog 2 I.steps) I.bitWidth cat)
    ∃ regs',
      DReach P I B ⟨base + 18, r58, cat⟩ ⟨base, regs', cat⟩ ∧
      StepPost P I B r58 cat res regs' cat := by
  intro cw cs res
  have hph_m : encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ % 9 = ph := encodeMatPowFrame_mod_9 _
  let s1 := encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
  let s2 := encodeMatPowStack (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
  obtain ⟨hs18, hOk19⟩ := reaches_assign (w := I.encode) (cat := cat) hOk58 (hcode 18 (by simp)) s1
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, hF.r15, hF.r17,
      encodeStack_push_next wT sgn hph8 rest, s1]) (stack_le_B hMB (Nat.succ_le_succ hrest.le))
  have h19_ph : (r58.set 15 s1).getD 17 0 % 9 = ph := by
    rw [getD_set_ne (by decide), hF.r17, hph_m]
  have hs2_le : s2 ≤ B := stack_le_B hMB (Nat.succ_le_succ hrest)
  have hto26 : DReach P I B ⟨base + 19, r58.set 15 s1, cat⟩
      ⟨base + 26, (r58.set 15 s1).set 15 s2, cat⟩ := by
    have hbr (j lT lF k : ℕ)
        (hi : P.instr (base + j) = .lt (mod (reg 17) (const 9)) (const k) lT lF) :
        DReach P I B ⟨base + j, r58.set 15 s1, cat⟩
          ⟨if ph < k then lT else lF, r58.set 15 s1, cat⟩ :=
      reaches_lt hOk19 hi (by simp only [eval_mod, eval_reg, eval_const, h19_ph])
    have hpush (j ccode : ℕ) (hcc : s1 * 37 + ccode = s2)
        (hi : P.instr (base + j) =
          .assign 15 (add (mul (reg 15) (const 37)) (const ccode)) (base + 26)) :=
      (reaches_assign (w := I.encode) (cat := cat) hOk19 hi s2 (by simp only [eval_add, eval_mul,
        eval_reg, eval_const, hOk58.getD_set_self (i := 15) (by omega), hcc]) hs2_le).1
    have b19 := hbr 19 _ _ 3 (hcode 19 (by simp))
    have b20 := hbr 20 _ _ 5 (hcode 20 (by simp))
    have b21 := hbr 21 _ _ 7 (hcode 21 (by simp))
    rcases (show ph = 1 ∨ ph = 3 ∨ ph = 5 ∨ ph = 7 by omega) with rfl | rfl | rfl | rfl
    · exact b19.trans (hpush 22 10 rfl (hcode 22 (by simp)))
    · exact (b19.trans b20).trans (hpush 23 28 rfl (hcode 23 (by simp)))
    · exact ((b19.trans b20).trans b21).trans (hpush 24 1 rfl (hcode 24 (by simp)))
    · exact ((b19.trans b20).trans b21).trans (hpush 25 19 rfl (hcode 25 (by simp)))
  have hOk26 := hOk19.set (i := 15) hs2_le
  have hdB := hMB.two_clog_add_le
  obtain ⟨hs26, hOk'⟩ := reaches_assign (w := I.encode) (cat := cat) hOk26 (hcode 26 (by simp))
    (rest.length + 1) (by simp only [eval_add, eval_reg, eval_const,
      getD_set_ne (show 15 ≠ 16 by decide), hF.r16]) (by omega)
  exact ⟨_, (hs18.trans hto26).trans hs26, hOk',
    fun _ hi => (getD_set_ne (by omega)).trans
      ((getD_set_ne (by omega)).trans (getD_set_ne (by omega))),
    (getD_set_ne (by decide)).trans (hOk19.getD_set_self (by omega)),
    fun _ => hOk26.getD_set_self (by omega), .refl ..⟩

include hregP hcode haddCode hMB in
private theorem reaches_matPow_oneStep_succ {k' : ℕ} (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : Nat.clog 2 I.steps - rest.length = k' + 1) (r54 : List ℕ) (cat : List Bool)
    (hOk54 : RegOk P B r54) (hI : InstanceRegs I r54)
    (hF : FrameRegs (Nat.clog 2 I.steps) rest f r54)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ I.bitWidth))) d
      (f :: rest, decodeMatRegFile 0 I.n d I.bitWidth cat)
    ∃ regs' cat',
      DReach P I B ⟨base + 8, r54, cat⟩ ⟨base, regs', cat'⟩ ∧
      StepPost P I B r54 cat res regs' cat' := by
  intro d res
  have hdB := hMB.two_clog_add_le
  have hs8 := reaches_lt (w := I.encode) (cat := cat) hOk54 (hcode 8 (by simp)) (dst := base + 10)
    (by simp only [eval_const, eval_sub, eval_reg, hI.r6, hF.r16, hk, Nat.zero_lt_succ, ↓reduceIte])
  obtain ⟨hs10, hOk11⟩ := reaches_assign (w := I.encode) (cat := cat) hOk54 (hcode 10 (by simp))
    (2 * k' + 1) (by simp only [eval_add, eval_mul, eval_sub, eval_reg, eval_const, hI.r6, hF.r16,
      hk, Nat.add_sub_cancel]) (by omega)
  obtain ⟨hs11, hOk12⟩ := reaches_assign (w := I.encode) (cat := cat) hOk11 (hcode 11 (by simp))
    (2 * k' + 2) (by simp only [eval_add, eval_mul, eval_sub, eval_reg, eval_const,
      getD_set_ne (show 19 ≠ 6 by decide), getD_set_ne (show 19 ≠ 16 by decide),
      hI.r6, hF.r16, hk, Nat.add_sub_cancel]) (by omega)
  set r12 := (r54.set 19 (2 * k' + 1)).set 20 (2 * k' + 2)
  have h12_lt19 (i : ℕ) (hi : i < 19) : r12.getD i 0 = r54.getD i 0 :=
    (getD_set_ne (by omega)).trans (getD_set_ne (by omega))
  have hI12 := hI.of_eq 19 (by decide) h12_lt19
  have hF12 := hF.of_eq 19 le_rfl h12_lt19
  have hpre := (hs8.trans hs10).trans hs11
  rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
  have hres_def := matPowIterStep_succ_eq (I.toMatrix (ZMod (2 ^ I.bitWidth))) d k' wT sgn hph rest
    hk (decodeMatRegFile 0 I.n d I.bitWidth cat)
  change res = _ at hres_def
  have hph_m : encodeMatPowFrame ⟨wT, sgn, ⟨ph, hph⟩⟩ % 9 = ph := encodeMatPowFrame_mod_9 _
  have hs12 := reaches_lt (w := I.encode) (cat := cat) hOk12 (hcode 12 (by simp))
    (dst := if ph < 8 then base + 13 else base + 27)
    (by simp only [eval_mod, eval_reg, eval_const, hF12.r17, hph_m])
  rw [hres_def]
  by_cases hph8 : ph < 8
  · simp only [hph8, ↓reduceIte, ↓reduceDIte] at hs12 ⊢
    have hs13 := reaches_lt (w := I.encode) (cat := cat) hOk12 (hcode 13 (by simp))
      (dst := if ph % 2 = 0 then base + 14 else base + 18)
      (by
        simp only [eval_const, eval_mod, eval_reg, hF12.r17, hph_m]
        split_ifs <;> omega)
    by_cases heven : ph % 2 = 0
    · simp only [heven, ↓reduceIte] at hs13 ⊢
      obtain ⟨rg', ct', hrun, hP⟩ := reaches_matPow_succ_even I hregP hcode haddCode hMB wT sgn
        hph8 rest hk r12 cat hOk12 hI12 hF12
        ((getD_set_ne (by decide)).trans (hOk54.getD_set_self (by omega)))
        (hOk11.getD_set_self (by omega)) hclen
      exact ⟨rg', ct', ((hpre.trans hs12).trans hs13).trans hrun,
        hP.pre fun i hi => h12_lt19 i (by omega)⟩
    · simp only [heven, ↓reduceIte] at hs13 ⊢
      obtain ⟨rg', hrun, hP⟩ := reaches_matPow_succ_odd I hregP hcode hMB wT sgn hph8 (by omega)
        rest (by omega) r12 cat hOk12 hF12
      exact ⟨rg', cat, ((hpre.trans hs12).trans hs13).trans hrun,
        hP.pre fun i hi => h12_lt19 i (by omega)⟩
  · simp only [hph8, ↓reduceIte, ↓reduceDIte] at hs12 ⊢
    obtain ⟨hs27, hOk'⟩ := reaches_assign (w := I.encode) (cat := cat) hOk12 (hcode 27 (by simp))
      (rest.length - 1) (by simp only [eval_sub, eval_reg, eval_const, hF12.r16]) (by omega)
    exact ⟨_, cat, (hpre.trans hs12).trans hs27, hOk',
      fun i hi => (getD_set_ne (by omega)).trans (h12_lt19 i (by omega)),
      (getD_set_ne (by decide)).trans hF12.r15, fun _ => hOk12.getD_set_self (by omega), .refl ..⟩

include hcode in
private theorem reaches_matPow_target {w : List Bool} {d : ℕ} (f : MatPowFrame)
    (rest : List MatPowFrame) (hrest : rest.length ≤ d) (r49 : List ℕ) (cat : List Bool)
    (hOk49 : RegOk P B r49) (h6 : r49.getD 6 0 = d) (h16 : r49.getD 16 0 = rest.length)
    (h17 : r49.getD 17 0 = encodeMatPowFrame f) :
    P.Reaches w (P.Running B) ⟨base + 3, r49, cat⟩
      ⟨base + 8, r49.set 18 (matPowTarget d rest.length f.whichTarget).val, cat⟩ := by
  have hwT_div := encodeMatPowFrame_div_18 f
  by_cases hr0 : rest.length = 0
  · simpa only [eval_const, matPowTarget, hr0, ↓reduceDIte, Fin.val_zero] using
      (reaches_lt hOk49 (hcode 3 (by simp))
        (by simp only [eval_const, eval_reg, h16, hr0, Nat.lt_irrefl, ↓reduceIte])).trans
        (Reaches.assign hOk49.le hOk49.len (hcode 4 (by simp)))
  · have hs35 := (reaches_lt (w := w) (cat := cat) hOk49 (hcode 3 (by simp)) (dst := base + 5)
        (by simp only [eval_const, eval_reg, h16, show 0 < rest.length by omega, ↓reduceIte])).trans
      (reaches_lt hOk49 (hcode 5 (by simp)) (dst := if f.whichTarget then base + 7 else base + 6)
        (by cases hwT : f.whichTarget <;> simp [-List.getD_eq_getElem?_getD, h17, hwT_div, hwT]))
    cases hwT : f.whichTarget
    · simpa only [hwT, eval_add, eval_mul, eval_sub, eval_reg, eval_const, h6, h16, matPowTarget,
        hr0, hrest, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] using
        Reaches.trans (by simpa [hwT] using hs35)
          (Reaches.assign hOk49.le hOk49.len (hcode 6 (by simp)))
    · simpa only [hwT, eval_add, eval_mul, eval_sub, eval_reg, eval_const, h6, h16, matPowTarget,
        hr0, hrest, ↓reduceDIte, ↓reduceIte] using
        Reaches.trans (by simpa [hwT] using hs35)
          (Reaches.assign hOk49.le hOk49.len (hcode 7 (by simp)))

include hregP hcode hleafCode hMB in
private theorem reaches_matPow_leaf_step (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : Nat.clog 2 I.steps - rest.length = 0) (r54 : List ℕ) (cat : List Bool)
    (hOk54 : RegOk P B r54) (hI : InstanceRegs I r54)
    (hF : FrameRegs (Nat.clog 2 I.steps) rest f r54)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ I.bitWidth))) d
      (f :: rest, decodeMatRegFile 0 I.n d I.bitWidth cat)
    ∃ regs' cat',
      DReach P I B ⟨base + 8, r54, cat⟩ ⟨base, regs', cat'⟩ ∧
      StepPost P I B r54 cat res regs' cat' := by
  intro d res
  let dstFin := matPowTarget d rest.length f.whichTarget
  have hs8 := reaches_lt (w := I.encode) (cat := cat) hOk54 (hcode 8 (by simp)) (dst := base + 9)
    (by simp only [eval_const, eval_sub, eval_reg, hI.r6, hF.r16, hk, Nat.lt_irrefl, ↓reduceIte])
  obtain ⟨hs9, hOk74⟩ := reaches_assign (w := I.encode) (cat := cat) hOk54 (hcode 9 (by simp))
    (if f.sign then 1 else 0)
    (by simp only [eval_mod, eval_div, eval_reg, eval_const, hF.r17, encodeMatPowFrame_div_9_mod_2])
    (by cases f.sign <;> simp [hMB.one_le])
  obtain ⟨r73, cat', hleaf, hOk73, hreg73, htape⟩ :=
    reaches_matLeafBlock I hregP hleafCode dstFin.isLt f.sign _ cat hOk74
      (hI.of_eq 21 (by decide) fun _ hi => getD_set_ne (by omega))
      ((getD_set_ne (by decide)).trans hF.r18) (hOk54.getD_set_self (by omega)) hclen
  have hrestB : rest.length ≤ B := hF.r16 ▸ hOk54.getD_le 16
  obtain ⟨hs27, hOk'⟩ := reaches_assign (w := I.encode) (cat := cat') hOk73 (hcode 27 (by simp))
    (rest.length - 1) (by simp only [eval_sub, eval_reg, eval_const, hreg73 16 (by decide),
      getD_set_ne (show 21 ≠ 16 by decide), hF.r16]) (by omega)
  rw [show res = _ from matPowIterStep_eq_zero _ d f rest _ hk]
  exact ⟨_, cat', ((hs8.trans hs9).trans hleaf).trans hs27, hOk',
    fun i hi =>
      (getD_set_ne (by omega)).trans ((hreg73 i (by omega)).trans (getD_set_ne (by omega))),
    (getD_set_ne (by decide)).trans
      ((hreg73 15 (by decide)).trans ((getD_set_ne (by decide)).trans hF.r15)),
    fun _ => hOk73.getD_set_self (by omega), htape⟩

include hregP hcode hleafCode haddCode hMB in
private theorem reaches_matPow_oneStep (f : MatPowFrame) (rest : List MatPowFrame)
    (hrest : rest.length ≤ Nat.clog 2 I.steps) (regs : List ℕ) (cat : List Bool)
    (hOk : RegOk P B regs) (hI : InstanceRegs I regs)
    (h15 : regs.getD 15 0 = encodeMatPowStack (f :: rest)) (h16 : regs.getD 16 0 = rest.length)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ I.bitWidth))) d
      (f :: rest, decodeMatRegFile 0 I.n d I.bitWidth cat)
    ∃ regs' cat',
      DReach P I B ⟨base, regs, cat⟩ ⟨base, regs', cat'⟩ ∧
      StepPost P I B regs cat res regs' cat' := by
  intro d res
  have hfB : encodeMatPowFrame f ≤ B :=
    (encodeMatPowFrame_lt f).le.trans
      ((Nat.le_succ 36).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) 37).trans hMB.pow37_le))
  have hf37 : encodeMatPowFrame f + 1 < 37 := Nat.succ_lt_succ (encodeMatPowFrame_lt f)
  have hs0 := reaches_lt (w := I.encode) (cat := cat) hOk (hcode 0 (by simp)) (dst := base + 1)
    (by simp only [eval_const, eval_reg, h15, encodeMatPowStack, encodeStackBase_cons_pos,
      ↓reduceIte])
  obtain ⟨hs1, hOk1⟩ := reaches_assign (w := I.encode) (cat := cat) hOk (hcode 1 (by simp))
    (encodeMatPowFrame f)
    (by simp only [eval_sub, eval_mod, eval_reg, eval_const, h15, encodeMatPowStack,
      encodeStackBase_cons_mod hf37]) hfB
  obtain ⟨hs2, hOk49⟩ := reaches_assign (w := I.encode) (cat := cat) hOk1 (hcode 2 (by simp))
    (encodeMatPowStack rest)
    (by simp only [eval_div, eval_reg, eval_const, getD_set_ne (show 17 ≠ 15 by decide), h15,
      encodeMatPowStack, encodeStackBase_cons_div hf37])
    (stack_le_B hMB (by omega))
  let dstFin := matPowTarget d rest.length f.whichTarget
  have hto8 := reaches_matPow_target (w := I.encode) hcode f rest hrest _ cat hOk49
    ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans hI.r6))
    ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans h16))
    ((getD_set_ne (by decide)).trans (hOk.getD_set_self (by omega)))
  let r54 :=
    ((regs.set 17 (encodeMatPowFrame f)).set 15 (encodeMatPowStack rest)).set 18 dstFin.val
  have hOk54 : RegOk P B r54 :=
    hOk49.set (dstFin.isLt.le.trans (Nat.le_trans (Nat.le_succ _) hMB.two_clog_add_le))
  have h54_lt15 (i : ℕ) (hi : i < 15) : r54.getD i 0 = regs.getD i 0 :=
    (getD_set_ne (by omega)).trans ((getD_set_ne (by omega)).trans (getD_set_ne (by omega)))
  have hF54 : FrameRegs d rest f r54 :=
    ⟨(getD_set_ne (by decide)).trans (hOk1.getD_set_self (by omega)),
     (getD_set_ne (by decide)).trans
       ((getD_set_ne (by decide)).trans ((getD_set_ne (by decide)).trans h16)),
     (getD_set_ne (by decide)).trans
       ((getD_set_ne (by decide)).trans (hOk.getD_set_self (by omega))),
     hOk49.getD_set_self (by omega)⟩
  have hpre := ((hs0.trans hs1).trans hs2).trans hto8
  have hI54 := hI.of_eq 15 (by decide) h54_lt15
  cases hk : d - rest.length with
  | zero =>
    obtain ⟨rg', ct', hrun, hP⟩ :=
      reaches_matPow_leaf_step I hregP hcode hleafCode hMB f rest hk r54 cat hOk54 hI54 hF54 hclen
    exact ⟨rg', ct', hpre.trans hrun, hP.pre h54_lt15⟩
  | succ k' =>
    obtain ⟨rg', ct', hrun, hP⟩ :=
      reaches_matPow_oneStep_succ I hregP hcode haddCode hMB f rest hk r54 cat hOk54 hI54 hF54 hclen
    exact ⟨rg', ct', hpre.trans hrun, hP.pre h54_lt15⟩

end DispatchHelpers

/-- Full iterative `matPowIterStep` execution (`base → ret`): empties the base-37 stack, adds
`signedOne topSign * (I.toMatrix (ZMod (2 ^ I.bitWidth)) ^ (2 ^ Nat.clog 2 I.steps))` into matrix
register `0`, restores all `2 * d` auxiliary matrix registers, and preserves registers `< 15`. -/
theorem reaches_matPow {P : CatalyticCounterProgram} {B base ret lLeaf lAddMul : ℕ}
    (I : MatPowThresholdInstance) (hregP : 28 ≤ P.registers)
    (hcode : P.CodeAt base (matDispatchBlock base ret lLeaf lAddMul))
    (hleafCode : P.CodeAt lLeaf (matLeafBlock lLeaf (base + 27)))
    (haddCode : P.CodeAt lAddMul (matAddMulBlock lAddMul base))
    (hMB : MatPowBounds I B) (topSign : Bool) (regs : List ℕ) (cat : List Bool)
    (hOk : RegOk P B regs) (hI : InstanceRegs I regs)
    (h15 : regs.getD 15 0 = encodeMatPowStack [⟨false, topSign, ⟨0, by decide⟩⟩])
    (h16 : regs.getD 16 0 = 0)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    ∃ regs' cat',
      P.Reaches I.encode (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
      RegOk P B regs' ∧ (∀ i < 15, regs'.getD i 0 = regs.getD i 0) ∧
      MatTapeSpec I.n d m cat cat'
        (Function.update (decodeMatRegFile 0 I.n d m cat) ⟨0, by omega⟩
          (decodeMatRegFile 0 I.n d m cat ⟨0, by omega⟩ +
            signedOne topSign * (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)))) := by
  intro d m
  let A : Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ m)) := I.toMatrix (ZMod (2 ^ m))
  let S0 := decodeMatRegFile 0 I.n d m cat
  let st0 : List MatPowFrame := [⟨false, topSign, ⟨0, by decide⟩⟩]
  have hiter : ∀ t : ℕ, ∃ rg ct,
      DReach P I B ⟨base, regs, cat⟩ ⟨base, rg, ct⟩ ∧
      StepPost P I B regs cat ((matPowIterStep A d)^[t] (st0, S0)) rg ct := by
    intro t
    induction t with
    | zero => exact ⟨regs, cat, .refl _, hOk, fun _ _ => rfl, h15, fun _ => h16, .refl ..⟩
    | succ t ih =>
      obtain ⟨rg, ct, hrun, hP⟩ := ih
      have hst_le := matPowIterStep_stack_le A d t st0 (by simp [st0]) S0
      rw [Function.iterate_succ_apply']
      rcases hst : (matPowIterStep A d)^[t] (st0, S0) with ⟨_ | ⟨f, rest⟩, S⟩
      · exact ⟨rg, ct, hrun, hP.ok, hP.lt15, by simpa [hst, matPowIterStep] using hP.r15,
          fun h => absurd rfl h, by simpa [hst, matPowIterStep] using hP.tape⟩
      · rw [hst] at hst_le hP
        have hrest_le : rest.length ≤ d := by
          simp only [List.length_cons] at hst_le
          omega
        obtain ⟨rg', ct', hone, hP'⟩ :=
          reaches_matPow_oneStep I hregP hcode hleafCode haddCode hMB f rest hrest_le rg ct hP.ok
            (hI.of_eq 15 (by decide) hP.lt15) hP.r15
            (by simpa using hP.r16 (List.cons_ne_nil f rest)) (hP.tape.len.symm ▸ hclen)
        have hS : decodeMatRegFile 0 I.n d m ct = S := hP.tape.mats
        rw [← hS]
        exact ⟨rg', ct', hrun.trans hone, hP'.ok,
          fun i hi => (hP'.lt15 i hi).trans (hP.lt15 i hi), hP'.r15, hP'.r16,
          hP.tape.trans hP'.tape⟩
  obtain ⟨rg, ct, hrun, hP⟩ := hiter (matPowIterSteps d)
  have hspec := matPowIterStep_spec A d topSign S0
  have h15_zero : rg.getD 15 0 = 0 := by
    rw [hP.r15, hspec]
    rfl
  have hs0 := reaches_lt (w := I.encode) (cat := ct) hP.ok (hcode 0 (by simp)) (dst := ret)
    (by simp only [eval_const, eval_reg, h15_zero, Nat.lt_irrefl, ↓reduceIte])
  refine ⟨rg, ct, hrun.trans hs0, hP.ok, hP.lt15, hP.tape.len, ?_, hP.tape.tail⟩
  rw [hP.tape.mats, hspec]
  rfl

end Cslib.Complexity.MatrixPowering
