/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChoose
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedDispatchCode
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedMaskCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.StoreFree
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.StrideOmega

/-!
# Word-RAM code for the step choice of the packed `4n - 9d` refuter

`chooseCode` is one fixed standard-basis Word-RAM program that computes the step choice
`pChooseStep?` of the packed refuter on the memory image `Stored` of a packed state, and leaves it
in the registers read by the step program `stepCode`: the tag and the arguments of the step
(`StepRegs`), or the tag `11` when there is no step (`ChoiceRegs`). Its execution theorem
`exec_chooseCode` is stated in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`:
every instruction is charged). This file continues `PackedMaskCode` and `PackedDispatchCode`
(issue `#4322`, Milestone 4); it claims no running time for the refuter.

The program follows `PackedChoose`. The masks come from `maskCode`. Then every search is a scan
(`scanCode`): the least bit of a word (`bothBitsCode`) for `(D2)`, Cases 2 to 4 and the minimal
gate, a test of a gate row or an equation word for `(D1)`, `(D3)`, the movable gate and Case 5a,
and for `(D4)` the least bit of a word followed by a scan of the equation words for the equation
of the name found. The masks stay in registers, so the program writes no memory cell.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.ChoiceRegs`: the registers hold a step choice (`StepRegs`),
  or the tag `11` for none.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseLimit`: the register that holds `11` after the choice,
  for the test "the tag is below `11`" of a loop around the step program.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseCode`: the choice program, a fixed
  `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.chooseTime`: its instruction bound, for `N` names, `E`
  equation words and `k` pair records.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_chooseCode`: on the image of `P` with `CodeOK`, at the
  widths of the theorem, `chooseCode` leaves `pChooseStep? N E P` in the registers (`ChoiceRegs`)
  within `chooseTime N E k` instructions, `k` the number of pair records. It keeps the memory and
  the four registers that `stepCode` keeps.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.exec_chooseCode`: on the image of a packed state that
  represents a valid state `S`, `chooseCode` leaves `chooseStep? S` in the registers.

Supporting lemmas, not results: `ChoiceRegs.argA_lt_iff` (the tag is below `11` exactly when
there is a step) and `chooseTime_mono` (`chooseTime` is monotone in the number of pair records).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Algorithms.WordRAM.XORSATDense
open Reg (mRead mOne mEq mPair mShare)

/-- The tags fit at every width `w ≥ 4`. -/
private theorem fits_11 {w : ℕ} (h4 : 4 ≤ w) : Fits w 11 :=
  Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)

/-- Scratch registers. -/
private abbrev c1 : Fin 32 := 1
private abbrev c2 : Fin 32 := 2
private abbrev c3 : Fin 32 := 3
private abbrev c4 : Fin 32 := 4
private abbrev c5 : Fin 32 := 5
private abbrev c6 : Fin 32 := 6
private abbrev c7 : Fin 32 := 7
private abbrev c8 : Fin 32 := 8
private abbrev c9 : Fin 32 := 9

/-! ### The masks in registers -/

/-- The register that holds `11` after `chooseCode`: the first value above the tags of the steps
(`StepRegs`). A loop around the step program tests `Reg.argA < chooseLimit`. -/
abbrev chooseLimit : Fin 32 := 31

/-- The registers hold the choice: the tag and the arguments of a step (`StepRegs`), or the tag
`11` when there is no step. -/
@[expose] def ChoiceRegs (regs : Fin 32 → ℕ) : Option StepChoice → Prop
  | some c => StepRegs regs c
  | none => regs Reg.argA = 11

/-- The tag in the registers is below `11` exactly when there is a step: the test of a loop
around the step program. -/
theorem ChoiceRegs.argA_lt_iff {regs : Fin 32 → ℕ} {o : Option StepChoice}
    (h : ChoiceRegs regs o) : regs Reg.argA < 11 ↔ o.isSome := by
  cases o with
  | none => simp [show regs Reg.argA = 11 from h]
  | some c => cases c <;> simp [h.1]


/-- The name read by the output. -/
private abbrev cU : Fin 32 := 25
/-- The bit of the name read by the output. -/
private abbrev mOut : Fin 32 := 30

/-- The registers that the searches keep: the four registers of the image and the masks. -/
private abbrev kept : List (Fin 32) :=
  [17, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31]

/-- The hypotheses of the choice program on the image of `P` at `b` in the memory `mem₀`. -/
private structure Env (w b N E n : ℕ) (P : PackedState) (mem₀ : ℕ → ℕ) : Prop where
  h4 : 4 ≤ w
  hw : N + 2 ≤ w
  haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length)
  img : Stored ⟨b, N, E, n⟩ P mem₀
  ok : CodeOK N E n P

/-- The state of the searches: the memory `mem₀`, the four registers of the image, and the masks
of `P` in their registers. -/
private structure Ctx (b N E n : ℕ) (P : PackedState) (mem₀ : ℕ → ℕ) (x : Data 32) : Prop where
  mem : x.mem = mem₀
  base : x.regs Reg.base = b
  argN : x.regs Reg.argN = N
  numE : x.regs Reg.numE = E
  numIn : x.regs Reg.numIn = n
  read : x.regs mRead = (pGateDeg N P).1
  one : x.regs mOne = pDegOne N E P
  eq : x.regs mEq = (pEqnDeg N E P).1
  pair : x.regs mPair = (pPairMasks N E P).1
  share : x.regs mShare = (pPairMasks N E P).2
  u : x.regs cU = P.out / 2 - 2
  out : x.regs mOut = codeBit (P.out / 2)
  lim : x.regs chooseLimit = 11

private theorem Ctx.of_kept {b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ} {x y : Data 32}
    (h : Ctx b N E n P mem₀ x) (hm : y.mem = x.mem) (hr : ∀ i ∈ kept, y.regs i = x.regs i) :
    Ctx b N E n P mem₀ y := by
  rcases h with ⟨h0, _, _, _, _, _, _, _, _, _, _, _, _⟩
  constructor
  · exact hm.trans h0
  all_goals exact (hr _ (by decide)).trans ‹_›

/-- The result of the choice program: the memory `mem₀`, the choice `o` in the registers, the
limit `11` and the four registers of the image. -/
private abbrev Post (b N E n : ℕ) (mem₀ : ℕ → ℕ) (o : Option StepChoice) (y : Data 32) : Prop :=
  y.mem = mem₀ ∧ ChoiceRegs y.regs o ∧ y.regs chooseLimit = 11 ∧ y.regs Reg.base = b ∧
    y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n

/-- The word-size bounds of the masks. -/
private structure MaskFits (w N E : ℕ) (P : PackedState) : Prop where
  params : Fits w P.params
  aux : Fits w P.aux
  gates : Fits w P.gates
  read : Fits w (pGateDeg N P).1
  eq : Fits w (pEqnDeg N E P).1
  one : Fits w (pDegOne N E P)
  pair : Fits w (pPairMasks N E P).1
  share : Fits w (pPairMasks N E P).2
  out : Fits w (codeBit (P.out / 2))

private theorem Env.maskFits {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (h : Env w b N E n P mem₀) : MaskFits w N E P := by
  have hwN : N ≤ w := Nat.le_trans (Nat.le_add_right N 2) h.hw
  have hout := h.ok.out_lt
  obtain ⟨hg₁, hg₂⟩ := h.ok.pGateDeg_lt
  obtain ⟨he₁, he₂⟩ := h.ok.pEqnDeg_lt
  obtain ⟨hp₁, hp₂⟩ := foldl_pairStep_lt N E P P.pairs (0, 0) (Nat.two_pow_pos N)
    (Nat.two_pow_pos N) h.ok.pair_lt
  have g₁ : Fits w (pGateDeg N P).1 := Fits.mono hg₁ hwN
  have e₁ : Fits w (pEqnDeg N E P).1 := Fits.mono he₁ h.hw
  exact ⟨Fits.mono h.ok.params_lt hwN, Fits.mono h.ok.aux_lt hwN, Fits.mono h.ok.gates_lt hwN,
    g₁, e₁, Nat.xor_lt_two_pow (Nat.or_lt_two_pow g₁ e₁) (Nat.and_lt_two_pow _
      (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Fits.mono hg₂ hwN) (Fits.mono he₂ h.hw))
        (Nat.and_lt_two_pow _ e₁))),
    Fits.mono hp₁ hwN, Fits.mono hp₂ hwN, Fits.mono (codeBit_lt (by omega)) hwN⟩

/-- The bound of a scan over the names fits. -/
private theorem Env.fits_succ {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (hV : Env w b N E n P mem₀) : Fits w (N + 1) :=
  (fits_self w).of_le (Nat.le_of_succ_le hV.hw)

/-- Lift a store-free `WP` proof into an `ExecWithin` specification preserving memory and `kept`
registers, without case-splitting on `Fin 32`. -/
private theorem exec_kept (c : Code .standard 32) {w T : ℕ} {z : Data 32} {Q : Data 32 → Prop}
    (hmem : c.StoreFree := by decide)
    (hpres : c.preservesAll (fun i => decide (i ∈ kept)) = true := by decide)
    (h : WP w c z fun y t => t ≤ T ∧ Q y) :
    ∃ y, ExecWithin w c z y T ∧ y.mem = z.mem ∧ Q y ∧ ∀ i ∈ kept, y.regs i = z.regs i :=
  let ⟨y, _, he, ht, hQ⟩ := h
  ⟨y, he.mono ht, he.mem_eq hmem, hQ, fun i hi =>
    he.regs_eq (Code.preserves_of_preservesAllPred hpres i hi)⟩

/-- Lift a store-free hit-handler `WP` proof directly into `Post`. -/
private theorem exec_hitPost (c : Code .standard 32) {w b N E n T : ℕ} {P : PackedState}
    {mem₀ : ℕ → ℕ} {o : Option StepChoice} {z : Data 32} (hC : Ctx b N E n P mem₀ z)
    (hmem : c.StoreFree := by decide)
    (hpres : c.preservesAll (fun i => decide (i ∈ kept)) = true := by decide)
    (h : WP w c z fun y t => t ≤ T ∧ ChoiceRegs y.regs o) :
    ∃ y, ExecWithin w c z y T ∧ Post b N E n mem₀ o y := by
  obtain ⟨y, he, hm, hch, hk⟩ := exec_kept c hmem hpres h
  have hC' := hC.of_kept hm hk
  exact ⟨y, he, hC'.mem, hch, hC'.lim, hC'.base, hC'.argN, hC'.numE, hC'.numIn⟩

/-- Lift a store-free scan-test `WP` proof into the frame expected by `exec_scanCode`. -/
private theorem exec_scanTest (c : Code .standard 32) {w T : ℕ} {z : Data 32} {b : Bool}
    (hmem : c.StoreFree := by decide)
    (hpres : c.preservesAll (fun i =>
      decide (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨ 14 ≤ i.val)) = true :=
      by decide)
    (h : WP w c z fun y t => t ≤ T ∧ y.regs Reg.result = b.toNat) :
    ∃ y, ExecWithin w c z y T ∧ y.mem = z.mem ∧ y.regs Reg.result = b.toNat ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨ 14 ≤ i.val) →
        y.regs i = z.regs i :=
  let ⟨y, _, he, ht, hr⟩ := h
  ⟨y, he.mono ht, he.mem_eq hmem, hr, fun i hi =>
    he.regs_eq (Code.preserves_of_preservesAllPred hpres i hi)⟩

/-! ### The output -/

open Reg in
/-- The output after the masks: the argument code of the output into `c1`, with `2` in `c3`, its
name into `cU` and the bit of its code into `mOut`, the limit `11`, and the parameter bit of its
name into `c4`, with `1` in `c2`. -/
private def outCode : Code .standard 32 := ram[
  c1 ← #3; c1 ← base + c1; c1 ← *c1; c2 ← #1; c1 ← c1 >>> c2; c3 ← #2; cU ← c1 - c3;
  mOut ← c2 <<< c1; mOut ← mOut >>> c3; chooseLimit ← #11; c4 ← *base; c4 ← c4 >>> cU;
  c4 ← c4 &&& c2 ]

private theorem exec_outCode {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (hV : Env w b N E n P mem₀) (z : Data 32) (hm : z.mem = mem₀) (hb : z.regs Reg.base = b)
    (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E) (hn : z.regs Reg.numIn = n)
    (hR : z.regs mRead = (pGateDeg N P).1) (hO : z.regs mOne = pDegOne N E P)
    (hQ : z.regs mEq = (pEqnDeg N E P).1) (hPr : z.regs mPair = (pPairMasks N E P).1)
    (hS : z.regs mShare = (pPairMasks N E P).2) :
    ∃ y, ExecWithin w outCode z y 13 ∧ Ctx b N E n P mem₀ y ∧
      y.regs c1 = P.out / 2 ∧ y.regs c2 = 1 ∧ y.regs c3 = 2 ∧
      y.regs c4 = (P.params.testBit (P.out / 2 - 2)).toNat := by
  have f₁ : Fits w (b + 3) := hV.haddr.of_le (by omega)
  have f₂ := hV.ok.fits_out hV.hw
  have f₃ := fits_11 hV.h4
  have f₄ : Fits w (1 <<< (P.out / 2)) := by
    have := hV.ok.out_lt; have := hV.hw
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have f₅ := hV.maskFits.params
  have f₆ := hV.maskFits.out
  wram_exec * [outCode, hm, hV.img.out, hV.img.params,
    show P.out >>> 1 = P.out / 2 by rw [Nat.shiftRight_eq_div_pow, pow_one],
    show (1 <<< (P.out / 2)) >>> 2 = codeBit (P.out / 2) from rfl, Nat.shiftRight_and_one]
  repeat' constructor
  all_goals first | exact hm | wram_simp *

/-! ### The tests of the row and word scans -/

/-- The parity of the four bits of a truth table, as the affine test computes it. -/
private theorem parity_and_one (r : GateRow) :
    (r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3) &&& 1 = (!rowAffine r).toNat := by
  rw [rowAffine, Nat.and_one_is_mod]
  set x := r.tt ^^^ r.tt >>> 1 ^^^ r.tt >>> 2 ^^^ r.tt >>> 3
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate with a degenerate row (`isDegenerateRow`), from the
gate table at `Reg.passBase` and the gate mask. -/
private def d1Test : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c1 ← c1 + wS; c4 ← *c1;
  c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c7 ← c7 >>> scanIdx; c7 ← c7 &&& wS; c8 ← wS;
  if c4 < c6 then [ c8 ← c8 ] else [
    if c5 < c6 then [ c8 ← c8 ] else [ if c4 = c5 then [ c8 ← c8 ] else [ c8 ← #0 ] ] ];
  result ← c7 &&& c8 ]

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate with a movable row (`rowMovable`), from the gate
table at `Reg.passBase` and the gate mask. -/
private def movTest : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c2 ← *c1; c1 ← c1 + wS;
  c4 ← *c1; c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c8 ← c7 >>> scanIdx; c8 ← c8 &&& wS;
  c3 ← c2 >>> wS; c9 ← c2 ^^^ c3; c3 ← c2 >>> c6; c9 ← c9 ^^^ c3; c3 ← c6 + wS;
  c3 ← c2 >>> c3; c9 ← c9 ^^^ c3; c9 ← c9 &&& wS; c9 ← c9 ^^^ wS; c8 ← c8 &&& c9;
  c7 ← c7 <<< c6; c3 ← c7 >>> c4; c3 ← c3 &&& wS; c3 ← c3 ^^^ wS; c8 ← c8 &&& c3;
  c3 ← c7 >>> c5; c3 ← c3 &&& wS; c3 ← c3 ^^^ wS; result ← c8 &&& c3 ]

/-- The gate mask shifted by two bits fits in a word. -/
private theorem fits_shiftLeft_two {w N m : ℕ} (hm : m < 2 ^ N) (hw : N + 2 ≤ w) :
    Fits w (m <<< 2) := by
  rw [Fits, Nat.shiftLeft_eq]
  exact (Nat.mul_lt_mul_of_pos_right hm (by decide)).trans_le
    (pow_add 2 N 2 ▸ Nat.pow_le_pow_right (by decide) hw)

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate with a Case 5a row (`rowAndOnPair`), from the gate
table at `Reg.passBase`, the gate and parameter masks and the paired mask in `mPair`. -/
private def aopTest : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c2 ← *c1; c1 ← c1 + wS;
  c4 ← *c1; c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c8 ← c7 >>> scanIdx; c8 ← c8 &&& wS;
  c3 ← c2 >>> wS; c9 ← c2 ^^^ c3; c3 ← c2 >>> c6; c9 ← c9 ^^^ c3; c3 ← c6 + wS;
  c3 ← c2 >>> c3; c9 ← c9 ^^^ c3; c9 ← c9 &&& wS; c8 ← c8 &&& c9;
  c7 ← *base; c7 ← c7 <<< c6; c3 ← c7 >>> c4; c3 ← c3 &&& wS; c8 ← c8 &&& c3;
  c3 ← c7 >>> c5; c3 ← c3 &&& wS; c8 ← c8 &&& c3;
  c3 ← c4 - c6; c3 ← mPair >>> c3; c3 ← c3 &&& wS;
  c9 ← c5 - c6; c9 ← mPair >>> c9; c9 ← c9 &&& wS; c3 ← c3 ||| c9; c8 ← c8 &&& c3;
  if c4 = c5 then [ result ← #0 ] else [ result ← c8 ] ]

open Reg in
/-- Whether the equation `Reg.scanIdx` is alive with at most two terms (`atMostTwo`), from the
equation table at `Reg.passBase`. -/
private def d3Test : Code .standard 32 := ram[
  c1 ← passBase + scanIdx; c2 ← *c1; c3 ← argN + wS; c4 ← c2 >>> c3; c4 ← c4 &&& wS;
  c5 ← wS <<< argN; c6 ← c2 % c5; c7 ← c6 - wS; c6 ← c6 &&& c7; c7 ← c6 - wS;
  c6 ← c6 &&& c7; c8 ← #0;
  if c6 = c8 then [ result ← c4 ] else [ result ← #0 ] ]

open Reg in
/-- Whether the equation `Reg.scanIdx` is alive and its word has the bit `Reg.argQ`, from the
equation table at `Reg.passBase`. -/
private def eqnBitTest : Code .standard 32 := ram[
  c1 ← passBase + scanIdx; c4 ← *c1; c5 ← argN + wS; c5 ← c4 >>> c5; c5 ← c5 &&& wS;
  c4 ← c5 * c4; c4 ← c4 >>> argQ; result ← c4 &&& wS ]

/-! ### One search after another -/

/-- One search: the scan `s`, then `hit` if it has a hit and `next` if not. A scan leaves its
bound in `Reg.passLen` and its first hit, or the bound, in `Reg.wT`. -/
private def stage (s hit next : Code .standard 32) : Code .standard 32 :=
  .seq s (.branch (.eq Reg.wT Reg.passLen) next hit)

/-- **One search.** If the scan `s` leaves `r.getD B` and the bound `B`, keeping the state of the
searches, then `stage s hit next` runs `hit` on a hit and `next` otherwise. -/
private theorem exec_stage {w b N E n B Ts T Th : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (r : Option ℕ) (hrB : ∀ j, r = some j → j < B) (R : Data 32 → Prop)
    (s hit next : Code .standard 32) (o : Option StepChoice) (oh : ℕ → Option StepChoice)
    (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hscan : ∃ z', ExecWithin w s z z' Ts ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = r.getD B ∧ z'.regs Reg.passLen = B ∧ R z' ∧
      ∀ i ∈ kept, z'.regs i = z.regs i)
    (hnext : ∀ z', Ctx b N E n P mem₀ z' →
      ∃ y, ExecWithin w next z' y T ∧ Post b N E n mem₀ o y)
    (hhit : ∀ j, r = some j → ∀ z', Ctx b N E n P mem₀ z' → R z' → z'.regs Reg.wT = j →
      ∃ y, ExecWithin w hit z' y Th ∧ Post b N E n mem₀ (oh j) y) :
    ∃ y, ExecWithin w (stage s hit next) z y (Ts + T + Th + 2) ∧
      Post b N E n mem₀ (match (generalizing := false) r with | some j => oh j | none => o) y := by
  obtain ⟨z₁, e₁, m₁, F₁, L₁, R₁, k₁⟩ := hscan
  have hC₁ := hC.of_kept m₁ k₁
  cases hr : r with
  | none =>
    obtain ⟨y, ey, hy⟩ := hnext z₁ hC₁
    exact ⟨y, (e₁.seq (ExecWithin.branch_pos (by rw [Cond.holds_eq, F₁, L₁, hr]; rfl) ey)).mono
      (by omega), hy⟩
  | some j =>
    obtain ⟨y, ey, hy⟩ := hhit j hr z₁ hC₁ R₁ (by rw [F₁, hr]; rfl)
    exact ⟨y, (e₁.seq (ExecWithin.branch_neg
      (by rw [Cond.holds_eq, F₁, L₁, hr]; exact Nat.ne_of_lt (hrB j hr)) ey)).mono (by omega), hy⟩

open Reg in
/-- No step: the tag `11`. -/
private def noneCode : Code .standard 32 := ram[ argA ← #11 ]

open Reg in
/-- A step with one argument: the hit of the scan and the tag. -/
private def hitCode (tag : ℕ) : Code .standard 32 := ram[ passVar ← wT; argA ← #tag ]

private theorem exec_noneCode {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ} (h4 : 4 ≤ w)
    (z : Data 32) (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w noneCode z y 1 ∧ Post b N E n mem₀ none y :=
  exec_hitPost noneCode hC (h := by
    wram_exec * [noneCode, fits_11 h4]
    dsimp only [ChoiceRegs]
    wram_simp)

private theorem exec_hitCode {w b N E n tag j : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}
    (c : StepChoice)
    (hc : ∀ regs : Fin 32 → ℕ, regs Reg.argA = tag → regs Reg.passVar = j → StepRegs regs c)
    (htag : Fits w tag) (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hF : z.regs Reg.wT = j) :
    ∃ y, ExecWithin w (hitCode tag) z y 2 ∧ Post b N E n mem₀ (some c) y :=
  exec_hitPost (hitCode tag) hC (hmem := ⟨trivial, trivial⟩) (hpres := rfl) (h := by
    wram_exec * [hitCode]
    exact hc _ (by wram_simp) (by wram_simp))

/-- A scan for the least bit of a word: the word into `Reg.argA` and `Reg.argD` and the bound
`N` into `Reg.passLen` by `g`, then `bothBitsCode`. -/
private theorem scan_lowBit {w N W : ℕ} (Tg : ℕ) (g : Code .standard 32) (z : Data 32)
    (hW : Fits w W) (hfN : Fits w (N + 1))
    (hmem : g.StoreFree := by decide)
    (hpres : g.preservesAll (fun i => decide (i ∈ kept)) = true := by decide)
    (hg : WP w g z fun y t => t ≤ Tg ∧ y.regs Reg.argA = W ∧ y.regs Reg.argD = W ∧
      y.regs Reg.passLen = N) :
    ∃ z', ExecWithin w (.seq g bothBitsCode) z z' (Tg + 13 * N + 6) ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = (lowBit? N W).getD N ∧ z'.regs Reg.passLen = N ∧ True ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨z₁, e₁, m₁, ⟨A₁, D₁, L₁⟩, k₁⟩ := exec_kept g hmem hpres hg
  obtain ⟨z₂, e₂, m₂, r₂, F₂⟩ := exec_bothBitsCode z₁ A₁ D₁ L₁ hW hW hfN
  exact ⟨z₂, (e₁.seq e₂).mono (by omega), m₂.trans m₁,
    by simp only [F₂, Bool.and_self, lowBit?], (r₂ _ (by decide)).trans L₁,
    trivial, fun i hi => (r₂ i (by revert i; decide)).trans (k₁ i hi)⟩

/-! ### The words of the bit scans -/

open Reg in
/-- The word of `(D2)`. -/
private def gD2 : Code .standard 32 := ram[
  c1 ← #2; c1 ← base + c1; c1 ← *c1; c2 ← mRead ||| mOut; c2 ← c1 &&& c2; argA ← c1 ^^^ c2;
  argD ← argA; passLen ← argN ]

open Reg in
/-- The word of `(D4)`. -/
private def gD4 : Code .standard 32 := ram[
  c1 ← *base; c1 ← c1 &&& mOne; c1 ← c1 &&& mEq; c2 ← mPair ||| mOut; c2 ← c1 &&& c2;
  argA ← c1 ^^^ c2; argD ← argA; passLen ← argN ]

open Reg in
/-- The word of Case 2. -/
private def gDeg : Code .standard 32 := ram[
  c1 ← *base; c1 ← c1 &&& mPair; c2 ← c1 &&& mOne; argA ← c1 ^^^ c2; argD ← argA;
  passLen ← argN ]

open Reg in
/-- The word of Case 3. -/
private def gShare : Code .standard 32 := ram[
  c1 ← *base; argA ← c1 &&& mShare; argD ← argA; passLen ← argN ]

open Reg in
/-- The word of Case 4. -/
private def gSys : Code .standard 32 := ram[
  c1 ← *base; c1 ← c1 &&& mPair; argA ← c1 &&& mEq; argD ← argA; passLen ← argN ]

open Reg in
/-- The gate mask, for the minimal gate. -/
private def gMin : Code .standard 32 := ram[
  c1 ← #2; c1 ← base + c1; argA ← *c1; argD ← argA; passLen ← argN ]

open Reg in
/-- The gate table for a scan of the gate rows. -/
private def gGate : Code .standard 32 := ram[ c1 ← #5; passBase ← base + c1; passLen ← argN ]

open Reg in
/-- The equation table for a scan of the equation words. -/
private def gEqn : Code .standard 32 := ram[
  c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5; c1 ← c1 + c2; passBase ← base + c1;
  passLen ← numE ]

section Glue

variable {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}

/-- A gate-row scan `.seq gGate (scanCode test)` preserving memory and `kept`. -/
private theorem exec_gateScan (hV : Env w b N E n P mem₀) {T : ℕ}
    (test : Code .standard 32) (pred : ℕ → Bool) (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hmem : test.StoreFree := by decide)
    (hpres : test.preservesAll (fun i =>
      decide (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨ 14 ≤ i.val)) = true :=
      by decide)
    (htest : ∀ z' : Data 32, ∀ K < N, z'.mem = mem₀ → z'.regs Reg.base = b →
      z'.regs Reg.passBase = b + 5 → z'.regs Reg.scanIdx = K → z'.regs Reg.wS = 1 →
      z'.regs mPair = (pPairMasks N E P).1 →
      z'.mem (b + 5 + (K + K + K)) = (P.gateRows.getD K ⟨0, 0, 0⟩).tt →
      z'.mem (b + 5 + (K + K + K) + 1) = (P.gateRows.getD K ⟨0, 0, 0⟩).left →
      z'.mem (b + 5 + (K + K + K) + 1 + 1) = (P.gateRows.getD K ⟨0, 0, 0⟩).right →
      Fits w (b + 5 + (K + K + K) + 1 + 1) →
      Fits w (P.gateRows.getD K ⟨0, 0, 0⟩).tt →
      WP w test z' fun y t => t ≤ T ∧ y.regs Reg.result = (pred K).toNat) :
    ∃ z', ExecWithin w (.seq gGate (scanCode test)) z z' (N * (T + 8) + 9) ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = ((List.range N).find? pred).getD N ∧ z'.regs Reg.passLen = N ∧
      True ∧ ∀ i ∈ kept, z'.regs i = z.regs i := by
  have f₁ : Fits w (b + 5) := hV.haddr.of_le (by omega)
  obtain ⟨z₁, e₁, m₁, ⟨p₁, l₁⟩, k₁⟩ := exec_kept gGate (w := w) (T := 3) (z := z)
    (Q := fun y => y.regs Reg.passBase = b + 5 ∧ y.regs Reg.passLen = N)
    (h := by wram_exec * [gGate, hC.base, hC.argN]; exact ⟨by wram_simp, by wram_simp⟩)
  have hC₁ := hC.of_kept m₁ k₁
  obtain ⟨z₂, e₂, m₂, r₂, F₂, -⟩ := exec_scanCode (T := T) test pred z₁ l₁ hV.fits_succ
    (fun z' hm hr hlt ho => by
      have hm₀ : z'.mem = mem₀ := hm.trans hC₁.mem
      obtain ⟨g₁, g₂, g₃⟩ := (hm₀ ▸ hV.img : Stored ⟨b, N, E, n⟩ P z'.mem).rowWords hV.ok hlt
      exact exec_scanTest test hmem hpres
        (htest z' _ hlt hm₀ ((hr _ (by decide)).trans hC₁.base) ((hr _ (by decide)).trans p₁)
          rfl ho ((hr _ (by decide)).trans hC₁.pair) g₁ g₂ g₃ (hV.haddr.of_le (by omega))
          (Fits.mono (show Fits 4 _ from (hV.ok.rowLt_getD _).1) hV.h4)))
  exact ⟨z₂, (e₁.seq e₂).mono (by omega), m₂.trans m₁, F₂, (r₂ _ (by decide)).trans l₁,
    trivial, fun i hi => (r₂ i (by revert i; decide)).trans (k₁ i hi)⟩

/-- An equation-table scan `scanCode test` over `List.range E`. -/
private theorem exec_eqnScan (hV : Env w b N E n P mem₀) {T : ℕ}
    (test : Code .standard 32) (pred : ℕ → Bool) (x : Data 32)
    (hm : x.mem = mem₀) (hN : x.regs Reg.argN = N) (hpb : x.regs Reg.passBase = b + 5 + 3 * N)
    (hlen : x.regs Reg.passLen = E)
    (hmem : test.StoreFree := by decide)
    (hpres : test.preservesAll (fun i =>
      decide (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨ i = Reg.wT ∨ 14 ≤ i.val)) = true :=
      by decide)
    (htest : ∀ z' : Data 32, ∀ K < E, z'.mem = mem₀ → z'.regs Reg.argN = N →
      z'.regs Reg.passBase = b + 5 + 3 * N → z'.regs Reg.scanIdx = K → z'.regs Reg.wS = 1 →
      (∀ i : Fin 32, 14 ≤ i.val → z'.regs i = x.regs i) →
      z'.mem (b + 5 + 3 * N + K) = P.eqnRows.getD K 0 → Fits w (P.eqnRows.getD K 0) →
      Fits w (b + 5 + 3 * N + K) → Fits w (N + 1) →
      WP w test z' fun y t => t ≤ T ∧ y.regs Reg.result = (pred K).toNat) :
    ∃ y, ExecWithin w (scanCode test) x y (E * (T + 8) + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range E).find? pred).getD E := by
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := T) test pred x hlen
    (hV.haddr.of_le (by omega)) (fun z' hmz hr hlt ho =>
      exec_scanTest test hmem hpres (htest z' _ hlt (hmz.trans hm)
        ((hr _ (by decide)).trans hN) ((hr _ (by decide)).trans hpb) rfl ho hr
        (by rw [hmz, hm]; exact hV.img.eqnRow (by rw [hV.ok.eqnRows_length]; exact hlt))
        (hV.ok.fits_eqn hV.hw _ hlt) (hV.haddr.of_le (by omega)) hV.fits_succ))
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

end Glue

/-! ### The steps with a second argument -/

section Hits

variable {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}

/-- The two argument codes of the gate row `G` of the image, at the addresses that the hit
programs compute. -/
private theorem Stored.rowArgs {G : ℕ} {mem : ℕ → ℕ} (hI : Stored ⟨b, N, E, n⟩ P mem)
    (hP : CodeOK N E n P) (hG : G < N) :
    mem (b + (G + G + G + 5) + 1) = (P.gateRows.getD G ⟨0, 0, 0⟩).left ∧
      mem (b + (G + G + G + 5) + 1 + 1) = (P.gateRows.getD G ⟨0, 0, 0⟩).right := by
  obtain ⟨-, g₂, g₃⟩ := hI.rowWords hP hG
  rw [show b + (G + G + G + 5) = b + 5 + (G + G + G) by omega]
  exact ⟨g₂, g₃⟩

open Reg in
/-- Case 5b on the minimal gate `Reg.wT`: the tag `9` if it has an auxiliary argument,
else `11` if the output reads it, else `10`. -/
private def minHit : Code .standard 32 := ram[
  passVar ← wT; c1 ← passVar + passVar; c1 ← c1 + passVar; c2 ← #5; c1 ← c1 + c2;
  c1 ← base + c1; c3 ← #1; c1 ← c1 + c3; c4 ← *c1; c1 ← c1 + c3; c5 ← *c1;
  c6 ← base + c3; c6 ← *c6; c7 ← #2; c6 ← c6 <<< c7; c8 ← c6 >>> c4; c8 ← c8 &&& c3;
  c9 ← c6 >>> c5; c9 ← c9 &&& c3; c8 ← c8 ||| c9;
  if c8 = c3 then [ argA ← #9 ]
  else [ if cU = passVar then [ argA ← #11 ] else [ argA ← #10 ] ] ]

private theorem exec_minHit (hV : Env w b N E n P mem₀) {G : ℕ} (hG : G < N) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) (hF : z.regs Reg.wT = G) :
    ∃ y, ExecWithin w minHit z y 26 ∧ Post b N E n mem₀
      (if rowAuxIn P (P.gateRows.getD G ⟨0, 0, 0⟩) then some (.swapAuxIn G)
        else if P.out / 2 - 2 = G then none else some (.pairCreation G)) y :=
  exec_hitPost minHit hC (h := by
    obtain ⟨g₂, g₃⟩ := (hC.mem ▸ hV.img : Stored ⟨b, N, E, n⟩ P z.mem).rowArgs hV.ok hG
    have f₁ : Fits w (b + (G + G + G + 5) + 1 + 1) := hV.haddr.of_le (by omega)
    have f₂ := fits_shiftLeft_two hV.ok.aux_lt hV.hw
    have f₃ := hV.maskFits.aux; have f₁₁ := fits_11 hV.h4
    wram_exec * [minHit, hC.mem, hV.img.aux, g₂, g₃, Nat.shiftRight_and_one, Bool.toNat_or_toNat]
    all_goals
      simp only [Bool.toNat_eq_one] at *
      simp only [rowAuxIn, codeIn, *, Bool.false_eq_true, ↓reduceIte, ChoiceRegs, StepRegs]
      first | exact ⟨by wram_simp, by wram_simp⟩ | wram_simp)

open Reg in
/-- Case 5a on the gate `Reg.wT`: its paired argument into `Reg.argQ`, and the tag `11`
if the output reads the gate, else `8`. -/
private def aopHit : Code .standard 32 := ram[
  passVar ← wT; c1 ← passVar + passVar; c1 ← c1 + passVar; c2 ← #5; c1 ← c1 + c2;
  c1 ← base + c1; c3 ← #1; c1 ← c1 + c3; c4 ← *c1; c1 ← c1 + c3; c5 ← *c1;
  c6 ← #2; c7 ← c4 - c6; c8 ← mPair >>> c7; c8 ← c8 &&& c3;
  if c8 = c3 then [ argQ ← c7 ] else [ argQ ← c5 - c6 ];
  if cU = passVar then [ argA ← #11 ] else [ argA ← #8 ] ]

private theorem exec_aopHit (hV : Env w b N E n P mem₀) {G : ℕ} (hG : G < N) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) (hF : z.regs Reg.wT = G) :
    ∃ y, ExecWithin w aopHit z y 21 ∧ Post b N E n mem₀
      (if P.out / 2 - 2 = G then none else some (.andOnPair G
        (if (pPairMasks N E P).1.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) then
          (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2
        else (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2))) y :=
  exec_hitPost aopHit hC (h := by
    obtain ⟨g₂, g₃⟩ := (hC.mem ▸ hV.img : Stored ⟨b, N, E, n⟩ P z.mem).rowArgs hV.ok hG
    obtain ⟨-, hl, hr⟩ := hV.ok.rowLt_getD G
    have hfN : Fits w (N + 2) := (fits_self w).of_le hV.hw
    have f₁ : Fits w (b + (G + G + G + 5) + 1 + 1) := hV.haddr.of_le (by omega)
    have f₂ := hV.maskFits.pair; have f₁₁ := fits_11 hV.h4
    have f₃ := hfN.of_le hl.le; have f₄ := hfN.of_le hr.le
    wram_exec * [aopHit, g₂, g₃, Nat.shiftRight_and_one]
    all_goals
      simp only [Bool.toNat_eq_one] at *
      simp only [*, Bool.false_eq_true, ↓reduceIte, ChoiceRegs, StepRegs]
      first | exact ⟨by wram_simp, by wram_simp, by wram_simp⟩ | wram_simp)

open Reg in
/-- Between the two scans of `(D4)`: the name found into `Reg.passVar` and `Reg.argQ`, then the
equation table. -/
private def d4Mid : Code .standard 32 := ram[
  passVar ← wT; argQ ← wT; c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5;
  c1 ← c1 + c2; passBase ← base + c1; passLen ← numE ]

open Reg in
/-- After the two scans of `(D4)`: no hit if the first scan had none. -/
private def d4Fin : Code .standard 32 := ram[
  if passVar = argN then [ wT ← passLen ] else [ wT ← wT ] ]

open Reg in
/-- The step of `(D4)`: the equation found into `Reg.argQ`, and the tag. -/
private def d4Hit : Code .standard 32 := ram[ argQ ← wT; argA ← #3 ]

/-- The scan of `(D4)`: the least name of `pUnitMask`, then the least alive equation with that
name. -/
private def sD4 : Code .standard 32 :=
  .seq (.seq gD4 bothBitsCode) (.seq d4Mid (.seq (scanCode eqnBitTest) d4Fin))

/-- The equation of `(D4)`, if there is a name and an equation. -/
private abbrev d4Eqn (N E : ℕ) (P : PackedState) : Option ℕ :=
  (lowBit? N (pUnitMask N E P)).bind fun x =>
    (List.range E).find? fun e => (eqnMask N P e).testBit x

private theorem exec_sD4 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ z', ExecWithin w sD4 z z' (13 * N + 16 * E + 31) ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = (d4Eqn N E P).getD E ∧ z'.regs Reg.passLen = E ∧
      z'.regs Reg.passVar = (lowBit? N (pUnitMask N E P)).getD N ∧
      ∀ i ∈ kept, z'.regs i = z.regs i := by
  obtain ⟨fp, -, -, -, fe, f1, fq, -, fo⟩ := hV.maskFits
  obtain ⟨z₁, e₁, m₁, F₁, -, -, k₁⟩ := scan_lowBit (W := pUnitMask N E P) 8 gD4 z
    (andNot_lt _ (Nat.and_lt_two_pow _ fe)) hV.fits_succ (hg := by
      wram_exec * [gD4, hC.mem, hV.img.params]
      exact ⟨by wram_simp [pUnitMask, andNot], by wram_simp [pUnitMask, andNot], by wram_simp⟩)
  have hC₁ := hC.of_kept m₁ k₁
  set X := (lowBit? N (pUnitMask N E P)).getD N
  obtain ⟨z₂, e₂, m₂, ⟨V₂, Q₂, p₂, l₂⟩, k₂⟩ := exec_kept d4Mid (w := w) (T := 8) (z := z₁)
    (Q := fun y => y.regs Reg.passVar = X ∧ y.regs Reg.argQ = X ∧
      y.regs Reg.passBase = b + 5 + 3 * N ∧ y.regs Reg.passLen = E) (h := by
      have f₁ : Fits w (b + (N + N + N + 5)) := hV.haddr.of_le (by omega)
      wram_exec * [d4Mid, hC₁.base, hC₁.argN, hC₁.numE, F₁]
      exact ⟨by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp⟩)
  have hC₂ := hC₁.of_kept m₂ k₂
  obtain ⟨z₃, e₃, m₃, r₃, F₃⟩ := exec_eqnScan hV (T := 8) eqnBitTest
    (fun e => (eqnMask N P e).testBit X) z₂ hC₂.mem hC₂.argN p₂ l₂
    (htest := fun z' K hK _ _ _ _ _ hr' hv f₂ f₁ f₃ => by
      have hQ := (hr' _ (by decide)).trans Q₂
      have f₆ : Fits w (eqnMask N P K) := (eqnMask_le N P K).trans_lt f₂
      wram_exec * [eqnBitTest, hv, ← eqnMask_eq_mul N P K, Nat.shiftRight_and_one]
      wram_simp)
  have hV₃ : z₃.regs Reg.passVar = X := (r₃ _ (by decide)).trans V₂
  have hN₃ : z₃.regs Reg.argN = N := (r₃ _ (by decide)).trans hC₂.argN
  have hL₃ : z₃.regs Reg.passLen = E := (r₃ _ (by decide)).trans l₂
  obtain ⟨z₄, e₄, m₄, ⟨F₄, L₄, V₄⟩, k₄⟩ := exec_kept d4Fin (w := w) (T := 3) (z := z₃)
    (Q := fun y => y.regs Reg.wT = (d4Eqn N E P).getD E ∧
      y.regs Reg.passLen = E ∧ y.regs Reg.passVar = X) (h := by
      cases hx : lowBit? N (pUnitMask N E P) with
      | none =>
        have hX : X = N := by simp [X, hx]
        wram_exec * [d4Fin, hV₃, hN₃, hL₃, hX]
        exact ⟨by wram_simp [d4Eqn, hx, Option.bind_none, Option.getD_none], by wram_simp [hL₃],
          by wram_simp [hV₃]⟩
      | some x =>
        have hX : X = x := by simp [X, hx]
        have hxN : x ≠ N := Nat.ne_of_lt (lowBit?_lt hx)
        wram_exec * [d4Fin, hV₃, hN₃, F₃, hX, hxN]
        exact ⟨by wram_simp [d4Eqn, hx, F₃, hX, Option.bind_some], by wram_simp [hL₃],
          by wram_simp [hV₃]⟩)
  exact ⟨z₄, (e₁.seq (e₂.seq (e₃.seq e₄))).mono (by omega), by rw [m₄, m₃, m₂, m₁], F₄, L₄, V₄,
    fun i hi => by
      rw [k₄ i hi, r₃ i ((by decide : ∀ j ∈ kept, 14 ≤ j.val) i hi), k₂ i hi, k₁ i hi]⟩

private theorem exec_d4Hit (hV : Env w b N E n P mem₀) {x e : ℕ} (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) (hx : z.regs Reg.passVar = x) (hF : z.regs Reg.wT = e) :
    ∃ y, ExecWithin w d4Hit z y 2 ∧ Post b N E n mem₀ (some (.deleteUnitParam x e)) y :=
  exec_hitPost d4Hit hC (h := by
    have f₃ : Fits w 3 := (fits_11 hV.h4).of_le (by decide)
    wram_exec * [d4Hit]
    exact ⟨by wram_simp, by wram_simp [hx], by wram_simp⟩)

end Hits

/-! ### The searches in the order of `chooseStep?` -/

/-- Case 5b on the minimal gate. -/
private def stMin : Code .standard 32 := stage (.seq gMin bothBitsCode) minHit noneCode
/-- Case 5a, then `stMin`. -/
private def stAop : Code .standard 32 := stage (.seq gGate (scanCode aopTest)) aopHit stMin
/-- Case 4, then `stAop`. -/
private def stSys : Code .standard 32 := stage (.seq gSys bothBitsCode) (hitCode 7) stAop
/-- Case 3, then `stSys`. -/
private def stShare : Code .standard 32 := stage (.seq gShare bothBitsCode) (hitCode 6) stSys
/-- Case 2, then `stShare`. -/
private def stDeg : Code .standard 32 := stage (.seq gDeg bothBitsCode) (hitCode 5) stShare
/-- The movable gate, then `stDeg`. -/
private def stMov : Code .standard 32 := stage (.seq gGate (scanCode movTest)) (hitCode 4) stDeg
/-- `(D4)`, then `stMov`. -/
private def stD4 : Code .standard 32 := stage sD4 d4Hit stMov
/-- `(D3)`, then `stD4`. -/
private def stD3 : Code .standard 32 := stage (.seq gEqn (scanCode d3Test)) (hitCode 2) stD4
/-- `(D2)`, then `stD3`. -/
private def stD2 : Code .standard 32 := stage (.seq gD2 bothBitsCode) (hitCode 1) stD3
/-- `(D1)`, then `stD2`. -/
private def stD1 : Code .standard 32 := stage (.seq gGate (scanCode d1Test)) (hitCode 0) stD2

section Stages

variable {w b N E n : ℕ} {P : PackedState} {mem₀ : ℕ → ℕ}

/-- A stage whose hit branch writes a single-argument `StepChoice` via `hitCode tag`. -/
private theorem exec_hitStage (hV : Env w b N E n P mem₀) {B Ts T T' : ℕ} (r : Option ℕ)
    (hrB : ∀ j, r = some j → j < B) (s next : Code .standard 32) (tag : ℕ)
    (o : Option StepChoice) (ctor : ℕ → StepChoice) (z : Data 32) (hC : Ctx b N E n P mem₀ z)
    (hscan : ∃ z', ExecWithin w s z z' Ts ∧ z'.mem = z.mem ∧
      z'.regs Reg.wT = r.getD B ∧ z'.regs Reg.passLen = B ∧ True ∧
      ∀ i ∈ kept, z'.regs i = z.regs i)
    (hnext : ∀ z', Ctx b N E n P mem₀ z' →
      ∃ y, ExecWithin w next z' y T ∧ Post b N E n mem₀ o y)
    (htag : tag ≤ 11 := by decide)
    (hctor : ∀ j (regs : Fin 32 → ℕ), regs Reg.argA = tag → regs Reg.passVar = j →
      StepRegs regs (ctor j) := by exact fun _ _ h₁ h₂ => ⟨h₁, h₂⟩)
    (hT : Ts + T + 4 ≤ T' := by omega) :
    ∃ y, ExecWithin w (stage s (hitCode tag) next) z y T' ∧
      Post b N E n mem₀
        (match (generalizing := false) r with | some j => some (ctor j) | none => o) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := B) r hrB (fun _ => True) s (hitCode tag) next
    o (fun j => some (ctor j)) z hC hscan hnext
    (fun j _ z' hC' _ hF' =>
      exec_hitCode (ctor j) (hctor j) ((fits_11 hV.h4).of_le htag) z' hC' hF')
  exact ⟨y, ey.mono hT, hy⟩

/-- A `lowBit?` stage with a single-argument `hitCode tag` (`stSys`, `stShare`, `stDeg`, `stD2`). -/
private theorem exec_lowBitStage (hV : Env w b N E n P mem₀) {T T' W : ℕ} (Tg : ℕ)
    (g next : Code .standard 32) (tag : ℕ) (o : Option StepChoice)
    (ctor : ℕ → StepChoice) (z : Data 32) (hC : Ctx b N E n P mem₀ z) (hW : Fits w W)
    (hg : WP w g z fun y t => t ≤ Tg ∧ y.regs Reg.argA = W ∧ y.regs Reg.argD = W ∧
      y.regs Reg.passLen = N)
    (hnext : ∀ z', Ctx b N E n P mem₀ z' →
      ∃ y, ExecWithin w next z' y T ∧ Post b N E n mem₀ o y)
    (htag : tag ≤ 11 := by decide)
    (hctor : ∀ j (regs : Fin 32 → ℕ), regs Reg.argA = tag → regs Reg.passVar = j →
      StepRegs regs (ctor j) := by exact fun _ _ h₁ h₂ => ⟨h₁, h₂⟩)
    (hT : Tg + 13 * N + 6 + T + 4 ≤ T' := by omega)
    (hmem : g.StoreFree := by decide)
    (hpres : g.preservesAll (fun i => decide (i ∈ kept)) = true := by decide) :
    ∃ y, ExecWithin w (stage (.seq g bothBitsCode) (hitCode tag) next) z y T' ∧
      Post b N E n mem₀
        (match (generalizing := false) lowBit? N W with | some j => some (ctor j) | none => o) y :=
  exec_hitStage hV (lowBit? N W) (fun _ hj => lowBit?_lt hj) (.seq g bothBitsCode) next tag
    o ctor z hC (scan_lowBit Tg g z hW hV.fits_succ hmem hpres hg) hnext htag hctor hT

private theorem exec_stMin (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stMin z y (13 * N + 40) ∧
      Post b N E n mem₀ (pChooseMin N P (P.out / 2 - 2)) y := by
  have f₁ : Fits w (b + 2) := hV.haddr.of_le (by omega)
  have fg := hV.maskFits.gates
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N) (lowBit? N P.gates)
    (fun _ hj => lowBit?_lt hj) (fun _ => True) (.seq gMin bothBitsCode) minHit noneCode none _
    z hC (scan_lowBit 5 gMin z fg hV.fits_succ (hg := by
      wram_exec * [gMin, hC.mem, hV.img.gates]
      exact ⟨by wram_simp, by wram_simp, by wram_simp⟩))
    (fun z' hC' => exec_noneCode hV.h4 z' hC')
    (fun _ hj z' hC' _ hF' => exec_minHit hV (lowBit?_lt hj) z' hC' hF')
  exact ⟨y, ey.mono (by omega), hy⟩

private theorem exec_stAop (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stAop z y (62 * N + 72) ∧
      Post b N E n mem₀ (pChooseAndOnPair N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := N)
    ((List.range N).find? fun G => P.gates.testBit G &&
      rowAndOnPair P (pPairMasks N E P).1 (P.gateRows.getD G ⟨0, 0, 0⟩))
    (fun _ hj => List.mem_range.1 (List.mem_of_find?_eq_some hj)) (fun _ => True)
    (.seq gGate (scanCode aopTest)) aopHit stMin (pChooseMin N P (P.out / 2 - 2)) _ z hC
    (exec_gateScan hV (T := 41) aopTest _ z hC
      (htest := fun z' K hK hm _ _ _ _ _ g₁ g₂ g₃ f₁ f₄ => by
      obtain ⟨fp, -, fg, -, -, -, fpair, -, -⟩ := hV.maskFits
      have f₃ := fits_shiftLeft_two hV.ok.params_lt hV.hw
      obtain ⟨-, hl, hr⟩ := hV.ok.rowLt_getD K
      have hfN : Fits w (N + 2) := (fits_self w).of_le hV.hw
      wram_exec * [aopTest, hm, hV.img.gates, hV.img.params, g₁, g₂, g₃,
        Nat.shiftRight_and_one, parity_and_one, Bool.toNat_and_toNat, Bool.toNat_or_toNat]
      · wram_simp; simp [-List.getD_eq_getElem?_getD, rowAndOnPair, *]
      · wram_simp; simp [-List.getD_eq_getElem?_getD, rowAndOnPair, codeIn, bne_iff_ne.mpr ‹_›,
          Bool.and_assoc]))
    (exec_stMin hV)
    (fun _ hj z' hC' _ hF' =>
      exec_aopHit hV (List.mem_range.1 (List.mem_of_find?_eq_some hj)) z' hC' hF')
  exact ⟨y, ey.mono (by omega), by
    unfold pChooseAndOnPair pFindAndOnPair
    cases h : (List.range N).find? fun G => P.gates.testBit G &&
      rowAndOnPair P (pPairMasks N E P).1 (P.gateRows.getD G ⟨0, 0, 0⟩) <;>
        (rw [h] at hy; exact hy)⟩

private theorem exec_stSys (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stSys z y (75 * N + 87) ∧
      Post b N E n mem₀ (pChooseInSystem N E P (P.out / 2 - 2)) y :=
  exec_lowBitStage hV 5 gSys stAop 7 _ .pairInSystem z hC
    (Nat.and_lt_two_pow _ hV.maskFits.eq) (hg := by
      obtain ⟨fp, -, -, -, fe, -, fq, -, -⟩ := hV.maskFits
      wram_exec * [gSys, hC.mem, hV.img.params]
      exact ⟨by wram_simp [pInSystemMask], by wram_simp [pInSystemMask], by wram_simp⟩)
    (exec_stAop hV)

private theorem exec_stShare (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stShare z y (88 * N + 101) ∧
      Post b N E n mem₀ (pChooseShare N E P (P.out / 2 - 2)) y :=
  exec_lowBitStage hV 4 gShare stSys 6 _ .partnersShareChild z hC
    (Nat.and_lt_two_pow _ hV.maskFits.share) (hg := by
      obtain ⟨fp, -, -, -, -, -, -, fs, -⟩ := hV.maskFits
      wram_exec * [gShare, hC.mem, hV.img.params]
      exact ⟨by wram_simp [pShareMask], by wram_simp [pShareMask], by wram_simp⟩)
    (exec_stSys hV)

private theorem exec_stDeg (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stDeg z y (101 * N + 117) ∧
      Post b N E n mem₀ (pChooseDegPair N E P (P.out / 2 - 2)) y :=
  exec_lowBitStage hV (W := pDegPairMask N E P) 6 gDeg stShare 5 _ .degeneratePair z hC
    (andNot_lt _ (Nat.and_lt_two_pow _ hV.maskFits.pair)) (hg := by
      obtain ⟨fp, -, -, -, -, f1, fq, -, -⟩ := hV.maskFits
      wram_exec * [gDeg, hC.mem, hV.img.params]
      exact ⟨by wram_simp [pDegPairMask, andNot], by wram_simp [pDegPairMask, andNot],
        by wram_simp⟩)
    (exec_stShare hV)

private theorem exec_stMov (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stMov z y (141 * N + 130) ∧
      Post b N E n mem₀ (pChooseMovable N E P (P.out / 2 - 2)) y :=
  exec_hitStage hV (pFindMovable N P) (fun _ hj => List.mem_range.1 (List.mem_of_find?_eq_some hj))
    (.seq gGate (scanCode movTest)) stDeg 4 _ .moveAffine z hC
    (exec_gateScan hV (T := 32) movTest _ z hC
      (htest := fun z' K hK hm _ _ _ _ _ g₁ g₂ g₃ f₁ f₄ => by
      have f₂ := hV.maskFits.gates
      have f₃ := fits_shiftLeft_two hV.ok.gates_lt hV.hw
      wram_exec * [movTest, hm, hV.img.gates, g₁, g₂, g₃, Nat.shiftRight_and_one,
        parity_and_one, Bool.toNat_xor_one, Bool.toNat_and_toNat]
      wram_simp
      simp [rowMovable, codeIn, Bool.and_assoc]))
    (exec_stDeg hV)

private theorem exec_stD4 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD4 z y (154 * N + 16 * E + 171) ∧
      Post b N E n mem₀ (pChooseD4 N E P (P.out / 2 - 2)) y := by
  obtain ⟨y, ey, hy⟩ := exec_stage (w := w) (B := E) (d4Eqn N E P)
    (fun _ hj => Exists.elim (Option.bind_eq_some_iff.1 hj) fun _ h =>
      List.mem_range.1 (List.mem_of_find?_eq_some h.2))
    (fun z' => z'.regs Reg.passVar = (lowBit? N (pUnitMask N E P)).getD N) sD4 d4Hit stMov
    (pChooseMovable N E P (P.out / 2 - 2))
    (fun e => some (.deleteUnitParam ((lowBit? N (pUnitMask N E P)).getD N) e)) z hC
    (exec_sD4 hV z hC) (exec_stMov hV) (fun _ _ z' hC' hx hF' => exec_d4Hit hV z' hC' hx hF')
  refine ⟨y, ey.mono (by omega), ?_⟩
  unfold pChooseD4 pFindD4
  cases h : lowBit? N (pUnitMask N E P) with
  | none => simpa [d4Eqn, h] using hy
  | some x =>
    cases he : (List.range E).find? fun e => (eqnMask N P e).testBit x <;>
      simpa [d4Eqn, h, he] using hy

private theorem exec_stD3 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD3 z y (154 * N + 39 * E + 187) ∧
      Post b N E n mem₀ (pChooseD3 N E P (P.out / 2 - 2)) y :=
  exec_hitStage hV (Ts := 23 * E + 12) (pFindD3 N E P)
    (fun _ hj => List.mem_range.1 (List.mem_of_find?_eq_some hj))
    (.seq gEqn (scanCode d3Test)) stD4 2 _ .deleteShortEqn z hC (by
      obtain ⟨z₁, e₁, m₁, ⟨p₁, l₁⟩, k₁⟩ := exec_kept gEqn (w := w) (T := 6) (z := z)
        (Q := fun y => y.regs Reg.passBase = b + 5 + 3 * N ∧ y.regs Reg.passLen = E) (h := by
          have f₁ : Fits w (b + (N + N + N + 5)) := hV.haddr.of_le (by omega)
          wram_exec * [gEqn, hC.base, hC.argN, hC.numE]
          exact ⟨by wram_simp; omega, by wram_simp⟩)
      have hC₁ := hC.of_kept m₁ k₁
      obtain ⟨z₂, e₂, m₂, r₂, F₂⟩ := exec_eqnScan hV (T := 15) d3Test
        (fun e => (P.eqnRows.getD e 0).testBit (N + 1) && atMostTwo (P.eqnRows.getD e 0 % 2 ^ N))
        z₁ hC₁.mem hC₁.argN p₁ l₁ (htest := fun z' K hK _ _ _ _ _ _ hv f₂ f₁ f₃ => by
          have f₄ : Fits w (2 ^ N) :=
            Nat.pow_lt_pow_right (by decide)
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hV.hw)
          wram_exec * [d3Test, hv, Nat.one_shiftLeft, Nat.shiftRight_and_one]
          · wram_simp
            simp [-List.getD_eq_getElem?_getD, atMostTwo, beq_iff_eq.mpr ‹_›]
          · wram_simp
            simp [-List.getD_eq_getElem?_getD, atMostTwo, beq_eq_false_iff_ne.mpr ‹_›])
      exact ⟨z₂, (e₁.seq e₂).mono (by omega), m₂.trans m₁, F₂, (r₂ _ (by decide)).trans l₁,
        trivial, fun i hi => (r₂ i ((by decide : ∀ j ∈ kept, 14 ≤ j.val) i hi)).trans (k₁ i hi)⟩)
    (exec_stD4 hV)

private theorem exec_stD2 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD2 z y (167 * N + 39 * E + 205) ∧
      Post b N E n mem₀ (pChooseD2 N E P (P.out / 2 - 2)) y :=
  exec_lowBitStage hV (W := pDeadMask N P) 8 gD2 stD3 1 _ .deleteDeadGate z hC
    (andNot_lt _ hV.maskFits.gates) (hg := by
      have f₁ : Fits w (b + 2) := hV.haddr.of_le (by omega)
      obtain ⟨-, -, fg, fr, -, -, -, -, fo⟩ := hV.maskFits
      wram_exec * [gD2, hC.mem, hV.img.gates]
      exact ⟨by wram_simp [pDeadMask, andNot], by wram_simp [pDeadMask, andNot], by wram_simp⟩)
    (exec_stD3 hV)

private theorem exec_stD1 (hV : Env w b N E n P mem₀) (z : Data 32)
    (hC : Ctx b N E n P mem₀ z) :
    ∃ y, ExecWithin w stD1 z y (196 * N + 39 * E + 218) ∧
      Post b N E n mem₀ (pChooseD1 N E P (P.out / 2 - 2)) y :=
  exec_hitStage hV (pFindD1 P) (fun _ hj => by
      have := List.mem_range.1 (List.mem_of_find?_eq_some hj)
      rwa [hV.ok.gateRows_length] at this)
    (.seq gGate (scanCode d1Test)) stD2 0 _ .deleteConstantGate z hC (by
      have hsc := exec_gateScan hV (T := 21) d1Test
        (fun J => P.gates.testBit J && isDegenerateRow (P.gateRows.getD J ⟨0, 0, 0⟩))
        z hC (htest := fun z' K hK hm _ _ _ _ _ _ g₂ g₃ f₁ _ => by
          have f₂ := hV.maskFits.gates
          wram_exec * [d1Test, hm, hV.img.gates, g₂, g₃, Nat.shiftRight_and_one]
          all_goals
            wram_simp
            symm
            cases P.gates.testBit K <;>
              simp [-List.getD_eq_getElem?_getD, isDegenerateRow, *])
      rwa [pFindD1, hV.ok.gateRows_length])
    (exec_stD2 hV)

end Stages


/-! ### The choice program -/

/-- The choice program on the memory image: the masks, then no step if the output is a constant
or a parameter, else the searches in the order of `chooseStep?` (`exec_chooseCode`). -/
def chooseCode : Code .standard 32 :=
  .seq maskCode (.seq outCode (.branch (.lt c1 c3) noneCode (.branch (.eq c4 c2) noneCode stD1)))

/-- The instruction bound of `chooseCode` for `N` names, `E` equation words and `k` pair
records, in the library's Word-RAM cost model. -/
@[expose] def chooseTime (N E k : ℕ) : ℕ :=
  224 * N + 58 * E + k * (31 * N + 19 * E + 52) + 266

attribute [local wram_arith] chooseTime maskTime

/-- `chooseTime` is monotone in the number of pair records. -/
theorem chooseTime_mono (N E : ℕ) {k k' : ℕ} (h : k ≤ k') :
    chooseTime N E k ≤ chooseTime N E k' := by stride_omega

/-- **The step choice on the memory image.** With the base address `b`, the name bound `N` and
the numbers `E` and `n` of equation words and parameter rows in `Reg.base`, `Reg.argN`,
`Reg.numE` and `Reg.numIn`, on the image of a packed state `P` with `CodeOK`, at every width
`w ≥ 4`, `w ≥ N + 2` at which `b + 5 + 3 N + E + n + 2 k` fits (the address past the `k` pair
records), `chooseCode` leaves the choice `pChooseStep? N E P` in the registers
(`ChoiceRegs`: the tag and the arguments of the step as `stepCode` reads them, or the tag `11`
for no step) and `11` in `chooseLimit`, within `chooseTime N E k` instructions. It keeps the
memory and the four registers `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`. -/
theorem exec_chooseCode {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w chooseCode x y (chooseTime N E P.pairs.length) ∧ y.mem = x.mem ∧
      ChoiceRegs y.regs (pChooseStep? N E P) ∧ y.regs chooseLimit = 11 ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
      y.regs Reg.numIn = n := by
  refine WP.exists_execWithin ?_; unfold chooseCode
  have hV : Env w b N E n P x.mem := ⟨h4, hw, haddr, hI, hP⟩
  wram_call (exec_maskCode x hb hN hE hn hw haddr hI hP)
    with x₀ ⟨m₀, R₀, O₀, Q₀, P₀, S₀, b₀, N₀, E₀, n₀⟩
  wram_call (exec_outCode hV x₀ m₀ b₀ N₀ E₀ n₀ R₀ O₀ Q₀ P₀ S₀) with x₁ ⟨hC, C1, C2, C3, C4⟩
  by_cases h₁ : P.out / 2 < 2
  · wram_exec * [h₁]; wram_call (exec_noneCode h4 x₁ hC) with y hy
    rw [pChooseStep?, ite_eq_left h₁]; exact ⟨by stride_omega, hy⟩
  · cases h₂ : P.params.testBit (P.out / 2 - 2) with
    | true =>
      wram_exec * [h₁, h₂]; wram_call (exec_noneCode h4 x₁ hC) with y hy
      rw [pChooseStep?, ite_eq_right h₁, ite_eq_left h₂]; exact ⟨by stride_omega, hy⟩
    | false =>
      wram_exec * [h₁, h₂]; wram_call (exec_stD1 hV x₁ hC) with y hy
      rw [pChooseStep?, ite_eq_right h₁, ite_eq_right (by simp [h₂])]; exact ⟨by stride_omega, hy⟩

/-- **The step choice of the refuter on the memory image.** On the image of a packed state that
represents a valid state `S`, under the width hypotheses of `exec_chooseCode`, `chooseCode`
leaves the choice `chooseStep? S` of the refuter in the registers (`ChoiceRegs`) and `11` in
`chooseLimit`, within `chooseTime N E k` instructions, `k` the number of pair records. It keeps
the memory and the four registers `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`. -/
theorem Rep.exec_chooseCode {n w b N E : ℕ} {P : PackedState}
    {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w chooseCode x y (chooseTime N E P.pairs.length) ∧ y.mem = x.mem ∧
      ChoiceRegs y.regs (chooseStep? S) ∧ y.regs chooseLimit = 11 ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
      y.regs Reg.numIn = n := by
  rw [← h.pChooseStep?_eq hS]
  exact Refuter4n.exec_chooseCode x hb hN hE hn h4 hw haddr hI (h.codeOK hS)

end Cslib.Algorithms.WordRAM.Refuter4n
