/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedPairCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM code for Case 3 of the packed `4n - 9d` refuter

Standard-basis Word-RAM programs for the step `.partnersShareChild p` (Case 3) of the packed refuter
(`pApplyStep`) on the memory image `Stored` of a packed state with the bounds `CodeOK`, each with an
execution theorem in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every
instruction is charged). The execution theorems are stated for the image `Stored L P` at a layout
`L`, with the addresses of `Layout`. This file continues `PackedPairCode` (issue `#4322`, Milestone
4); it claims no running time for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.partnersShareChildCode`, `partnersShareChildTime`: Case 3,
  the step `.partnersShareChild p` (`pPartnersShareChild`) on the image, a fixed
  `Code .standard 32`, and its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_partnersShareChildCode`: `partnersShareChildCode` turns
  the image of `P` at `L` into the image of `pApplyStep L.N L.E P (.partnersShareChild p)` within
  `partnersShareChildTime L.N L.E L.n k` instructions.

The dispatch on the step choice is not in this file.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Reg (dA dB dC)

variable {n : ℕ}

/-! ### Case 3 -/

/-- The zero constant. -/
private abbrev kZ : Fin 32 := 0
/-- The one constant. -/
private abbrev kO : Fin 32 := 1
/-- The first member of the pair. -/
private abbrev kF : Fin 32 := 2
/-- Its bias. -/
private abbrev kFB : Fin 32 := 3
/-- The second member of the pair. -/
private abbrev kS : Fin 32 := 4
/-- Its bias. -/
private abbrev kSB : Fin 32 := 5
/-- The negated second bias. -/
private abbrev kNS : Fin 32 := 6
/-- Whether the left argument is the first member. -/
private abbrev kLa : Fin 32 := 7
/-- Whether the right argument is the first member. -/
private abbrev kRa : Fin 32 := 8
/-- A scratch word. -/
private abbrev kTa : Fin 32 := 9
/-- A scratch word. -/
private abbrev kT1 : Fin 32 := 10
/-- A scratch word. -/
private abbrev kT2 : Fin 32 := 11
/-- A value of the gate. -/
private abbrev kV1 : Fin 32 := 12
/-- A value of the gate. -/
private abbrev kV2 : Fin 32 := 13

/-- The members of a candidate of the pair search are `p` and `q / 8`, below `N` for `p < N`
and `q < 8 N`. -/
private theorem pairCand_lt {N p q : ℕ} (hp : p < N) (hq : q < 8 * N) :
    (pairCand p q).fst < N ∧ (pairCand p q).snd < N := by
  unfold pairCand pairCandidate
  split <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩

open Reg in
/-- `rowPhi` of the row `Reg.argD`, with the indicators `kLa`, `kRa` of the arguments equal to
the first member, at the values `a`, `b`, into `o`. -/
private def phiCode (a b o : Fin 32) : Code .standard 32 := ram[
  kTa ← a ^^^ b; kT1 ← kLa &&& kTa; kT1 ← b ^^^ kT1; kT2 ← kRa &&& kTa; kT2 ← b ^^^ kT2;
  kT1 ← kT1 + kT1; kT1 ← kT1 + kT2; kT1 ← argD >>> kT1; o ← kT1 &&& kO ]

private theorem exec_phiCode {w t : ℕ} {r : GateRow} {A B : Bool} (a b o : Fin 32) (z : Data 32)
    (ha : z.regs a = A.toNat) (hb : z.regs b = B.toNat) (htt : z.regs Reg.argD = r.tt)
    (hla : z.regs kLa = (decide (r.left = t + 2)).toNat)
    (hra : z.regs kRa = (decide (r.right = t + 2)).toNat) (hone : z.regs kO = 1)
    (hb₁ : b ≠ kTa) (hb₂ : b ≠ kT1) (hb₃ : b ≠ kT2) (hft : Fits w r.tt) (h4 : 4 ≤ w) :
    ∃ z', ExecWithin w (phiCode a b o) z z' 9 ∧ z'.mem = z.mem ∧
      z'.regs o = (rowPhi r t A B).toNat ∧
      ∀ i : Fin 32, i ≠ o → i ≠ kTa → i ≠ kT1 → i ≠ kT2 → z'.regs i = z.regs i := by
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have h0 : Fits w 0 := h15.of_le (by omega)
  have h1 : Fits w 1 := h15.of_le (by omega)
  have h2 : Fits w 2 := h15.of_le (by omega)
  have h3 : Fits w 3 := h15.of_le (by omega)
  have hsr : ∀ k, Fits w (r.tt >>> k) := fun k =>
    hft.of_le (Nat.shiftRight_le _ _)
  have hs1 := hsr 1
  have hs2 := hsr 2
  have hs3 := hsr 3
  have hbt : ∀ k, Fits w (r.tt.testBit k).toNat := fun k => h1.of_le (Bool.toNat_le _)
  have hb0 := hbt 0
  have hb1 := hbt 1
  have hb2 := hbt 2
  have hb3 := hbt 3
  have hq0 : r.tt &&& 1 = (r.tt.testBit 0).toNat := by simpa using Nat.shiftRight_and_one r.tt 0
  have x₀ : (0 : ℕ) ^^^ 0 = 0 := by decide
  have x₁ : (0 : ℕ) ^^^ 1 = 1 := by decide
  have x₂ : (1 : ℕ) ^^^ 0 = 1 := by decide
  have x₃ : (1 : ℕ) ^^^ 1 = 0 := by decide
  have a₀ : (0 : ℕ) &&& 0 = 0 := by decide
  have a₁ : (0 : ℕ) &&& 1 = 0 := by decide
  have a₂ : (1 : ℕ) &&& 0 = 0 := by decide
  have a₃ : (1 : ℕ) &&& 1 = 1 := by decide
  have p₀ : (0 : ℕ) + 0 = 0 := rfl
  have p₁ : (0 : ℕ) + 1 = 1 := rfl
  have p₂ : (1 : ℕ) + 1 = 2 := rfl
  have p₃ : (2 : ℕ) + 0 = 2 := rfl
  have p₄ : (2 : ℕ) + 1 = 3 := rfl
  have s₀ : r.tt >>> 0 = r.tt := Nat.shiftRight_zero
  by_cases hl : r.left = t + 2 <;> by_cases hr : r.right = t + 2 <;> cases A <;> cases B <;>
    simp only [hl, hr, decide_true, decide_false, Bool.toNat_true,
      Bool.toNat_false] at hla hra ha hb <;>
    refine WP.exists_execWithin ?_ <;>
    unfold phiCode <;>
    wram_exec [ha, hb, htt, hla, hra, hone, h0, h1, h2, h3, hs1, hs2, hs3, hft, hb0, hb1, hb2,
      hb3, hq0, x₀, x₁, x₂, x₃, a₀, a₁, a₂, a₃, p₀, p₁, p₂, p₃, p₄, s₀,
      Nat.shiftRight_and_one] <;>
    exact ⟨rfl, by wram_simp; simp [rowPhi, hl, hr, idx], fun i h₁ h₂ h₃ h₄ => by wram_simp⟩

open Reg in
/-- From the pair record `Reg.pairFst`, `Reg.pairSnd` and the arguments `Reg.tmp₁`, `Reg.tmp₂` of
the gate row: the constants, the members and their biases, the negated second bias, and the
indicators of the arguments equal to the first member. -/
private def c3Prep : Code .standard 32 := ram[
  kZ ← #0; kO ← #1; kF ← pairFst >>> kO; kFB ← pairFst &&& kO; kS ← pairSnd >>> kO;
  kSB ← pairSnd &&& kO; kNS ← kSB ^^^ kO; kTa ← #2; kTa ← kF + kTa;
  if tmp₁ = kTa then [ kLa ← #1 ] else [ kLa ← #0 ];
  if tmp₂ = kTa then [ kRa ← #1 ] else [ kRa ← #0 ] ]

private theorem exec_c3Prep {w N f s : ℕ} {fb sb : Bool} {r : GateRow} (z : Data 32)
    (h₁ : z.regs Reg.pairFst = 2 * f + fb.toNat) (h₂ : z.regs Reg.pairSnd = 2 * s + sb.toNat)
    (hl : z.regs Reg.tmp₁ = r.left) (hr : z.regs Reg.tmp₂ = r.right) (hf : f < N) (hs : s < N)
    (hw : N + 2 ≤ w) :
    ∃ z', ExecWithin w c3Prep z z' 15 ∧ z'.mem = z.mem ∧ z'.regs kZ = 0 ∧ z'.regs kO = 1 ∧
      z'.regs kF = f ∧ z'.regs kFB = fb.toNat ∧ z'.regs kS = s ∧ z'.regs kSB = sb.toNat ∧
      z'.regs kNS = (!sb).toNat ∧ z'.regs kLa = (decide (r.left = f + 2)).toNat ∧
      z'.regs kRa = (decide (r.right = f + 2)).toNat ∧
      ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  have hNw : Fits w (N + 2) := (fits_self w).of_le hw
  have h0 : Fits w 0 := hNw.of_le (by omega)
  have h1 : Fits w 1 := hNw.of_le (by omega)
  have h2 : Fits w 2 := hNw.of_le (by omega)
  have hff : Fits w f := hNw.of_le (by omega)
  have hfs : Fits w s := hNw.of_le (by omega)
  have hf2 : Fits w (f + 2) := hNw.of_le (by omega)
  have hfb : Fits w fb.toNat := h1.of_le (Bool.toNat_le _)
  have hsb : Fits w sb.toNat := h1.of_le (Bool.toNat_le _)
  have hns : Fits w (!sb).toNat := h1.of_le (Bool.toNat_le _)
  have hd₁ : (2 * f + fb.toNat) >>> 1 = f := by rw [← Nat.bit_val, Nat.bit_shiftRight_one]
  have hd₂ : (2 * s + sb.toNat) >>> 1 = s := by rw [← Nat.bit_val, Nat.bit_shiftRight_one]
  have hm₁ : (2 * f + fb.toNat) &&& 1 = fb.toNat := by
    rw [← Nat.bit_val, Nat.and_one_is_mod, Nat.bit_mod_two]
  have hm₂ : (2 * s + sb.toNat) &&& 1 = sb.toNat := by
    rw [← Nat.bit_val, Nat.and_one_is_mod, Nat.bit_mod_two]
  have hn : sb.toNat ^^^ 1 = (!sb).toNat := by cases sb <;> decide
  by_cases el : r.left = f + 2 <;> by_cases er : r.right = f + 2 <;>
    simp only [el, er, eq_self, decide_true, decide_false, Bool.toNat_true,
      Bool.toNat_false] <;>
    refine WP.exists_execWithin ?_ <;>
    unfold c3Prep <;>
    wram_exec [h₁, h₂, hl, hr, h0, h1, h2, hff, hfs, hf2, hfb, hsb, hns, hd₁, hd₂, hm₁, hm₂, hn,
      el, er] <;>
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

open Reg in
/-- Fix `Reg.passVar` to the literal `Reg.argB`, `Reg.argC` (`restrictCode`), then delete the gate
`Reg.argQ` as the constant `Reg.tmp₂` (`deleteGateCode`). -/
private def c3Tail : Code .standard 32 :=
  .seq restrictCode (.seq (ram[ passVar ← argQ; argB ← tmp₂; argC ← #0 ]) deleteGateCode)

private theorem exec_c3Tail {w b N E n xv la ln G c : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hx : z.regs Reg.passVar = xv) (hla : z.regs Reg.argB = la)
    (hln : z.regs Reg.argC = ln) (hG : z.regs Reg.argQ = G) (hc : z.regs Reg.tmp₂ = c)
    (hxN : xv < N) (haN : la < N + 2) (hln1 : ln ≤ 1) (hGN : G < N) (hc1 : c ≤ 1) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w c3Tail z y (74 * N + 28 * E + 14 * n + 20 * P.pairs.length + 156) ∧
      Stored ⟨b, N, E, n⟩ ((P.restrictAvoid N xv la ln).deleteGate N G c 0) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD →
        y.regs i = z.regs i) ∧
      ∀ c', (c' < b ∨ b + 5 + 3 * N + E + n + 2 * P.pairs.length ≤ c') → y.mem c' = z.mem c' := by
  obtain ⟨x₁, e₁, I₁, r₁, f₁⟩ :=
    exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) z hb hN hE hn hx hla hln hxN haN hln1 h4 hw
      haddr hI hP
  dsimp only [Layout.pairAddr, Nat.add_zero] at e₁ I₁ f₁
  have hP₁ := hP.restrictAvoid hxN haN hln1
  obtain ⟨x₂, e₂, m₂, v₂, b₂, c₂, r₂⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.argQ;
      Reg.argB ← Reg.tmp₂; Reg.argC ← #0 ] : Code .standard 32) x₁ y 3 ∧ y.mem = x₁.mem ∧
      y.regs Reg.passVar = G ∧ y.regs Reg.argB = c ∧ y.regs Reg.argC = 0 ∧
      ∀ i : Fin 32, i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x₁.regs i := by
    have hG₁ : x₁.regs Reg.argQ = G :=
      (r₁ Reg.argQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hG
    have hc₁ : x₁.regs Reg.tmp₂ = c :=
      (r₁ Reg.tmp₂ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hc
    have h0 : Fits w 0 := fits_zero w
    refine WP.exists_execWithin ?_
    wram_exec [hG₁, hc₁, h0]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
        wram_simp⟩
  have k₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
      i ≠ Reg.passWord → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD →
      x₂.regs i = z.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    (r₂ i h₃ h₆ h₇).trans (r₁ i hi h₁ h₂ h₄ h₅ h₆ h₈)
  have haddrL : Fits w (b + 5 + 3 * N + E) := haddr.of_le (by omega)
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteGateCode (L := ⟨b, N, E, n⟩) x₂
    ((k₂ Reg.base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hb)
    ((k₂ Reg.argN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hN)
    ((k₂ Reg.numE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hE) v₂ b₂ c₂ hGN (by omega) (by omega) h4 hw
    haddrL (by rw [m₂]; exact I₁) hP₁.gateRows_length hP₁.eqnRows_length
    (hP₁.fits_tt h4) hP₁.eqnRow_lt (hP₁.fits_out hw) (Fits.mono hP₁.gates_lt (by omega))
  dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
  refine ⟨y, (e₁.seq (e₂.seq ey)).mono (by omega), Iy, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_,
    fun c' hc' => ?_⟩
  · rw [ry i hi h₁ h₂ h₄ h₅ h₆ h₈, k₂ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
  · rw [my c' (by omega), m₂, f₁ c' hc']

open Reg in
/-- A member `m` fixed to its bias `mb`: the constant `kV1` into `Reg.tmp₂` and the literal of
`m` into `Reg.passVar`, `Reg.argB`, `Reg.argC`. -/
private def c3Fix (m mb : Fin 32) : Code .standard 32 :=
  ram[ tmp₂ ← kV1; passVar ← m; argB ← mb; argC ← kZ ]

private theorem exec_c3Fix {w V M B : ℕ} (m mb : Fin 32)
    (hmb : m = kF ∧ mb = kFB ∨ m = kS ∧ mb = kSB) (z : Data 32) (hv : z.regs kV1 = V)
    (hm : z.regs m = M) (hb : z.regs mb = B) (hz : z.regs kZ = 0) :
    ∃ y, ExecWithin w (c3Fix m mb) z y 4 ∧ y.mem = z.mem ∧ y.regs Reg.tmp₂ = V ∧
      y.regs Reg.passVar = M ∧ y.regs Reg.argB = B ∧ y.regs Reg.argC = 0 ∧
      ∀ i : Fin 32, i ≠ Reg.tmp₂ → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC →
        y.regs i = z.regs i := by
  rcases hmb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine WP.exists_execWithin ?_ <;>
    unfold c3Fix <;>
    wram_exec [hv, hm, hb, hz] <;>
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun i h₁ h₂ h₃ h₄ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
          exact absurd rfl h₃ | exact absurd rfl h₄ | wram_simp⟩

/-- The three outcomes of `pPartnersShareChildStep` for the gate `Reg.argQ`: the constant into
`Reg.tmp₂` and the literal of the fixed member into `Reg.passVar`, `Reg.argB`, `Reg.argC`. -/
private def c3Br1 : Code .standard 32 :=
  .seq (phiCode kFB kSB kV1) (.seq (c3Fix kF kFB) c3Tail)

private def c3Br2 : Code .standard 32 :=
  .seq (phiCode kFB kSB kV1) (.seq (c3Fix kS kSB) c3Tail)

open Reg in
private def c3Br3 : Code .standard 32 :=
  .seq (phiCode kFB kNS kV1) (.seq (ram[ tmp₂ ← kV1; passVar ← kF; kT1 ← #2; argB ← kS + kT1;
    kT2 ← kFB ^^^ kSB; argC ← kT2 ^^^ kO ]) c3Tail)

open Reg in
/-- The gate child `G = Reg.argC`: its row, the pair data, and the decision of
`pPartnersShareChildStep`. -/
private def c3Gate : Code .standard 32 :=
  .seq (ram[ passVar ← argC; argQ ← argC ]) (.seq gateRowLoadCode (.seq c3Prep
    (.seq (phiCode kFB kZ kV1) (.seq (phiCode kFB kO kV2) (.branch (.eq kV1 kV2) c3Br1
      (.seq (phiCode kZ kSB kV1) (.seq (phiCode kO kSB kV2)
        (.branch (.eq kV1 kV2) c3Br2 c3Br3))))))))

open Reg in
/-- The equation child `Reg.argC = N + e`: fix the first member to the literal of the second and
delete `e` (`restrictCode`, `deleteConstraintCode`). -/
private def c3Eqn : Code .standard 32 :=
  .seq (ram[ tmp₁ ← argC; dA ← #1; passVar ← pairFst >>> dA; dB ← pairSnd >>> dA; dC ← #2;
    argB ← dB + dC; dB ← pairFst &&& dA; dC ← pairSnd &&& dA; dB ← dB ^^^ dC;
    argC ← dB ^^^ dA ]) (.seq restrictCode deleteConstraintCode)

open Reg in
/-- A pair was found: the first child of `p` (`childrenCode`), then `pPartnersShareChildStep` at
that child, for a gate (`c3Gate`) or an equation (`c3Eqn`). -/
private def c3Found : Code .standard 32 :=
  .seq childrenCode (.seq (ram[ dC ← argN + numE ])
    (.branch (.eq argC dC) keepCode (.branch (.lt argC argN) c3Gate c3Eqn)))

/-- The scratch of the Case 3 decision at the state `z`, for the members `f`, `s` with biases
`fb`, `sb` and the gate `G` with row `r`: the memory of `z₀`, the constants, the members, their
biases and the negated second bias, the indicators of the arguments equal to the first member,
the truth table, the gate, and the registers from `14` on outside `pairInSystemChanged` as in
`x`. -/
private structure C3Scratch (z₀ x : Data 32) (f s G : ℕ) (fb sb : Bool) (r : GateRow)
    (z : Data 32) : Prop where
  mem : z.mem = z₀.mem
  zero : z.regs kZ = 0
  one : z.regs kO = 1
  fst : z.regs kF = f
  fstBias : z.regs kFB = fb.toNat
  snd : z.regs kS = s
  sndBias : z.regs kSB = sb.toNat
  negSndBias : z.regs kNS = (!sb).toNat
  leftIsFst : z.regs kLa = (decide (r.left = f + 2)).toNat
  rightIsFst : z.regs kRa = (decide (r.right = f + 2)).toNat
  tt : z.regs Reg.argD = r.tt
  gate : z.regs Reg.argQ = G
  frame : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → z.regs i = x.regs i

/-- The step `.partnersShareChild p` for the parameter `Reg.passVar`
(`exec_partnersShareChildCode`): the pair lookup of `p` (`pairLookupCode`) and, on a pair, the
first child of `p` (`childrenCode`); then `pPartnersShareChildStep` at that child, for a gate
(`c3Gate`) or an equation (`c3Eqn`). -/
def partnersShareChildCode : Code .standard 32 := pairLookupCode c3Found

/-- The time bound of `partnersShareChildCode` in the library's Word-RAM cost model, for `k` pair
records. -/
@[expose] def partnersShareChildTime (N E n k : ℕ) : ℕ :=
  8 * N * (12 * k + 32) + 61 * (N + E) + 102 * N + 28 * E + 14 * n + 20 * k + 320

/-- **The step `.partnersShareChild p` on the memory image.** With the base address `L.base`, the
name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows and a parameter
`p < L.N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, for the image of `P`
at the layout `L` with `CodeOK L.N L.E L.n P` and `k` pair records, `partnersShareChildCode` turns
the image of `P` into the image of `pApplyStep L.N L.E P (.partnersShareChild p)` within
`partnersShareChildTime L.N L.E L.n k` instructions, at every width `w ≥ max 4 (L.N + 2)` at which
`8 L.N + 1` and `L.pairAddr k 1` fit. It keeps `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`,
and every cell below `L.base` or from `L.pairAddr k 0` on. -/
theorem exec_partnersShareChildCode {w p : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = p) (hpN : p < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (h8 : Fits w (8 * L.N + 1))
    (haddr : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w partnersShareChildCode x y
        (partnersShareChildTime L.N L.E L.n P.pairs.length) ∧
      Stored L (pApplyStep L.N L.E P (.partnersShareChild p)) y.mem ∧
      y.regs Reg.base = L.base ∧ y.regs Reg.argN = L.N ∧ y.regs Reg.numE = L.E ∧
        y.regs Reg.numIn = L.n ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hgates : Fits w P.gates := Fits.mono hP.gates_lt (by omega)
  have heq := hP.fits_eqn hw
  have hfNE : Fits w (N + E) := haddr.of_le (by omega)
  -- the pair search
  obtain ⟨x₃, Q, hQ, hQle, hpfQ, m₃, b₃, q₃, -, r₃, hnone, hsome⟩ :=
    exec_pairLookupCode (b := b) (N := N) (E := E) (n := n) (k := P.pairs.length)
      c3Found x hb hN hE hn hv hpN rfl h4 h8 haddr hI hpar
  have K₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₃.regs i = x.regs i :=
    pairLookup_frame (by decide) r₃
  have hI₃ : Stored ⟨b, N, E, n⟩ P x₃.mem := by rw [m₃]; exact hI
  have hkeep : ∀ (y : Data 32), y.mem = x₃.mem →
      (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = x.regs i) →
      pApplyStep N E P (.partnersShareChild p) = P →
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.partnersShareChild p)) y.mem ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * P.pairs.length ≤ c) → y.mem c = x.mem c :=
    fun y my ky hpd => ⟨by rw [hpd, my]; exact hI₃,
      (ky Reg.base (by decide) (by decide)).trans hb,
      (ky Reg.argN (by decide) (by decide)).trans hN,
      (ky Reg.numE (by decide) (by decide)).trans hE,
      (ky Reg.numIn (by decide) (by decide)).trans hn, fun c _ => by rw [my, m₃]⟩
  by_cases hQ8 : Q < 8 * N
  swap
  · -- no pair
    have hpf : pFindPair N p P = none := by rw [hpfQ, ite_eq_right hQ8]
    have hpd : pApplyStep N E P (.partnersShareChild p) = P := by
      simp only [pApplyStep, pPartnersShareChild, hpf]
    exact ⟨x₃, (hnone hQ8).mono (by unfold partnersShareChildTime; omega),
      hkeep x₃ rfl (fun i hi hL => K₃ i hi hL) hpd⟩
  have hpf : pFindPair N p P = some (pairCand p Q) := by
    rw [hpfQ, ite_eq_left hQ8]
  obtain ⟨-, pf, ps, hfound⟩ := hsome hQ8
  obtain ⟨hfN, hsN⟩ := pairCand_lt hpN hQ8
  -- the first child of `p`
  obtain ⟨x₄, e₄, m₄, c₄, -, r₄⟩ := exec_childrenCode x₃
    ((K₃ Reg.base (by decide) (by decide)).trans hb)
    ((K₃ Reg.argN (by decide) (by decide)).trans hN)
    ((K₃ Reg.numE (by decide) (by decide)).trans hE)
    b₃ hpN hw (haddr.of_le (by omega)) hI₃
    hP.gateRows_length hP.eqnRows_length hgates heq
  have K₄ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₄.regs i = x.regs i :=
    fun i hi hL => (childrenCode_frame (by decide) r₄ i hi hL).trans (K₃ i hi hL)
  obtain ⟨x₅, e₅, m₅, d₅, r₅⟩ : ∃ y, ExecWithin w (ram[ dC ← Reg.argN + Reg.numE ] :
      Code .standard 32) x₄ y 1 ∧ y.mem = x₄.mem ∧ y.regs dC = N + E ∧
      ∀ i : Fin 32, i ≠ dC → y.regs i = x₄.regs i := by
    have hN' : x₄.regs Reg.argN = N := (K₄ Reg.argN (by decide) (by decide)).trans hN
    have hE' : x₄.regs Reg.numE = E := (K₄ Reg.numE (by decide) (by decide)).trans hE
    refine WP.exists_execWithin ?_
    wram_exec [hN', hE', hfNE]
    exact ⟨rfl, by wram_simp, fun i h₁ => by
      fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
  have K₅ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₅.regs i = x.regs i :=
    fun i hi hL => (r₅ i (fun h => by subst h; exact absurd hi (by decide))).trans (K₄ i hi hL)
  have hC₅ : x₅.regs Reg.argC =
      (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) :=
    (r₅ Reg.argC (by decide)).trans c₄
  have hpf₅ : x₅.regs Reg.pairFst = (pairCode (pairCand p Q)).1 :=
    (r₅ Reg.pairFst (by decide)).trans ((r₄ Reg.pairFst (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans pf)
  have hps₅ : x₅.regs Reg.pairSnd = (pairCode (pairCand p Q)).2 :=
    (r₅ Reg.pairSnd (by decide)).trans ((r₄ Reg.pairSnd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ps)
  have hN₅ : x₅.regs Reg.argN = N := (K₅ Reg.argN (by decide) (by decide)).trans hN
  have hI₅ : Stored ⟨b, N, E, n⟩ P x₅.mem := by rw [m₅, m₄]; exact hI₃
  have hpre : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq Reg.argC dC) keepCode
      (.branch (.lt Reg.argC Reg.argN) c3Gate c3Eqn)) x₅ y T →
      ExecWithin w partnersShareChildCode x y
        (8 * N * (12 * P.pairs.length + 32) + (N + E) * 61 + T + 70) := fun h =>
    (hfound (e₄.seq (e₅.seq h))).mono (by omega)
  rcases hLp : pGetChildren N E p P with _ | ⟨H, L⟩
  · -- no child
    rw [hLp] at hC₅
    simp only [List.map_nil, List.head?_nil, Option.getD_none] at hC₅
    have hc : (Cond.eq Reg.argC dC).Holds x₅ := by rw [Cond.holds_eq, hC₅, d₅]
    have ey := exec_keepCode (w := w) x₅
    have hpd : pApplyStep N E P (.partnersShareChild p) = P := by
      simp only [pApplyStep, pPartnersShareChild, hpf, hLp]
    exact ⟨x₅, (hpre (ExecWithin.branch_pos hc ey)).mono (by unfold partnersShareChildTime; omega),
      hkeep x₅ (by rw [m₅, m₄]) (fun i hi hL => K₅ i hi hL) hpd⟩
  have hmH : H ∈ pGetChildren N E p P := by rw [hLp]; simp
  have hlH := childCode_lt hmH
  rw [hLp] at hC₅
  simp only [List.map_cons, List.head?_cons, Option.getD_some] at hC₅
  have hc₁ : ¬ (Cond.eq Reg.argC dC).Holds x₅ := by rw [Cond.holds_eq, hC₅, d₅]; omega
  cases H with
  | inr e =>
    -- an equation child: fix the first member to the literal of the second, delete `e`
    have heE : e < E := by change N + e < N + E at hlH; omega
    have hc₂ : ¬ (Cond.lt Reg.argC Reg.argN).Holds x₅ := by
      rw [Cond.holds_lt, hC₅, hN₅]; change ¬ N + e < N; omega
    have hln : ((pairCand p Q).fstBias.toNat ^^^ (pairCand p Q).sndBias.toNat) ^^^ 1 =
        (!((pairCand p Q).fstBias ^^ (pairCand p Q).sndBias)).toNat := by
      rw [Bool.toNat_xor_toNat_xor_one]
      cases (pairCand p Q).fstBias <;> cases (pairCand p Q).sndBias <;> rfl
    obtain ⟨x₆, e₆, m₆, t₆, v₆, b₆, c₆, r₆⟩ : ∃ y, ExecWithin w (ram[ Reg.tmp₁ ← Reg.argC;
        dA ← #1; Reg.passVar ← Reg.pairFst >>> dA; dB ← Reg.pairSnd >>> dA; dC ← #2;
        Reg.argB ← dB + dC; dB ← Reg.pairFst &&& dA; dC ← Reg.pairSnd &&& dA;
        dB ← dB ^^^ dC; Reg.argC ← dB ^^^ dA ] : Code .standard 32) x₅ y 10 ∧
        y.mem = x₅.mem ∧ y.regs Reg.tmp₁ = N + e ∧ y.regs Reg.passVar = (pairCand p Q).fst ∧
        y.regs Reg.argB = (pairCand p Q).snd + 2 ∧
        y.regs Reg.argC = (!((pairCand p Q).fstBias ^^ (pairCand p Q).sndBias)).toNat ∧
        ∀ i : Fin 32, i ≠ Reg.tmp₁ → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ dA →
          i ≠ dB → i ≠ dC → y.regs i = x₅.regs i := by
      have hNw : Fits w (N + 2) := (fits_self w).of_le hw
      have hfe : Fits w (N + e) := hfNE.of_le (by omega)
      have h1 : Fits w 1 := hNw.of_le (by omega)
      have h2 : Fits w 2 := hNw.of_le (by omega)
      have hff : Fits w (pairCand p Q).fst := hNw.of_le (by omega)
      have hfs : Fits w (pairCand p Q).snd := hNw.of_le (by omega)
      have hfs2 : Fits w ((pairCand p Q).snd + 2) := hNw.of_le (by omega)
      have hfb : Fits w (pairCand p Q).fstBias.toNat := h1.of_le (Bool.toNat_le _)
      have hsb : Fits w (pairCand p Q).sndBias.toNat := h1.of_le (Bool.toNat_le _)
      have hx : Fits w ((pairCand p Q).fstBias.toNat ^^^ (pairCand p Q).sndBias.toNat) :=
        Nat.xor_lt_two_pow hfb hsb
      have hnx : Fits w (!((pairCand p Q).fstBias ^^ (pairCand p Q).sndBias)).toNat :=
        h1.of_le (Bool.toNat_le _)
      have hd₁ : (pairCode (pairCand p Q)).1 >>> 1 = (pairCand p Q).fst := by
        simp only [pairCode]; rw [← Nat.bit_val, Nat.bit_shiftRight_one]
      have hd₂ : (pairCode (pairCand p Q)).2 >>> 1 = (pairCand p Q).snd := by
        simp only [pairCode]; rw [← Nat.bit_val, Nat.bit_shiftRight_one]
      have hm₁ : (pairCode (pairCand p Q)).1 &&& 1 = (pairCand p Q).fstBias.toNat := by
        simp only [pairCode]; rw [← Nat.bit_val, Nat.and_one_is_mod, Nat.bit_mod_two]
      have hm₂ : (pairCode (pairCand p Q)).2 &&& 1 = (pairCand p Q).sndBias.toNat := by
        simp only [pairCode]; rw [← Nat.bit_val, Nat.and_one_is_mod, Nat.bit_mod_two]
      refine WP.exists_execWithin ?_
      wram_exec [hC₅, hpf₅, hps₅, hfe, h1, h2, hff, hfs, hfs2, hfb, hsb, hx, hnx, hd₁, hd₂, hm₁,
        hm₂, hln]
      exact ⟨rfl, by wram_simp; rfl, by wram_simp, by wram_simp, by wram_simp,
        fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
          fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
            exact absurd rfl h₃ | exact absurd rfl h₄ | exact absurd rfl h₅ |
            exact absurd rfl h₆ | exact absurd rfl h₇ | wram_simp⟩
    have K₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₆.regs i = x.regs i :=
      fun i hi hL => (r₆ i (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (fun h => by subst h; exact absurd hi (by decide))
        (fun h => by subst h; exact absurd hi (by decide))
        (fun h => by subst h; exact absurd hi (by decide))).trans (K₅ i hi hL)
    have hla : (pairCand p Q).snd + 2 < N + 2 := by omega
    have hln1 : (!((pairCand p Q).fstBias ^^ (pairCand p Q).sndBias)).toNat ≤ 1 :=
      Bool.toNat_le _
    have haddrL : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length) := haddr.of_le (by omega)
    obtain ⟨x₇, e₇, I₇, r₇, f₇⟩ := exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) x₆
      ((K₆ Reg.base (by decide) (by decide)).trans hb)
      ((K₆ Reg.argN (by decide) (by decide)).trans hN)
      ((K₆ Reg.numE (by decide) (by decide)).trans hE)
      ((K₆ Reg.numIn (by decide) (by decide)).trans hn) v₆ b₆ c₆ hfN hla hln1 h4 hw
      haddrL (by rw [m₆]; exact hI₅) hP
    dsimp only [Layout.pairAddr, Nat.add_zero] at e₇ I₇ f₇
    have K₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₇.regs i = x.regs i :=
      fun i hi hL => (restrictCode_frame (by decide) r₇ i hi hL).trans (K₆ i hi hL)
    have ht₇ : x₇.regs Reg.tmp₁ = N + e :=
      (r₇ Reg.tmp₁ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans t₆
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x₇
      ((K₇ Reg.base (by decide) (by decide)).trans hb)
      ((K₇ Reg.argN (by decide) (by decide)).trans hN)
      ((K₇ Reg.numE (by decide) (by decide)).trans hE) ht₇ (by dsimp only; omega) h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega)) I₇ (hP.restrictAvoid hfN hla hln1)
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    have hK : childOfCode N (N + e) = .inr e := childOfCode_childCode hmH
    rw [hK] at Iy
    have hpd : pApplyStep N E P (.partnersShareChild p) = pDeleteConstraint N
        (P.restrictAvoid N (pairCand p Q).fst ((pairCand p Q).snd + 2)
          (!((pairCand p Q).fstBias ^^ (pairCand p Q).sndBias)).toNat) (.inr e) := by
      simp only [pApplyStep, pPartnersShareChild, hpf, hLp, pPartnersShareChildStep]
    have Ky : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = x.regs i :=
      fun i hi hL => (deleteConstraintCode_frame (by decide) ry i hi hL).trans (K₇ i hi hL)
    refine ⟨y, (hpre (ExecWithin.branch_neg hc₁ (ExecWithin.branch_neg hc₂ (e₆.seq
      (e₇.seq ey))))).mono ?_, by rw [hpd]; exact Iy,
      (Ky Reg.base (by decide) (by decide)).trans hb,
      (Ky Reg.argN (by decide) (by decide)).trans hN,
      (Ky Reg.numE (by decide) (by decide)).trans hE,
      (Ky Reg.numIn (by decide) (by decide)).trans hn, fun c hc => ?_⟩
    · unfold partnersShareChildTime deleteConstraintTime pDeleteEqnTime; omega
    · rw [my c (by omega), f₇ c hc, m₆, m₅, m₄, m₃]
  | inl G =>
    -- a gate child: the decision of `pPartnersShareChildStep`
    have hGN : G < N := lt_of_child_inl hmH
    have hc₂ : (Cond.lt Reg.argC Reg.argN).Holds x₅ := by
      rw [Cond.holds_lt, hC₅, hN₅]; exact hGN
    obtain ⟨x₆, e₆, m₆, v₆, g₆, r₆⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.argC;
        Reg.argQ ← Reg.argC ] : Code .standard 32) x₅ y 2 ∧ y.mem = x₅.mem ∧
        y.regs Reg.passVar = G ∧ y.regs Reg.argQ = G ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → i ≠ Reg.argQ → y.regs i = x₅.regs i := by
      refine WP.exists_execWithin ?_
      wram_exec [hC₅]
      exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, fun i h₁ h₂ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
    have K₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₆.regs i = x.regs i :=
      fun i hi hL => (r₆ i (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₅ i hi hL)
    obtain ⟨r, hr⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
    have hrow : RowLt N r := hr ▸ hP.rowLt_getD G
    obtain ⟨x₇, e₇, m₇, t₇, l₇, r₇', -, k₇⟩ := exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) x₆
      ((K₆ Reg.base (by decide) (by decide)).trans hb) v₆ hGN h4 hw
      (haddr.of_le (by dsimp only [Layout.eqnAddr]; omega))
      (by rw [m₆]; exact hI₅) hP.gateRows_length hr hrow
    obtain ⟨f, hf⟩ : ∃ f, (pairCand p Q).fst = f := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, (pairCand p Q).snd = s := ⟨_, rfl⟩
    obtain ⟨fb, hfb⟩ : ∃ fb, (pairCand p Q).fstBias = fb := ⟨_, rfl⟩
    obtain ⟨sb, hsb⟩ : ∃ sb, (pairCand p Q).sndBias = sb := ⟨_, rfl⟩
    have hpc : pairCode (pairCand p Q) = (2 * f + fb.toNat, 2 * s + sb.toNat) := by
      subst hf hs hfb hsb; rfl
    have hfN' : f < N := hf ▸ hfN
    have hsN' : s < N := hs ▸ hsN
    obtain ⟨x₈, e₈, m₈, z₈, o₈, f₈, fb₈, s₈, sb₈, ns₈, la₈, ra₈, k₈⟩ := exec_c3Prep (N := N)
      (r := r) x₇
      ((k₇ Reg.pairFst (by decide) (by decide) (by decide) (by decide)).trans
        ((r₆ Reg.pairFst (by decide) (by decide)).trans (hpf₅.trans (congrArg Prod.fst hpc))))
      ((k₇ Reg.pairSnd (by decide) (by decide) (by decide) (by decide)).trans
        ((r₆ Reg.pairSnd (by decide) (by decide)).trans (hps₅.trans (congrArg Prod.snd hpc))))
      l₇ r₇' hfN' hsN' hw
    have hft : Fits w r.tt := Fits.mono (w := 4) hrow.1 h4
    -- the scratch of the decision, kept by every `phiCode` call into `kV1` or `kV2`
    have hS₈ : C3Scratch x₈ x f s G fb sb r x₈ := ⟨rfl, z₈, o₈, f₈, fb₈, s₈, sb₈, ns₈, la₈, ra₈,
      (k₈ Reg.argD (by decide)).trans t₇,
      (k₈ Reg.argQ (by decide)).trans ((k₇ Reg.argQ (by decide) (by decide) (by decide)
        (by decide)).trans g₆),
      fun i hi hL => (k₈ i hi).trans ((k₇ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₆ i hi hL))⟩
    -- the scratch survives a block that writes only the gate values, the temporaries and the
    -- four registers that `c3Tail` reads
    have hSc : ∀ z z' : Data 32, C3Scratch x₈ x f s G fb sb r z → z'.mem = z.mem →
        (∀ i : Fin 32, i ∉ [kTa, kT1, kT2, kV1, kV2, Reg.tmp₂, Reg.passVar, Reg.argB, Reg.argC] →
          z'.regs i = z.regs i) → C3Scratch x₈ x f s G fb sb r z' := by
      intro z z' hz hm hr
      obtain ⟨hm₀, hZ, hO, hF, hFB, hS, hSB, hNS, hLa, hRa, hD, hQ', hk⟩ := hz
      refine ⟨hm.trans hm₀, (hr kZ (by decide)).trans hZ, (hr kO (by decide)).trans hO,
        (hr kF (by decide)).trans hF, (hr kFB (by decide)).trans hFB,
        (hr kS (by decide)).trans hS, (hr kSB (by decide)).trans hSB,
        (hr kNS (by decide)).trans hNS, (hr kLa (by decide)).trans hLa,
        (hr kRa (by decide)).trans hRa, (hr Reg.argD (by decide)).trans hD,
        (hr Reg.argQ (by decide)).trans hQ',
        fun i hi hL => (hr i fun hmem => ?_).trans (hk i hi hL)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hi (by decide) | exact hL (by decide)
    have hphi : ∀ (z : Data 32) (A B : Bool) (a b o : Fin 32), C3Scratch x₈ x f s G fb sb r z →
        z.regs a = A.toNat → z.regs b = B.toNat → b ≠ kTa → b ≠ kT1 → b ≠ kT2 →
        (o = kV1 ∨ o = kV2) →
        ∃ z', ExecWithin w (phiCode a b o) z z' 9 ∧ C3Scratch x₈ x f s G fb sb r z' ∧
          z'.regs o = (rowPhi r f A B).toNat ∧
          ∀ i : Fin 32, i ≠ o → (i = kV1 ∨ i = kV2) → z'.regs i = z.regs i := by
      intro z A B a b o hz ha hb' hb₁ hb₂ hb₃ ho
      obtain ⟨z', e', m', v', r'⟩ := exec_phiCode (t := f) (r := r) (A := A) (B := B) a b o z ha
        hb' hz.tt hz.leftIsFst hz.rightIsFst hz.one hb₁ hb₂ hb₃ hft h4
      refine ⟨z', e', hSc z z' hz m' fun i hi => r' i ?_
          (ne_of_mem_of_not_mem (by decide) hi).symm (ne_of_mem_of_not_mem (by decide) hi).symm
          (ne_of_mem_of_not_mem (by decide) hi).symm,
        v', fun i h₁ h₂ => r' i h₁ (by rcases h₂ with rfl | rfl <;> decide)
          (by rcases h₂ with rfl | rfl <;> decide) (by rcases h₂ with rfl | rfl <;> decide)⟩
      rcases ho with rfl | rfl <;> exact (ne_of_mem_of_not_mem (by decide) hi).symm
    -- the common tail
    have htail : ∀ (z : Data 32) (xv la ln c : ℕ), C3Scratch x₈ x f s G fb sb r z →
        z.regs Reg.passVar = xv → z.regs Reg.argB = la → z.regs Reg.argC = ln →
        z.regs Reg.tmp₂ = c → xv < N → la < N + 2 → ln ≤ 1 → c ≤ 1 →
        ∃ y, ExecWithin w c3Tail z y (74 * N + 28 * E + 14 * n + 20 * P.pairs.length + 156) ∧
          Stored ⟨b, N, E, n⟩ ((P.restrictAvoid N xv la ln).deleteGate N G c 0) y.mem ∧
          y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
          y.regs Reg.numIn = n ∧
          ∀ c', (c' < b ∨ b + 5 + 3 * N + E + n + 2 * P.pairs.length ≤ c') →
            y.mem c' = x.mem c' := by
      intro z xv la ln c hz hx hla hln hc hxN haN hln1 hc1
      have hm := hz.mem
      have hQ' := hz.gate
      have hk := hz.frame
      obtain ⟨y, ey, Iy, ry, my⟩ := exec_c3Tail z
        ((hk Reg.base (by decide) (by decide)).trans hb)
        ((hk Reg.argN (by decide) (by decide)).trans hN)
        ((hk Reg.numE (by decide) (by decide)).trans hE)
        ((hk Reg.numIn (by decide) (by decide)).trans hn) hx hla hln hQ' hc hxN haN hln1 hGN hc1
        h4 hw (haddr.of_le (by omega)) (by rw [hm, m₈, m₇, m₆]; exact hI₅) hP
      refine ⟨y, ey, Iy, ?_, ?_, ?_, ?_, fun c' hc' => by
        rw [my c' hc', hm, m₈, m₇, m₆, m₅, m₄, m₃]⟩
      · exact (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans
          ((hk Reg.base (by decide) (by decide)).trans hb)
      · exact (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans
          ((hk Reg.argN (by decide) (by decide)).trans hN)
      · exact (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans
          ((hk Reg.numE (by decide) (by decide)).trans hE)
      · exact (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans
          ((hk Reg.numIn (by decide) (by decide)).trans hn)
    have hpre₁ : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.seq c3Prep
        (.seq (phiCode kFB kZ kV1) (.seq (phiCode kFB kO kV2) (.branch (.eq kV1 kV2) c3Br1
          (.seq (phiCode kZ kSB kV1) (.seq (phiCode kO kSB kV2)
            (.branch (.eq kV1 kV2) c3Br2 c3Br3))))))) x₇ y T →
        ExecWithin w partnersShareChildCode x y
          (8 * N * (12 * P.pairs.length + 32) + (N + E) * 61 + T + 90) := fun h =>
      (hpre (ExecWithin.branch_neg hc₁ (ExecWithin.branch_pos hc₂ (e₆.seq (e₇.seq h))))).mono
        (by omega)
    -- a member `m` fixed to its bias `mb` (`c3Br1` for the first member, `c3Br2` for the
    -- second): the value of the gate at both biases into `kV1`, the literal of the member, the
    -- tail
    have hfix : ∀ (z : Data 32) (m mb : Fin 32) (M : ℕ) (MB : Bool),
        (m = kF ∧ mb = kFB ∧ M = f ∧ MB = fb ∨ m = kS ∧ mb = kSB ∧ M = s ∧ MB = sb) →
        C3Scratch x₈ x f s G fb sb r z →
        ∃ y, ExecWithin w (.seq (phiCode kFB kSB kV1) (.seq (c3Fix m mb) c3Tail)) z y
            (74 * N + 28 * E + 14 * n + 20 * P.pairs.length + 169) ∧
          Stored ⟨b, N, E, n⟩
            ((P.restrictAvoid N M MB.toNat 0).deleteGate N G (rowPhi r f fb sb).toNat 0) y.mem ∧
          y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
          y.regs Reg.numIn = n ∧
          ∀ c', (c' < b ∨ b + 5 + 3 * N + E + n + 2 * P.pairs.length ≤ c') →
            y.mem c' = x.mem c' := by
      intro z m mb M MB hm hz
      obtain ⟨z₁, e₁, S₁, v₁, -⟩ := hphi z fb sb kFB kSB kV1 hz hz.fstBias hz.sndBias
        (by decide) (by decide) (by decide) (.inl rfl)
      obtain ⟨z₂, e₂, m₂, c₂, p₂, b₂, a₂, r₂⟩ := exec_c3Fix (w := w) m mb
        (hm.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)) z₁ v₁
        (by rcases hm with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩; exacts [S₁.fst, S₁.snd])
        (by rcases hm with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩; exacts [S₁.fstBias, S₁.sndBias])
        S₁.zero
      have S₂ := hSc z₁ z₂ S₁ m₂ fun i hi => r₂ i
        (ne_of_mem_of_not_mem (by decide) hi).symm (ne_of_mem_of_not_mem (by decide) hi).symm
        (ne_of_mem_of_not_mem (by decide) hi).symm (ne_of_mem_of_not_mem (by decide) hi).symm
      obtain ⟨y, ey, Iy, hy⟩ := htail z₂ M MB.toNat 0 (rowPhi r f fb sb).toNat S₂ p₂ b₂ a₂ c₂
        (by rcases hm with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩; exacts [hfN', hsN'])
        ((Bool.toNat_le _).trans_lt (by omega)) (by omega) (Bool.toNat_le _)
      exact ⟨y, (e₁.seq (e₂.seq ey)).mono (by omega), Iy, hy⟩
    -- the first two values
    obtain ⟨x₉, e₉, S₉, v₉, -⟩ := hphi x₈ fb false kFB kZ kV1 hS₈ fb₈ z₈ (by decide) (by decide)
      (by decide) (.inl rfl)
    obtain ⟨x₁₀, e₁₀, S₁₀, v₁₀, q₁₀⟩ := hphi x₉ fb true kFB kO kV2 S₉ S₉.fstBias S₉.one
      (by decide) (by decide) (by decide) (.inr rfl)
    rw [← q₁₀ kV1 (by decide) (.inl rfl)] at v₉
    have hpd₀ : pApplyStep N E P (.partnersShareChild p) =
        pPartnersShareChildStep N (pairCand p Q) P (.inl G) := by
      simp only [pApplyStep, pPartnersShareChild, hpf, hLp]
    by_cases hd₁ : rowPhi r f fb false = rowPhi r f fb true
    · -- the first member is fixed to its bias
      have hc₃ : (Cond.eq kV1 kV2).Holds x₁₀ := by rw [Cond.holds_eq, v₉, v₁₀, hd₁]
      obtain ⟨y, ey, Iy, hy⟩ := hfix x₁₀ kF kFB f fb (.inl ⟨rfl, rfl, rfl, rfl⟩) S₁₀
      have hpd : pApplyStep N E P (.partnersShareChild p) =
          (P.restrictAvoid N f fb.toNat 0).deleteGate N G (rowPhi r f fb sb).toNat 0 := by
        rw [hpd₀]
        simp only [pPartnersShareChildStep, hr, hf, hfb, hsb, hd₁, eq_self, ↓reduceIte]
      refine ⟨y, (hpre₁ (e₈.seq (e₉.seq (e₁₀.seq (ExecWithin.branch_pos hc₃ ey))))).mono ?_,
        by rw [hpd]; exact Iy, hy⟩
      unfold partnersShareChildTime; omega
    · have hc₃ : ¬ (Cond.eq kV1 kV2).Holds x₁₀ := by
        rw [Cond.holds_eq, v₉, v₁₀]; exact fun h => hd₁ (Bool.toNat_inj.1 h)
      obtain ⟨x₁₁, e₁₁, S₁₁, v₁₁, -⟩ := hphi x₁₀ false sb kZ kSB kV1 S₁₀ S₁₀.zero S₁₀.sndBias
        (by decide) (by decide) (by decide) (.inl rfl)
      obtain ⟨x₁₂, e₁₂, S₁₂, v₁₂, q₁₂⟩ := hphi x₁₁ true sb kO kSB kV2 S₁₁ S₁₁.one S₁₁.sndBias
        (by decide) (by decide) (by decide) (.inr rfl)
      rw [← q₁₂ kV1 (by decide) (.inl rfl)] at v₁₁
      by_cases hd₂ : rowPhi r f false sb = rowPhi r f true sb
      · -- the second member is fixed to its bias
        have hc₄ : (Cond.eq kV1 kV2).Holds x₁₂ := by rw [Cond.holds_eq, v₁₁, v₁₂, hd₂]
        obtain ⟨y, ey, Iy, hy⟩ := hfix x₁₂ kS kSB s sb (.inr ⟨rfl, rfl, rfl, rfl⟩) S₁₂
        have hpd : pApplyStep N E P (.partnersShareChild p) =
            (P.restrictAvoid N s sb.toNat 0).deleteGate N G (rowPhi r f fb sb).toNat 0 := by
          rw [hpd₀]
          simp only [pPartnersShareChildStep, hr, hf, hfb, hs, hsb, hd₁, hd₂, eq_self,
            ↓reduceIte]
        refine ⟨y, (hpre₁ (e₈.seq (e₉.seq (e₁₀.seq (ExecWithin.branch_neg hc₃ (e₁₁.seq
          (e₁₂.seq (ExecWithin.branch_pos hc₄ ey)))))))).mono ?_, by rw [hpd]; exact Iy, hy⟩
        unfold partnersShareChildTime; omega
      · -- the first member is rerouted to the second
        have hc₄ : ¬ (Cond.eq kV1 kV2).Holds x₁₂ := by
          rw [Cond.holds_eq, v₁₁, v₁₂]; exact fun h => hd₂ (Bool.toNat_inj.1 h)
        obtain ⟨x₁₃, e₁₃, S₁₃, v₁₃, -⟩ := hphi x₁₂ fb (!sb) kFB kNS kV1 S₁₂ S₁₂.fstBias
          S₁₂.negSndBias (by decide) (by decide) (by decide) (.inl rfl)
        obtain ⟨x₁₄, e₁₄, m₁₄, c₁₄, p₁₄, b₁₄, a₁₄, r₁₄⟩ : ∃ y, ExecWithin w (ram[
            Reg.tmp₂ ← kV1; Reg.passVar ← kF; kT1 ← #2; Reg.argB ← kS + kT1;
            kT2 ← kFB ^^^ kSB; Reg.argC ← kT2 ^^^ kO ] : Code .standard 32) x₁₃ y 6 ∧
            y.mem = x₁₃.mem ∧ y.regs Reg.tmp₂ = (rowPhi r f fb (!sb)).toNat ∧
            y.regs Reg.passVar = f ∧ y.regs Reg.argB = s + 2 ∧
            y.regs Reg.argC = (!(fb ^^ sb)).toNat ∧
            ∀ i : Fin 32, i ≠ Reg.tmp₂ → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC →
              i ≠ kT1 → i ≠ kT2 → y.regs i = x₁₃.regs i := by
          have hF := S₁₃.fst
          have hFB := S₁₃.fstBias
          have hS := S₁₃.snd
          have hSB := S₁₃.sndBias
          have hO := S₁₃.one
          have hNw : Fits w (N + 2) := (fits_self w).of_le hw
          have h1 : Fits w 1 := hNw.of_le (by omega)
          have h2 : Fits w 2 := hNw.of_le (by omega)
          have hs2 : Fits w (s + 2) := hNw.of_le (by omega)
          have hx : Fits w (fb.toNat ^^^ sb.toNat) :=
            Nat.xor_lt_two_pow (h1.of_le (Bool.toNat_le _)) (h1.of_le (Bool.toNat_le _))
          have hnx : Fits w (!(fb ^^ sb)).toNat := h1.of_le (Bool.toNat_le _)
          have hln : (fb.toNat ^^^ sb.toNat) ^^^ 1 = (!(fb ^^ sb)).toNat := by
            rw [Bool.toNat_xor_toNat_xor_one]; cases fb <;> cases sb <;> rfl
          refine WP.exists_execWithin ?_
          wram_exec [v₁₃, hF, hFB, hS, hSB, hO, h2, hs2, hx, hnx, hln]
          exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
            fun i h₁ h₂ h₃ h₄ h₅ h₆ => by
              fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
                exact absurd rfl h₃ | exact absurd rfl h₄ | exact absurd rfl h₅ |
                exact absurd rfl h₆ | wram_simp⟩
        have S₁₄ := hSc x₁₃ x₁₄ S₁₃ m₁₄ fun i hi => r₁₄ i
          (ne_of_mem_of_not_mem (by decide) hi).symm (ne_of_mem_of_not_mem (by decide) hi).symm
          (ne_of_mem_of_not_mem (by decide) hi).symm (ne_of_mem_of_not_mem (by decide) hi).symm
          (ne_of_mem_of_not_mem (by decide) hi).symm (ne_of_mem_of_not_mem (by decide) hi).symm
        obtain ⟨y, ey, Iy, hy⟩ := htail x₁₄ f (s + 2) (!(fb ^^ sb)).toNat
          (rowPhi r f fb (!sb)).toNat S₁₄ p₁₄ b₁₄ a₁₄ c₁₄ hfN' (by omega) (Bool.toNat_le _)
          (Bool.toNat_le _)
        have hpd : pApplyStep N E P (.partnersShareChild p) =
            (P.restrictAvoid N f (s + 2) (!(fb ^^ sb)).toNat).deleteGate N G
              (rowPhi r f fb (!sb)).toNat 0 := by
          rw [hpd₀]
          simp only [pPartnersShareChildStep, hr, hf, hfb, hs, hsb, hd₁, hd₂, ↓reduceIte]
        refine ⟨y, (hpre₁ (e₈.seq (e₉.seq (e₁₀.seq (ExecWithin.branch_neg hc₃ (e₁₁.seq
          (e₁₂.seq (ExecWithin.branch_neg hc₄ (e₁₃.seq (e₁₄.seq ey)))))))))).mono ?_,
          by rw [hpd]; exact Iy, hy⟩
        unfold partnersShareChildTime; omega

end Cslib.Algorithms.WordRAM.Refuter4n
