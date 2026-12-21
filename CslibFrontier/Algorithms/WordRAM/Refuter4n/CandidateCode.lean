/-
Copyright (c) 2026 Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.InputLayout
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCandidates
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Word-RAM code for one candidate of the packed `4n - 9d` refuter

The final search of the refuter of issue `#4322` (Milestone 4) tries `2 ^ d` candidate points.
`candidateCode` is one fixed standard-basis Word-RAM program (uniform across all `n` and `d`) for
one of them: from the family of the terminal state in six registers (`FamilyWords`), the dimension
`d` in `SReg.dim`, `2 ^ d` in `SReg.limit`, and the index of the candidate in `SReg.index`, it
computes the packed point and the value of the input circuit at that point. Its execution theorem
`exec_candidateCode` is stated in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`:
every instruction is charged). The evaluator of the hard function is not called here, and no
running time is claimed for the refuter as a whole.

**Registers.** The code runs on `48` registers. The step programs of the refuter use the first
`32`; the registers `SReg` from `32` on hold the family and the state of the search, so a call of
a step program in the first `32` registers keeps them. Four of the first `32` keep the sizes of
the memory image (`SReg.numIn`, `SReg.argN`, `SReg.base`, `SReg.numE`, the registers `Reg.numIn`,
`Reg.argN`, `Reg.base`, `Reg.numE` of the step programs).

**The point.** The assignment word of the index is `FamilyWords.assign`: one scan of the `N`
names for the free parameters (`freeScan`), then at most two pins, each one parity of `N + 1`
bits (`pinWord`). The point word is `pCandidateWord`: one parity per row of the parameter map.
No value of an auxiliary variable is computed, and no memory cell is written.

**The circuit.** The circuit is evaluated on one word of wire values: bit `t` is the value of the
wire number `t` (`Wire.toNat`, inputs first), so the point word is the start and line `j` sets
bit `n + j`. A line is read from its three input words; its value is a bit of its truth table,
or its constant. The word has `n + C.size` bits, which fit at the admitted widths
(`FitsWidth`). No memory cell is written.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.SReg.Kept`: the registers a routine of the search keeps
  unless it names them. The registers of the search from `32` on (`SReg.free` to `SReg.dim`) and
  the four registers of the image (`SReg.numIn`, `SReg.argN`, `SReg.base`, `SReg.numE`) are the
  abbreviations of the namespace `SReg`.
* `Cslib.Algorithms.WordRAM.Refuter4n.candidateCode`: the program of one candidate.
* `Cslib.Algorithms.WordRAM.Refuter4n.pointTime`, `circuitEvalTime`: its instruction bounds.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_candidateCode`: `candidateCode` leaves the point
  word and the value of the circuit, within `pointTime N n + circuitEvalTime C.size`
  instructions, and keeps the memory and the registers of the search.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-! ### Registers -/

namespace SReg

/-- The number of parameter rows (`Reg.numIn`). -/
abbrev numIn : Fin 48 := 18
/-- The name bound (`Reg.argN`). -/
abbrev argN : Fin 48 := 27
/-- The base address of the image (`Reg.base`). -/
abbrev base : Fin 48 := 28
/-- The number of equation words (`Reg.numE`). -/
abbrev numE : Fin 48 := 29
/-- The mask of the free parameters. -/
abbrev free : Fin 48 := 32
/-- The bias mask. -/
abbrev fixed : Fin 48 := 33
/-- The mask of the first pin. -/
abbrev pin₁ : Fin 48 := 34
/-- The row of the first pin. -/
abbrev row₁ : Fin 48 := 35
/-- The mask of the second pin. -/
abbrev pin₂ : Fin 48 := 36
/-- The row of the second pin. -/
abbrev row₂ : Fin 48 := 37
/-- The index of the candidate. -/
abbrev index : Fin 48 := 39
/-- The number `2 ^ d` of candidates. -/
abbrev limit : Fin 48 := 40
/-- The point word of the candidate. -/
abbrev point : Fin 48 := 43
/-- The value of the circuit at the candidate. -/
abbrev value : Fin 48 := 44
/-- The target dimension `d`. -/
abbrev dim : Fin 48 := 46

end SReg

/-! ### Parity -/

/-- The word whose parity is taken (consumed). -/
private abbrev pX : Fin 48 := 0
/-- The index of the parity loop. -/
private abbrev pK : Fin 48 := 1
/-- The number of bits. -/
private abbrev pLim : Fin 48 := 2
/-- The accumulator and the result. -/
private abbrev pA : Fin 48 := 3
/-- The constant `1`. -/
private abbrev pOne : Fin 48 := 4

/-- The parity of the low `pLim` bits of `pX`, into `pA` (`exec_parityCode`). -/
private def parityCode : Code .standard 48 :=
  .seq (ram[ pA ← #0; pK ← #0 ])
    (.seq (.loop (.lt pK pLim) (ram[ pA ← pA ^^^ pX; pX ← pX >>> pOne; pK ← pK + pOne ]))
      (ram[ pA ← pA &&& pOne ]))

/-! ### The free parameters -/

/-- The name scanned. -/
private abbrev fX : Fin 48 := 5
/-- The word of the free parameters so far. -/
private abbrev fW : Fin 48 := 6
/-- The index bits not read yet. -/
private abbrev fY : Fin 48 := 7
/-- Whether the name is a free parameter. -/
private abbrev fH : Fin 48 := 8
/-- A scratch register. -/
private abbrev fT : Fin 48 := 9
/-- The constant `d - 1`. -/
private abbrev fDm1 : Fin 48 := 10
/-- The constant `2 ^ d - 1`. -/
private abbrev fMask : Fin 48 := 11

/-- `freeStep` with shifts and bitwise operations, as `freeBody` computes it. -/
private theorem freeStep_words {d Y : ℕ} (F W x : ℕ) (hY : Y < 2 ^ d) :
    freeStep d F (W, Y) x =
      (W ||| ((Y >>> (d - 1)) &&& ((F >>> x) &&& 1)) <<< x,
        (Y <<< ((F >>> x) &&& 1)) &&& (2 ^ d - 1)) := by
  rw [Nat.shiftRight_and_one, freeStep, Nat.and_two_pow_sub_one_eq_mod]
  cases F.testBit x
  · simp [Nat.mod_eq_of_lt hY]
  · simp only [↓reduceIte, Bool.toNat_true, Nat.shiftRight_and_one, Nat.shiftLeft_eq, pow_one,
      Nat.mul_comm Y 2]
    cases Y.testBit (d - 1) <;> simp

open SReg in
/-- One name of the scan of the free parameters (`freeStep_words`). -/
private def freeBody : Code .standard 48 := ram[
  fH ← free >>> fX; fH ← fH &&& pOne; fT ← fY >>> fDm1; fT ← fT &&& fH; fT ← fT <<< fX;
  fW ← fW ||| fT; fY ← fY <<< fH; fY ← fY &&& fMask; fX ← fX + pOne ]

/-- The scan of the free parameters: `freeBody` for each name below `SReg.argN`
(`exec_freeLoop`). -/
private def freeLoop : Code .standard 48 := .loop (.lt fX SReg.argN) freeBody

/-- **The scan of the free parameters.** With the mask `F` in `SReg.free`, the bound `N` in
`SReg.argN`, the constants `1`, `d - 1` and `2 ^ d - 1`, and an index `i < 2 ^ d` in `fY`, the
scan `freeLoop` leaves `freeScan N d F i` in `fW` within `11 N + 2` instructions. -/
private theorem exec_freeLoop {w N d F i : ℕ} (x : Data 48) (hN : x.regs SReg.argN = N)
    (hF : x.regs SReg.free = F) (h1 : x.regs pOne = 1) (hd : x.regs fDm1 = d - 1)
    (hm : x.regs fMask = 2 ^ d - 1) (hx : x.regs fX = 0) (hW : x.regs fW = 0)
    (hY : x.regs fY = i) (hi : i < 2 ^ d) (hdw : d < w) (hw : N + 2 ≤ w) (hFw : Fits w F) :
    ∃ y, ExecWithin w freeLoop x y (N * 11 + 2) ∧
      y.regs fW = freeScan N d F i ∧ freeScan N d F i < 2 ^ N := by
  wram_loop_count
    (fun k z => z.regs fW = ((List.range k).foldl (freeStep d F) (0, i)).1 ∧
      z.regs fY = ((List.range k).foldl (freeStep d F) (0, i)).2 ∧
      ((List.range k).foldl (freeStep d F) (0, i)).1 < 2 ^ N ∧
      ((List.range k).foldl (freeStep d F) (0, i)).2 < 2 ^ d) limit N cost 9 [hx, hW, hY]
  · exact ⟨rfl, rfl, Nat.two_pow_pos N, hi⟩
  · intro k hlt v m hk ⟨hWz, hYz, hWlt, hYlt⟩
    rcases hs : (List.range k).foldl (freeStep d F) (0, i) with ⟨W, Y⟩
    simp only [hs] at hWz hYz hWlt hYlt
    have hTlt : ((Y >>> (d - 1)) &&& ((F >>> k) &&& 1)) <<< k < 2 ^ N := Nat.shiftLeft_eq .. ▸
      ((Nat.mul_le_mul_right _ (Nat.and_le_right.trans Nat.and_le_right)).trans
        (Nat.one_mul _).le).trans_lt (Nat.pow_lt_pow_right (by decide) hlt)
    have hW'lt : W ||| ((Y >>> (d - 1)) &&& ((F >>> k) &&& 1)) <<< k < 2 ^ N :=
      Nat.or_lt_two_pow hWlt hTlt
    have f₇ : Fits w (Y <<< ((F >>> k) &&& 1)) := Nat.shiftLeft_eq .. ▸
      (Nat.mul_le_mul_left Y (Nat.pow_le_pow_right (by decide) (Nat.and_le_right : _ ≤ 1))).trans_lt
        ((Nat.mul_lt_mul_of_pos_right hYlt (by decide)).trans_le
          (Nat.pow_succ _ _ ▸ Nat.pow_le_pow_right (by decide) (by omega)))
    wram_exec * [freeBody, hF, h1, hd, hm, hk, hWz, hYz]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hs,
      freeStep_words F W k hYlt]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, hW'lt,
      Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos d) one_pos)⟩
  · intro _ _ _ ⟨hWz, _, hWlt, _⟩
    exact ⟨by omega, hWz, hWlt⟩

/-! ### The assignment word -/

/-- The word at which rows are evaluated, with bit `N` set. -/
private abbrev fS : Fin 48 := 12
/-- The base word. -/
private abbrev fV : Fin 48 := 13
/-- A scratch register. -/
private abbrev fU : Fin 48 := 17

/-- A parameter row of the point loop. -/
private abbrev gR : Fin 48 := 16

/-- The parity of a row masked with the word in `fS`, into `pA` (`exec_rowParityCode`): a pin and
a row of the point word. -/
private def rowParityCode (row : Fin 48) : Code .standard 48 :=
  .seq (ram[ pX ← row &&& fS ]) parityCode

/-- **A masked row.** With the word `S` in `fS`, a row `r` in `row` (a pin row or `gR`), `N + 1`
in `pLim` and `1` in `pOne`, `rowParityCode row` leaves `parityWord (N + 1) (r &&& S)` in `pA`
within `5 N + 11` instructions. -/
private theorem exec_rowParityCode {w N S r : ℕ} {row : Fin 48}
    (x : Data 48) (hS : x.regs fS = S) (hr : x.regs row = r) (hK : x.regs pLim = N + 1)
    (h1 : x.regs pOne = 1) (hw : N + 2 ≤ w) (hfS : Fits w S) :
    ∃ y, ExecWithin w (rowParityCode row) x y (5 * N + 11) ∧
      y.regs pA = parityWord (N + 1) (r &&& S) := by
  have f₀ : Fits w (r &&& S) := Nat.and_le_right.trans_lt hfS
  wram_exec * [rowParityCode, parityCode, hS, hr]
  wram_loop_count
    (fun k z => z.regs pA = (List.range k).foldl (fun a j => a ^^^ ((r &&& S) >>> j)) 0 ∧
      z.regs pX = (r &&& S) >>> k ∧ z.regs pA < 2 ^ w) limit (N + 1) cost 3 [hK]
  · exact ⟨rfl, rfl, Nat.two_pow_pos w⟩
  · intro k hk v m hidx ⟨hA, hx, hAlt⟩
    have f₁ := Nat.xor_lt_two_pow (hA ▸ hAlt) ((Nat.shiftRight_le _ k).trans_lt f₀)
    wram_exec * [hidx, hA, hx, h1]
    exact ⟨by wram_simp,
      by wram_simp [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil],
      by wram_simp [← Nat.shiftRight_add], by wram_simp [f₁]⟩
  · intro v m hidx ⟨hA, _, hAlt⟩
    wram_exec * [hidx, hA, h1]
    wram_simp [parityWord]

/-- One pin: the name of the mask `pin` in `fH` is set to the parity of `row &&& fS`. -/
private def pinCode (pin row : Fin 48) : Code .standard 48 :=
  .seq (rowParityCode row) (ram[ fT ← pA * pin; fU ← fH &&& pin; fH ← fH ^^^ fU; fH ← fH ||| fT ])

/-- **One pin.** With the word `S` in `fS`, the word `V` in `fH`, the mask `m` and the row `r` of
the pin, `N + 1` in `pLim` and `1` in `pOne`, `pinCode` leaves
`andNot V m ||| parityWord (N + 1) (r &&& S) * m` in `fH` within `5 N + 15` instructions. -/
private theorem exec_pinCode {w N S V m r : ℕ} {pin row : Fin 48}
    (hreg : (pin = SReg.pin₁ ∧ row = SReg.row₁) ∨ (pin = SReg.pin₂ ∧ row = SReg.row₂))
    (x : Data 48) (hS : x.regs fS = S) (hV : x.regs fH = V) (hm : x.regs pin = m)
    (hr : x.regs row = r) (hK : x.regs pLim = N + 1) (h1 : x.regs pOne = 1)
    (hw : N + 2 ≤ w) (hfS : Fits w S) (hfV : Fits w V) (hfm : Fits w m) :
    ∃ y, ExecWithin w (pinCode pin row) x y (5 * N + 15) ∧
      y.regs fH = andNot V m ||| parityWord (N + 1) (r &&& S) * m := by
  have g₁ : Fits w (parityWord (N + 1) (r &&& S) * m) :=
    ((Nat.mul_le_mul_right _ (parityWord_le _ _)).trans (Nat.one_mul _).le).trans_lt hfm
  rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine WP.exists_execWithin ?_
    unfold pinCode
    wram_call (exec_rowParityCode (N := N) (S := S) (r := r)) with y₂ hA₂
    wram_exec * [hA₂]
    wram_simp [andNot]

private theorem pinWord_lt {N base V pin row : ℕ} (hV : V < 2 ^ N) (hp : pin < 2 ^ N) :
    pinWord N base V pin row < 2 ^ N :=
  Nat.or_lt_two_pow (andNot_lt pin hV) (Nat.lt_of_le_of_lt
    ((Nat.mul_le_mul_right _ (parityWord_le _ _)).trans (Nat.one_mul _).le) hp)

open SReg in
/-- The constants of a candidate, and the start of the scan of the free parameters. -/
private def candInit : Code .standard 48 := ram[
  pOne ← #1; fDm1 ← dim - pOne; fMask ← limit - pOne; pLim ← argN + pOne; fX ← #0; fW ← #0;
  fY ← index ]

open SReg in
/-- The base word, and the word at which the pins are evaluated. -/
private def candMid : Code .standard 48 := ram[
  fV ← fixed ||| fW; fS ← pOne <<< argN; fS ← fV ||| fS; fH ← fV ]

/-- The assignment word of the candidate `SReg.index`, into `fH` (`exec_assignCode`). -/
private def assignCode : Code .standard 48 :=
  .seq candInit (.seq freeLoop
    (.seq candMid (.seq (pinCode SReg.pin₂ SReg.row₂) (pinCode SReg.pin₁ SReg.row₁))))

/-- **The assignment word.** With the family `W` in its six registers, the name bound `N` in
`SReg.argN`, the dimension `d` in `SReg.dim`, `2 ^ d` in `SReg.limit`, and an index `i < 2 ^ d` in
`SReg.index`, `assignCode` leaves `W.assign N d i` in `fH` within `21 N + 43` instructions, and
`1` and `N + 1` in `pOne` and `pLim`. -/
private theorem exec_assignCode (d : ℕ) {w N i : ℕ} {W : FamilyWords} (x : Data 48)
    (hN : x.regs SReg.argN = N) (hfree : x.regs SReg.free = W.free)
    (hfixed : x.regs SReg.fixed = W.fixed) (hp₁ : x.regs SReg.pin₁ = W.pin₁)
    (hr₁ : x.regs SReg.row₁ = W.row₁) (hp₂ : x.regs SReg.pin₂ = W.pin₂)
    (hr₂ : x.regs SReg.row₂ = W.row₂) (hidx : x.regs SReg.index = i)
    (hdim : x.regs SReg.dim = d) (hlim : x.regs SReg.limit = 2 ^ d) (hi : i < 2 ^ d)
    (hdw : d < w) (hw : N + 2 ≤ w) (lfree : W.free < 2 ^ N) (lfixed : W.fixed < 2 ^ N)
    (lp₁ : W.pin₁ < 2 ^ N) (lp₂ : W.pin₂ < 2 ^ N) :
    ∃ y, ExecWithin w assignCode x y (21 * N + 43) ∧
      y.regs fH = W.assign N d i ∧ W.assign N d i < 2 ^ N ∧ y.regs pOne = 1 ∧
      y.regs pLim = N + 1 := by
  have hNw : (2 : ℕ) ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  wram_exec * [assignCode, candInit, hN, hidx, hdim, hlim]
  wram_call exec_freeLoop with y₂ ⟨W₂, hWlt⟩
  have hbase : W.base N d i < 2 ^ N := Nat.or_lt_two_pow lfixed hWlt
  have hbaseS : Fits w (W.base N d i ||| 2 ^ N) := by fits
  wram_exec * [candMid, W₂, Nat.one_shiftLeft]
  wram_call (exec_pinCode (.inr ⟨rfl, rfl⟩)) [hbaseS] with y₄ H₄
  have hV₄ := pinWord_lt (base := W.base N d i) (row := W.row₂) hbase lp₂
  wram_call (exec_pinCode (.inl ⟨rfl, rfl⟩))
    [H₄, hbaseS, show Fits w _ from hV₄.trans_le hNw] with y₅ H₅
  exact ⟨by omega, H₅, pinWord_lt hV₄ lp₁, by regs_frame, by regs_frame⟩

/-! ### The point word -/

/-- The row index of the point loop. -/
private abbrev gI : Fin 48 := 14
/-- The address of a parameter row. -/
private abbrev gAd : Fin 48 := 15

open SReg in
/-- The word at which the parameter rows are evaluated, the address of the first row, and the
empty point word. -/
private def pointInit : Code .standard 48 := ram[
  fS ← pOne <<< argN; fS ← fH ||| fS; gAd ← argN + argN; gAd ← gAd + argN; fT ← #5;
  gAd ← gAd + fT; gAd ← base + gAd; gAd ← gAd + numE; gI ← #0; point ← #0 ]

open SReg in
/-- One row of the parameter map: its value at the assignment word, into bit `gI` of the point
word. -/
private def pointBody : Code .standard 48 :=
  .seq (ram[ gR ← *gAd ])
    (.seq (rowParityCode gR) (ram[ pA ← pA <<< gI; point ← point + pA; gAd ← gAd + pOne;
      gI ← gI + pOne ]))

/-- The point word of the assignment word in `fH`, into `SReg.point` (`exec_pointCode`). -/
private def pointCode : Code .standard 48 :=
  .seq pointInit (.loop (.lt gI SReg.numIn) pointBody)

attribute [local wram_arith] workEnd nameBound Layout.top Layout.pairAddr Layout.phiAddr
  Layout.eqnAddr

/-- **The point word.** With an assignment word `A < 2 ^ L.N` in `fH`, on the image of `P`,
`pointCode` leaves `pCandidateWord L.N P A` in `SReg.point` within `L.n (5 L.N + 18) + 12`
instructions. -/
private theorem exec_pointCode {w A : ℕ} {L : Layout} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = L.base) (hN : x.regs SReg.argN = L.N) (hE : x.regs SReg.numE = L.E)
    (hn : x.regs SReg.numIn = L.n) (hA : x.regs fH = A) (h1 : x.regs pOne = 1)
    (hK : x.regs pLim = L.N + 1) (hw : L.N + 2 ≤ w) (hnN : L.n ≤ L.N) (hAN : A < 2 ^ L.N)
    (haddr : Fits w (L.phiAddr L.n)) (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w pointCode x y (L.n * (5 * L.N + 18) + 12) ∧
      y.regs SReg.point = pCandidateWord L.N P A := by
  have hSlt : Fits w (A ||| 2 ^ L.N) := by fits
  let val (k : ℕ) : Bool := rowEval L.N (P.phiRows.getD k 0) A.testBit
  wram_exec * [pointCode, pointInit, hb, hN, hE, hA, h1]
  wram_loop_count
    (fun k z => z.mem = x.mem ∧ z.regs SReg.point = ∑ i ∈ Finset.range k, (val i).toNat * 2 ^ i ∧
      z.regs gAd = L.base + (L.N + L.N + L.N + 5) + L.E + k) limit L.n cost (5 * L.N + 16) [hn]
  · rfl
  · rintro k hk v m hidx ⟨rfl, hp, ha⟩
    have hrow : x.mem (L.base + (L.N + L.N + L.N + 5) + L.E + k) = P.phiRows.getD k 0 :=
      (congrArg x.mem (by wram_omega)).trans (hI.phiRow (hP.phiRows_length ▸ hk))
    wram_exec * [pointBody, ha, hrow]
    wram_call (exec_rowParityCode (S := A ||| 2 ^ L.N)) [Nat.one_shiftLeft, hK, h1, hSlt]
      with z₁ hA'
    rw [parityWord_row] at hA'
    have hsum : Fits w ((∑ i ∈ Finset.range k, (val i).toNat * 2 ^ i) + (val k).toNat * 2 ^ k) :=
      (Finset.sum_range_succ (fun i => (val i).toNat * 2 ^ i) k ▸
        (Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_left (Nat.zero_le _) (Bool.toNat_le _)).trans_lt
          (Nat.geomSum_lt le_rfl fun _ hi => Finset.mem_range.1 hi)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    wram_exec * [hA', hidx, hp, ha, h1, Nat.shiftLeft_eq]
    exact ⟨by wram_simp, by mem_frame, by wram_simp [Finset.sum_range_succ, val],
      by
        wram_simp
        omega⟩
  · rintro _ _ _ ⟨_, hp, _⟩
    exact ⟨by simp only [Nat.add_assoc, Nat.reduceAdd]; omega,
      by rw [hp, pCandidateWord, hP.phiRows_length]⟩

/-! ### The circuit on a word of wire values

The circuit is evaluated on one word: bit `t` is the value of the wire number `t`, inputs first
(`Wire.toNat`), so the point word is the start, and line `j` sets bit `n + j`. -/

/-- The value of the line `t` on the word `X` of wire values: bit `2 a + b` of the truth table for
the values `a`, `b` of its operands, or the constant of a constant line (tag `16 + c`). -/
private def lineBit (X : ℕ) (t : LineWords) : ℕ :=
  ((t.tag >>> (((X >>> t.left) &&& 1) + ((X >>> t.left) &&& 1) + ((X >>> t.right) &&& 1))) |||
    ((t.tag >>> 4) &&& t.tag)) &&& 1

/-- The word of wire values after the first `j` lines of `L`, from the point word `x`. -/
private def circuitWord (n : ℕ) (L : List LineWords) (x j : ℕ) : ℕ :=
  (List.range j).foldl (fun X k => X ||| lineBit X (L.getD k ⟨0, 0, 0⟩) <<< (n + k)) x

private theorem circuitWord_succ (n : ℕ) (L : List LineWords) (x j : ℕ) :
    circuitWord n L x (j + 1) = circuitWord n L x j |||
      lineBit (circuitWord n L x j) (L.getD j ⟨0, 0, 0⟩) <<< (n + j) := by
  simp only [circuitWord, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem lineBit_shiftLeft_lt (X : ℕ) (t : LineWords) (k : ℕ) :
    lineBit X t <<< k < 2 ^ (k + 1) :=
  Nat.shiftLeft_eq .. ▸
    ((Nat.mul_le_mul_right _ Nat.and_le_right).trans (Nat.one_mul _).le).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

private theorem circuitWord_lt {n x : ℕ} (hx : x < 2 ^ n) (L : List LineWords) :
    ∀ j, circuitWord n L x j < 2 ^ (n + j)
  | 0 => hx
  | j + 1 => circuitWord_succ .. ▸ Nat.or_lt_two_pow
    ((circuitWord_lt hx L j).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
    (lineBit_shiftLeft_lt ..)

private theorem circuitWord_append (n : ℕ) (L L₂ : List LineWords) (x : ℕ) :
    ∀ j ≤ L.length, circuitWord n (L ++ L₂) x j = circuitWord n L x j
  | 0, _ => rfl
  | j + 1, h => by
    rw [circuitWord_succ, circuitWord_succ, circuitWord_append n L L₂ x j (by omega),
      List.getD_append _ _ _ _ (by omega)]

/-- The value of a line on a word that holds the values of the wires. -/
private theorem lineBit_lineWords {g : ℕ} (line : Line (fullSignature 2 Bool) n g) (X : ℕ)
    (x : BitString n) (gates : Fin g → Bool)
    (hX : ∀ w : Wire n g, X.testBit w.toNat = Wire.elim x gates w) :
    lineBit X (lineWords line) = (line.eval fullInterpretation x gates).toNat := by
  rcases line with ⟨op | c, w⟩
  · simp only [lineWords_fn, lineBit, Nat.shiftRight_and_one, hX,
      (Nat.shiftRight_eq_div_pow _ 4).trans (Nat.div_eq_of_lt (ttOf_lt _)),
      Nat.zero_and, Nat.or_zero,
      show ∀ a b : Bool, a.toNat + a.toNat + b.toNat = idx a b from fun a b => by
        simp only [idx]; omega, testBit_ttOf]
    exact congrArg (Bool.toNat ∘ op) (funext fun k => by fin_cases k <;> rfl)
  · simp only [lineWords_con, lineBit, Nat.shiftRight_and_one]
    cases c <;> cases X.testBit 0 <;> rfl

/-- **The circuit on words, by lines.** After the lines of a program, the word of wire values
holds the point at the bits below `n` and the value of gate `j` at bit `n + j`. -/
private theorem circuitWord_program :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n g) (x : BitString n),
      (∀ t : Fin n, (circuitWord n (progWords p) (pointWord x) g).testBit t = x t) ∧
      ∀ j : Fin g, (circuitWord n (progWords p) (pointWord x) g).testBit (n + j) =
        p.eval fullInterpretation x j
  | _, .empty, x => ⟨Cslib.BitString.testBit_equivFin x, fun j => j.elim0⟩
  | _, @Program.gate _ _ g p line, x => by
    obtain ⟨h₁, h₂⟩ := circuitWord_program p x
    have hl := length_progWords p
    rw [progWords_gate, circuitWord_succ, circuitWord_append _ _ _ _ g hl.ge,
      List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self, List.getD_cons_zero,
      lineBit_lineWords line _ x (p.eval fullInterpretation x)
        (fun | .input i => h₁ i | .gate j => h₂ j)]
    refine ⟨fun t => by
        simp [Nat.testBit_or, Nat.testBit_shiftLeft, h₁, show ¬ n + g ≤ t.val by omega],
      Fin.lastCases ?_ fun j => by
        simp [Program.eval_gate_castSucc, Nat.testBit_or, Nat.testBit_shiftLeft, h₂,
          show ¬ n + g ≤ n + j.val by omega]⟩
    simp only [Program.eval_gate_last, Fin.val_last, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_lt_two_pow (circuitWord_lt (Cslib.BitString.equivFin n x).isLt _ g),
      Bool.false_or, le_refl, decide_true, Bool.true_and, Nat.sub_self]
    cases line.eval fullInterpretation x (p.eval fullInterpretation x) <;> rfl

/-- **The circuit on words.** The bit of the output wire, after all lines, is the value of the
circuit. -/
private theorem circuitWord_circuit (C : Circuit (fullSignature 2 Bool) n 1) (x : BitString n) :
    (circuitWord n (progWords C.program) (pointWord x) C.size >>> (C.outputs 0).toNat) &&& 1 =
      (C.eval fullInterpretation x 0).toNat := by
  obtain ⟨h₁, h₂⟩ := circuitWord_program C.program x
  rw [Nat.shiftRight_and_one]
  cases ho : C.outputs 0 <;> simp [Circuit.eval, ho, h₁, h₂]

/-- The line index. -/
private abbrev cJ : Fin 48 := 19
/-- The number of lines. -/
private abbrev cS : Fin 48 := 20
/-- The address of the next input word. -/
private abbrev cAd : Fin 48 := 21
/-- The tag of the line. -/
private abbrev cTag : Fin 48 := 22
/-- The first operand word. -/
private abbrev cL : Fin 48 := 23
/-- The second operand word. -/
private abbrev cR : Fin 48 := 24
/-- A scratch register. -/
private abbrev cA : Fin 48 := 25
/-- A scratch register. -/
private abbrev cB : Fin 48 := 26
/-- The constant `4`. -/
private abbrev cFour : Fin 48 := 30

open SReg in
/-- The point word as the word of wire values, the number of lines and the first line. -/
private def circInit : Code .standard 48 := ram[
  value ← point; cAd ← #2; cS ← *cAd; cAd ← #3; cJ ← #0; cFour ← #4 ]

open SReg in
/-- One line: its three words, its value `lineBit`, into bit `n + cJ`. -/
private def circBody : Code .standard 48 := ram[
  cTag ← *cAd; cAd ← cAd + pOne; cL ← *cAd; cAd ← cAd + pOne; cR ← *cAd; cAd ← cAd + pOne;
  cA ← value >>> cL; cA ← cA &&& pOne; cB ← value >>> cR; cB ← cB &&& pOne; cA ← cA + cA;
  cA ← cA + cB; cA ← cTag >>> cA; cB ← cTag >>> cFour; cB ← cB &&& cTag; cA ← cA ||| cB;
  cA ← cA &&& pOne; cB ← numIn + cJ; cA ← cA <<< cB; value ← value ||| cA; cJ ← cJ + pOne ]

open SReg in
/-- The bit of the output wire. -/
private def circFin : Code .standard 48 := ram[
  cTag ← *cAd; value ← value >>> cTag; value ← value &&& pOne ]

/-- The value of the circuit of the input at the point word `SReg.point`, into `SReg.value`
(`exec_circuitCode`). -/
private def circuitCode : Code .standard 48 :=
  .seq circInit (.seq (.loop (.lt cJ cS) circBody) circFin)

/-- The registers that the code of the search keeps unless it names them: those from `32` on (the
family and the state of the search) and the four registers of the image. -/
abbrev SReg.Kept (j : Fin 48) : Prop :=
  32 ≤ j.val ∨ j.val = 18 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29

/-- **The circuit on the memory.** With `encode C` below `(layout C).base` and `pointWord p` in
`SReg.point`, `circuitCode` leaves the value of `C` at `p` in `SReg.value` within
`23 * C.size + 11` instructions. -/
private theorem exec_circuitCode (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ}
    (p : BitString n) (x : Data 48) (hn : x.regs SReg.numIn = n)
    (hpt : x.regs SReg.point = pointWord p) (h1 : x.regs pOne = 1) (hw : FitsWidth C w)
    (hin : ∀ a < (layout C).base, x.mem a = (Data.init (encode C) : Data 48).mem a) :
    ∃ y, ExecWithin w circuitCode x y (23 * C.size + 11) ∧
      y.regs SReg.value = (C.eval fullInterpretation p 0).toNat := by
  have hWE := fits_workEnd C hw
  dsimp only [workEnd, layout] at hin hWE
  have hwN : n + C.size + 2 ≤ w := hw.1
  have h18 : (18 : ℕ) ≤ 2 ^ w :=
    (by decide : 18 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right (by decide) hw.2)
  have haddr : Fits w (4 + 3 * C.size) := hWE.of_le (by wram_omega)
  have hXlt : ∀ k ≤ C.size, circuitWord n (progWords C.program) (pointWord p) k < 2 ^ w :=
    fun k hk =>
      (circuitWord_lt (Cslib.BitString.equivFin n p).isLt _ k).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ilines, iout⟩ := init_encode_lines (r := 48) C
  wram_exec * [circuitCode, circInit, hpt,
    (hin 2 (by omega)).trans (init_encode_header (r := 48) C).2.1]
  wram_loop_count
    (fun k z => z.mem = x.mem ∧
      z.regs SReg.value = circuitWord n (progWords C.program) (pointWord p) k ∧
      z.regs cAd = 3 + 3 * k) limit C.size cost 21
  · rfl
  · rintro k hk v m hidx ⟨rfl, hv, ha⟩
    have t₁ := (hin (3 + 3 * k) (by omega)).trans (ilines k hk).1
    have t₂ := (hin (3 + 3 * k + 1) (by omega)).trans (ilines k hk).2.1
    have t₃ := (hin (3 + 3 * k + 2) (by omega)).trans (ilines k hk).2.2
    have htg : Fits w ((progWords C.program).getD k ⟨0, 0, 0⟩).tag :=
      (List.getD_eq_getElem _ _ (length_progWords C.program ▸ hk) ▸
        (mem_progWords C.program _ (List.getElem_mem _)).1).trans_le h18
    generalize hX : circuitWord n (progWords C.program) (pointWord p) k = X at hv
    generalize ht : (progWords C.program).getD k ⟨0, 0, 0⟩ = t at t₁ t₂ t₃ htg
    have hXw : X < 2 ^ w := hX ▸ hXlt k hk.le
    have f₁ : Fits w (lineBit X t <<< (n + k)) :=
      (lineBit_shiftLeft_lt X t (n + k)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [lineBit] at f₁
    wram_exec * [circBody, hidx, hv, ha, t₁, t₂, show x.mem (3 + 3 * k + 1 + 1) = t.right from t₃,
      hn, h1]
    exact ⟨by wram_simp, by wram_simp, by wram_simp [circuitWord_succ, hX, ht, lineBit],
      by wram_simp; omega⟩
  · rintro v m hidx ⟨rfl, hv, ha⟩
    have hXs : Fits w (circuitWord n (progWords C.program) (pointWord p) C.size) :=
      hXlt C.size le_rfl
    wram_exec * [circFin, hidx, hv, ha, (hin (3 + 3 * C.size) (by omega)).trans iout, h1]
    wram_simp [circuitWord_circuit]

/-! ### One candidate -/

/-- **The code of one candidate.** One uniform standard-basis program reading the family from its
six registers, the dimension `d` from `SReg.dim`, `2 ^ d` from `SReg.limit`, and the candidate
index from `SReg.index`: computes the assignment word, the point word into `SReg.point`, and the
value of the circuit of the input at that point into `SReg.value`. -/
def candidateCode : Code .standard 48 :=
  .seq assignCode (.seq pointCode circuitCode)

/-- The instruction bound of the point word of one candidate, in the library's Word-RAM cost
model: the scan of the `N` names for the free parameters, two pins, and `n` rows of the parameter
map, each a parity of `N + 1` bits. -/
@[expose] def pointTime (N n : ℕ) : ℕ := 21 * N + 43 + (n * (5 * N + 18) + 12)

/-- The instruction bound of one evaluation of a circuit with `s` lines on a point word. -/
@[expose] def circuitEvalTime (s : ℕ) : ℕ := 23 * s + 11

/-- **One candidate.** Let the memory hold the image of `P` at the addresses of `layout C` and the
input `encode C` below it, the four registers of the image their values, the six registers of the
family the words `W` (masks below `2 ^ N`), `SReg.dim` the dimension `d`, `SReg.limit` the count
`2 ^ d`, and `SReg.index` an index `i < 2 ^ d`, and let `p` be a point whose word is the point word
of the assignment word of `W` at `i`. Then, at every admitted width `w > d`, `candidateCode` leaves
`pointWord p` in `SReg.point` and the value of `C` at `p` in `SReg.value` within
`pointTime N n + circuitEvalTime C.size` instructions, in the library's Word-RAM cost model. It
keeps the memory, the registers from `32` on other than these two, and the four registers of the
image. -/
theorem exec_candidateCode (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) {w i : ℕ}
    {P : PackedState} {W : FamilyWords} (x : Data 48) (p : BitString n) (hw : FitsWidth C w)
    (hdw : d < w) (hi : i < 2 ^ d) (hb : x.regs SReg.base = (layout C).base)
    (hN : x.regs SReg.argN = nameBound C) (hE : x.regs SReg.numE = eqnBound C)
    (hn : x.regs SReg.numIn = n) (hfree : x.regs SReg.free = W.free)
    (hfixed : x.regs SReg.fixed = W.fixed) (hp₁ : x.regs SReg.pin₁ = W.pin₁)
    (hr₁ : x.regs SReg.row₁ = W.row₁) (hp₂ : x.regs SReg.pin₂ = W.pin₂)
    (hr₂ : x.regs SReg.row₂ = W.row₂) (hidx : x.regs SReg.index = i)
    (hdim : x.regs SReg.dim = d) (hlim : x.regs SReg.limit = 2 ^ d)
    (lfree : W.free < 2 ^ nameBound C) (lfixed : W.fixed < 2 ^ nameBound C)
    (lp₁ : W.pin₁ < 2 ^ nameBound C) (lp₂ : W.pin₂ < 2 ^ nameBound C)
    (hI : Stored (layout C) P x.mem)
    (hP : CodeOK (nameBound C) (eqnBound C) n P)
    (hin : ∀ a < (layout C).base, x.mem a = (Data.init (encode C) : Data 48).mem a)
    (hp : pCandidateWord (nameBound C) P (W.assign (nameBound C) d i) = pointWord p) :
    ∃ y, ExecWithin w candidateCode x y
        (pointTime (nameBound C) n + circuitEvalTime C.size) ∧ y.mem = x.mem ∧
      y.regs SReg.point = pointWord p ∧
      y.regs SReg.value = (C.eval fullInterpretation p 0).toNat ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.point → j ≠ SReg.value → y.regs j = x.regs j := by
  have hWE := fits_workEnd C hw
  have hc : ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.point → j ≠ SReg.value →
      assignCode.Preserves j ∧ pointCode.Preserves j ∧ circuitCode.Preserves j := by decide
  refine WP.exists_execWithin ?_
  unfold candidateCode
  wram_call (exec_assignCode d (W := W)) [hi, hdw, hw.1, lfree, lfixed, lp₁, lp₂]
    with y₁ ⟨A₁, lA, o₁, l₁⟩
  wram_call (exec_pointCode (L := ⟨(layout C).base, nameBound C, eqnBound C, n⟩) (P := P))
      [hw.1, Nat.le_add_right n C.size, lA,
        show Fits w (Layout.phiAddr ⟨(layout C).base, nameBound C, eqnBound C, n⟩ n) from
          hWE.of_le (by dsimp only [workEnd, layout]; wram_omega),
        (by mem_frame : y₁.mem = x.mem) ▸ hI, hP] with y₂ P₂
  wram_call (exec_circuitCode C p)
      [P₂.trans hp, hw, fun a ha => (by mem_frame : y₂.mem = x.mem).symm ▸ hin a ha] with y₃ V₃
  exact ⟨by simp only [pointTime, circuitEvalTime]; omega, by mem_frame, by regs_frame, V₃,
    fun j hj hp' hv => by
      have ⟨h1, h2, h3⟩ := hc j hj hp' hv
      regs_frame⟩

end Cslib.Algorithms.WordRAM.Refuter4n
