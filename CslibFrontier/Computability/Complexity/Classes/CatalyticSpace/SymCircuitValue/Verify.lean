/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Validation
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Program
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input header parsing, setup, and full structural validation correctness

This module proves reachability and exactness for the validation half of
`Cslib.Complexity.SymCircuitValue.symCvpProgram` (`lblHdr` through `lblDriver`):

1. `reaches_hdr_setup`: parses the five unary header parameters `(d, s, m, n, out)`, computes the
   section offsets into registers `r5..r10`, verifies `out < s`, exact bit-length, and the
   logarithmic depth cap `d ≤ c * (Nat.log2 w.length + 1)`.
2. `reaches_valDepth`, `reaches_valLeaf`, `reaches_valCA`: check thermometer monotonicity,
   one-hot leaf specifications, and per-gate child/accepting-weight validity (`ValidCAAt`).
3. `reaches_kSetup`: computes the catalytic cell width `r11 = Nat.log 2 m + 1` and modulus
   `r12 = 2 ^ r11`.

Malformed words always halt at `lblRej` with the catalytic tape untouched.

## Main definitions

* `Cslib.Complexity.SymCircuitValue.symCvpBound`: register bound `(L + 1) ^ (10 * c + 6)`.
* `Cslib.Complexity.SymCircuitValue.SetupRegs`: immutable register bundle `r0..r10` populated by
  header parsing and setup, equipped with reusable table-address evaluation lemmas.

## Main results

* `Cslib.Complexity.SymCircuitValue.reaches_hdr_setup`: combined header parsing and setup
  correctness (`0 → lblValDepth` or `0 → lblRej`).
* `Cslib.Complexity.SymCircuitValue.reaches_valDepth`,
  `Cslib.Complexity.SymCircuitValue.reaches_valLeaf`,
  `Cslib.Complexity.SymCircuitValue.reaches_valCA`: exact validation specifications for each
  structural check.
* `Cslib.Complexity.SymCircuitValue.reaches_kSetup`: bit-width setup (`lblKSetup → lblDriver`).

## Implementation notes

`SetupRegs` provides dedicated expression-evaluation lemmas (`eval_depthBase`, `eval_depthAddr`,
`eval_leafAddr`, `eval_childAddr`, `eval_childFlatAddr`, `eval_acceptAddr`) that replace repeated
multi-lemma `simp only` calls across both validation and catalytic layer operations. Internal
per-slot invariants in `reaches_valCA_internal` use private `Prop`-valued structures (`SlotValid`,
`ChildScanStep`) so every projection is named.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open SymCircuitValueInstance
open CatalyticCounterProgram (Reaches)

/-! ### Register-bound helpers and `SetupRegs` -/

/-- Polynomial register ceiling `(L + 1) ^ (10 * c + 6)` for `symCvpProgram c` on inputs of
length `L`. -/
abbrev symCvpBound (c L : ℕ) : ℕ :=
  (L + 1) ^ (10 * c + 6)

private theorem encodedLength_le_pow4 {d s m n out L : ℕ}
    (hhdr : depthOffset d s m n out ≤ L) :
    encodedLength d s m n out ≤ (L + 1) ^ 4 := by
  have hsd : s * d ≤ L ^ 2 := by nlinarith
  have hsn : s * (n + 2) ≤ L ^ 2 + 2 * L := by nlinarith
  have hsm : s * m ≤ L ^ 2 := by nlinarith
  have hsms : s * m * s ≤ L ^ 3 := by nlinarith
  have hsm1 : s * (m + 1) ≤ L ^ 2 + L := by nlinarith
  have h1 : encodedLength d s m n out ≤ L ^ 3 + 3 * L ^ 2 + 5 * L := by
    simp only [depthOffset] at hhdr
    simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset, depthOffset]
    omega
  have h2 : L ^ 3 + 3 * L ^ 2 + 5 * L ≤ (L + 1) ^ 4 := by nlinarith
  exact h1.trans h2

theorem symCvp_poly_bounds {c L : ℕ} :
    (L + 1) ^ 2 ≤ symCvpBound c L ∧
      (L + 1) * (L + 1) ≤ symCvpBound c L ∧
      L + 1 ≤ symCvpBound c L := by
  have hB2 : (L + 1) ^ 2 ≤ symCvpBound c L := by
    unfold symCvpBound
    nat_log
  have hL2 : (L + 1) * (L + 1) ≤ symCvpBound c L := by
    simpa [sq] using hB2
  exact ⟨hB2, hL2, (Nat.le_mul_self (L + 1)).trans hL2⟩

/-- Shared immutable register bundle `r0..r10` after header parsing and setup. -/
structure SetupRegs (d s m n out : ℕ) (rg : List ℕ) : Prop where
  /-- `r0 = d` (maximum gate depth). -/
  r0 : rg.getD 0 0 = d
  /-- `r1 = s` (number of gates). -/
  r1 : rg.getD 1 0 = s
  /-- `r2 = m` (maximum fan-in). -/
  r2 : rg.getD 2 0 = m
  /-- `r3 = n` (number of inputs). -/
  r3 : rg.getD 3 0 = n
  /-- `r4 = out` (designated output gate index). -/
  r4 : rg.getD 4 0 = out
  /-- `r5 = depthOffset d s m n out`. -/
  r5 : rg.getD 5 0 = depthOffset d s m n out
  /-- `r6 = leafOffset d s m n out`. -/
  r6 : rg.getD 6 0 = leafOffset d s m n out
  /-- `r7 = childOffset d s m n out`. -/
  r7 : rg.getD 7 0 = childOffset d s m n out
  /-- `r8 = acceptOffset d s m n out`. -/
  r8 : rg.getD 8 0 = acceptOffset d s m n out
  /-- `r9 = inputOffset d s m n out`. -/
  r9 : rg.getD 9 0 = inputOffset d s m n out
  /-- `r10 = encodedLength d s m n out`. -/
  r10 : rg.getD 10 0 = encodedLength d s m n out

section SetupRegsHelpers

variable {d s m n out : ℕ}

theorem SetupRegs.of_eq {k : ℕ} {rg rg' : List ℕ} (hk : 11 ≤ k)
    (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : SetupRegs d s m n out rg) :
    SetupRegs d s m n out rg' where
  r0 := (heq 0 (by omega)).trans h.r0
  r1 := (heq 1 (by omega)).trans h.r1
  r2 := (heq 2 (by omega)).trans h.r2
  r3 := (heq 3 (by omega)).trans h.r3
  r4 := (heq 4 (by omega)).trans h.r4
  r5 := (heq 5 (by omega)).trans h.r5
  r6 := (heq 6 (by omega)).trans h.r6
  r7 := (heq 7 (by omega)).trans h.r7
  r8 := (heq 8 (by omega)).trans h.r8
  r9 := (heq 9 (by omega)).trans h.r9
  r10 := (heq 10 (by omega)).trans h.r10

private theorem SetupRegs.of_set {r v : ℕ} {rg : List ℕ} (hr : 11 ≤ r)
    (h : SetupRegs d s m n out rg) : SetupRegs d s m n out (rg.set r v) :=
  h.of_eq hr fun _ hi => getD_set_ne (by omega)

theorem SetupRegs.eval_depthBase {rg : List ℕ} {rgG g : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) :
    (add (reg 5) (mul (reg rgG) (reg 0))).eval rg = depthOffset d s m n out + g * d := by
  simp only [eval_add, eval_mul, eval_reg, hS.r5, hS.r0, hg]

theorem SetupRegs.eval_depthAddr {rg : List ℕ} {rgG rgJ g j : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (hj : rg.getD rgJ 0 = j) :
    (add (add (reg 5) (mul (reg rgG) (reg 0))) (reg rgJ)).eval rg =
      depthOffset d s m n out + g * d + j := by
  simp only [eval_add, eval_mul, eval_reg, hS.r5, hS.r0, hg, hj]

private theorem SetupRegs.eval_depthAddr_succ {rg : List ℕ} {rgG rgJ g j : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (hj : rg.getD rgJ 0 = j) :
    (add (add (reg 5) (mul (reg rgG) (reg 0))) (add (reg rgJ) (const 1))).eval rg =
      depthOffset d s m n out + g * d + (j + 1) := by
  simp only [eval_add, eval_mul, eval_reg, eval_const, hS.r5, hS.r0, hg, hj]

private theorem SetupRegs.eval_leafAddr {rg : List ℕ} {rgG rgT g t : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (ht : rg.getD rgT 0 = t) :
    (add (add (reg 6) (mul (reg rgG) (add (reg 3) (const 2)))) (reg rgT)).eval rg =
      leafOffset d s m n out + g * (n + 2) + t := by
  simp only [eval_add, eval_mul, eval_reg, eval_const, hS.r6, hS.r3, hg, ht]

theorem SetupRegs.eval_leafAddr_expr {rg : List ℕ} {rgG g t : ℕ} {tE : Expr}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (ht : tE.eval rg = t) :
    (add (add (reg 6) (mul (reg rgG) (add (reg 3) (const 2)))) tE).eval rg =
      leafOffset d s m n out + g * (n + 2) + t := by
  simp only [eval_add, eval_mul, eval_reg, eval_const, hS.r6, hS.r3, hg, ht]

theorem SetupRegs.eval_childAddr {rg : List ℕ} {rgG rgP rgH g p h : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (hp : rg.getD rgP 0 = p)
    (hh : rg.getD rgH 0 = h) :
    (add (add (reg 7) (mul (add (mul (reg rgG) (reg 2)) (reg rgP)) (reg 1))) (reg rgH)).eval rg =
      childOffset d s m n out + (g * m + p) * s + h := by
  simp only [eval_add, eval_mul, eval_reg, hS.r7, hS.r2, hS.r1, hg, hp, hh]

private theorem SetupRegs.eval_childFlatAddr {rg : List ℕ} {rgG rgI g i : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (hi : rg.getD rgI 0 = i) :
    (add (add (reg 7) (mul (mul (reg rgG) (reg 2)) (reg 1))) (reg rgI)).eval rg =
      childOffset d s m n out + g * m * s + i := by
  simp only [eval_add, eval_mul, eval_reg, hS.r7, hS.r2, hS.r1, hg, hi]

theorem SetupRegs.eval_acceptAddr {rg : List ℕ} {rgG rgA g a : ℕ}
    (hS : SetupRegs d s m n out rg) (hg : rg.getD rgG 0 = g) (ha : rg.getD rgA 0 = a) :
    (add (add (reg 8) (mul (reg rgG) (add (reg 2) (const 1)))) (reg rgA)).eval rg =
      acceptOffset d s m n out + g * (m + 1) + a := by
  simp only [eval_add, eval_mul, eval_reg, eval_const, hS.r8, hS.r2, hg, ha]

end SetupRegsHelpers

/-! ### Header parsing and setup (`hdrBlock` + `setupBlock`) -/

private theorem reaches_setup_after_hdr (c : ℕ) {w τ : List Bool} {d s m n out : ℕ}
    (hhdr_le : depthOffset d s m n out ≤ w.length)
    (hhdr_eq : w.take (depthOffset d s m n out) = SymCircuitValueInstance.headerBits d s m n out)
    (huniq_hdr : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
      d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out)
    (rH' : List ℕ)
    (hBout' : ∀ x ∈ rH', x ≤ symCvpBound c w.length)
    (hlenH' : rH'.length = 30)
    (hH0' : rH'.getD 0 0 = d) (hH1' : rH'.getD 1 0 = s) (hH2' : rH'.getD 2 0 = m)
    (hH3' : rH'.getD 3 0 = n) (hH4' : rH'.getD 4 0 = out) :
    (∃ regs,
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running (symCvpBound c w.length))
        ⟨lblSetup, rH', τ⟩ ⟨lblValDepth, regs, τ⟩ ∧
      (∀ x ∈ regs, x ≤ symCvpBound c w.length) ∧ regs.length = 30 ∧
      out < s ∧ w.length = encodedLength d s m n out ∧
      w.take (depthOffset d s m n out) = SymCircuitValueInstance.headerBits d s m n out ∧
      d ≤ c * (Nat.log2 w.length + 1) ∧
      SetupRegs d s m n out regs) ∨
    ((¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out') ∧
      ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running (symCvpBound c w.length))
          ⟨lblSetup, rH', τ⟩ cEnd ∧
        ValidHaltCfg c (symCvpBound c w.length) τ false cEnd) := by
  set B := symCvpBound c w.length
  let hdr := depthOffset d s m n out
  let offL := leafOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  let offI := inputOffset d s m n out
  let tot := encodedLength d s m n out
  have hrej : ∀ {rgR : List ℕ}, (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 →
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨lblSetup, rH', τ⟩ ⟨lblRej, rgR, τ⟩ →
      (ValidWord c w d s m n out → False) →
      (¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out') ∧
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨lblSetup, rH', τ⟩ cEnd ∧
          ValidHaltCfg c B τ false cEnd := by
    intro rgR hBR hlenR htoRej hnot
    obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
    refine ⟨?_, cEnd, htoRej.trans hEnd, hrest⟩
    rintro ⟨d', s', m', n', out', hv⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
    exact hnot hv
  -- Phase 1: check `out < s` and populate section offsets `r5..r10`.
  have hs0 := Reaches.lt (w := w) (cat := τ) hBout' hlenH'
    (codeAt_sym_setup c 0 (by simp [setupBlock]))
  simp only [eval_reg, hH4', hH1'] at hs0
  by_cases hout_s : out < s
  · simp only [hout_s, ↓reduceIte] at hs0
    have hB4 : (w.length + 1) ^ 4 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    have htot_B : tot ≤ B := (encodedLength_le_pow4 hhdr_le).trans hB4
    have h2LB : 2 * w.length ≤ B := by
      have h1 : 2 * (w.length + 1) ≤ (w.length + 1) * (w.length + 1) :=
        Nat.mul_le_mul_right _ (by simp only [depthOffset] at hhdr_le; omega)
      have h2 : (w.length + 1) ^ 2 ≤ B :=
        (Nat.pow_le_pow_right (by omega) (by decide)).trans hB4
      rw [sq] at h2
      omega
    obtain ⟨hs12, hB6, hlen6, hne6, h6_5, h6_6⟩ := Reaches.assign_pair (w := w) (cat := τ)
      (v₁ := hdr) (v₂ := offL) hBout' hlenH' (codeAt_sym_setup c 1 (by simp [setupBlock]))
      (codeAt_sym_setup c 2 (by simp [setupBlock]))
      (by
        simp only [eval_add, eval_reg, eval_const, hH0', hH1', hH2', hH3', hH4', hdr,
          depthOffset])
      (by omega)
      (by
        simp only [eval_add, eval_mul, eval_reg,
          getD_set_ne (show 5 ≠ 0 by decide), getD_set_ne (show 5 ≠ 1 by decide),
          getD_set_self (show 5 < rH'.length by omega), hH0', hH1', offL, hdr, leafOffset])
      (by
        simp only [tot, encodedLength, inputOffset, acceptOffset, childOffset] at htot_B
        omega)
    set r6 := (rH'.set 5 hdr).set 6 offL
    obtain ⟨hs34, hB8, hlen8, hne8, h8_7, h8_8⟩ := Reaches.assign_pair (w := w) (cat := τ)
      (v₁ := offC) (v₂ := offA) hB6 hlen6 (codeAt_sym_setup c 3 (by simp [setupBlock]))
      (codeAt_sym_setup c 4 (by simp [setupBlock]))
      (by
        simp only [eval_add, eval_mul, eval_reg, eval_const, h6_6 (by simp),
          (hne6 1 (by decide) (by decide)).trans hH1',
          (hne6 3 (by decide) (by decide)).trans hH3', offC, offL, childOffset])
      (by
        simp only [tot, encodedLength, inputOffset, acceptOffset] at htot_B
        omega)
      (by
        simp only [eval_add, eval_mul, eval_reg,
          getD_set_ne (show 7 ≠ 1 by decide), getD_set_ne (show 7 ≠ 2 by decide),
          getD_set_self (show 7 < r6.length by rw [hlen6]; simp),
          (hne6 1 (by decide) (by decide)).trans hH1',
          (hne6 2 (by decide) (by decide)).trans hH2', offA, offC, acceptOffset])
      (by
        simp only [tot, encodedLength, inputOffset] at htot_B
        omega)
    set r8 := (r6.set 7 offC).set 8 offA
    obtain ⟨hs56, hB10, hlen10, hne10, h10_9, h10_10'⟩ := Reaches.assign_pair (w := w) (cat := τ)
      (v₁ := offI) (v₂ := tot) hB8 hlen8 (codeAt_sym_setup c 5 (by simp [setupBlock]))
      (codeAt_sym_setup c 6 (by simp [setupBlock]))
      (by
        simp only [eval_add, eval_mul, eval_reg, eval_const, h8_8 (by simp),
          (hne8 1 (by decide) (by decide)).trans ((hne6 1 (by decide) (by decide)).trans hH1'),
          (hne8 2 (by decide) (by decide)).trans ((hne6 2 (by decide) (by decide)).trans hH2'),
          offI, offA, inputOffset])
      (by
        simp only [tot, encodedLength] at htot_B
        omega)
      (by
        simp only [eval_add, eval_reg, getD_set_ne (show 9 ≠ 3 by decide),
          getD_set_self (show 9 < r8.length by rw [hlen8]; simp),
          (hne8 3 (by decide) (by decide)).trans ((hne6 3 (by decide) (by decide)).trans hH3'),
          tot, offI, encodedLength])
      htot_B
    set r10 := (r8.set 9 offI).set 10 tot
    have h10_10 := h10_10' (by simp)
    have hrun_off := ((hs0.trans hs12).trans hs34).trans hs56
    -- Phase 2: check `w.length = tot` by probing `tot - 1` (in bounds) and `tot` (out of bounds).
    have hs7 := Reaches.inRead (w := w) (cat := τ) hB10 hlen10
      (codeAt_sym_setup c 7 (by simp [setupBlock]))
    simp only [eval_sub, eval_reg, eval_const, h10_10] at hs7
    have htot_pos : 1 ≤ tot := by
      simp only [tot, encodedLength, inputOffset, acceptOffset, childOffset, leafOffset,
        depthOffset]
      omega
    by_cases hlen_le : tot ≤ w.length
    · have hlt1 : tot - 1 < w.length := by omega
      rw [List.getElem?_eq_getElem hlt1] at hs7
      have hs7' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblSetup + 7, r10, τ⟩ ⟨lblSetup + 8, r10, τ⟩ := by
        cases hb : w[tot - 1]'hlt1
        · simp only [hb] at hs7
          exact hs7
        · simp only [hb] at hs7
          exact hs7
      have hs8 := Reaches.inRead (w := w) (cat := τ) hB10 hlen10
        (codeAt_sym_setup c 8 (by simp [setupBlock]))
      simp only [eval_reg, h10_10] at hs8
      by_cases hlen_eq : w.length = tot
      · rw [List.getElem?_eq_none (by omega)] at hs8
        -- Phase 3: compute `Nat.log2 w.length` via `reaches_pow2_loop` and check depth cap.
        have h10_lt5 : ∀ i < 5, r10.getD i 0 = rH'.getD i 0 := fun i hi =>
          (hne10 i (by omega) (by omega)).trans
            ((hne8 i (by omega) (by omega)).trans (hne6 i (by omega) (by omega)))
        have h10_0 : r10.getD 0 0 = d := (h10_lt5 0 (by decide)).trans hH0'
        obtain ⟨hs910, hBB, hlenB, hneB, hB22, hB23⟩ := Reaches.assign_pair (w := w) (cat := τ)
          (v₁ := 0) (v₂ := 2) hB10 hlen10 (codeAt_sym_setup c 9 (by simp [setupBlock]))
          (codeAt_sym_setup c 10 (by simp [setupBlock])) rfl (Nat.zero_le _) rfl (by omega)
        have hpow_le : ∀ j < Nat.log2 w.length, 2 ^ (j + 1) ≤ w.length := fun j hj =>
          (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.log2_self_le (by omega))
        have hpowB : 2 ^ (Nat.log2 w.length + 1) ≤ B := by
          rw [pow_succ']
          exact (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))).trans h2LB
        obtain ⟨rLg, hlgRun, hBLg, hlenLg, hLg_ne, hLg22, _⟩ := reaches_pow2_loop c
          (targetReg := 10) (cntReg := 22) (powReg := 23) (val := w.length) (baseCnt := 0)
          (steps := Nat.log2 w.length) (codeAt_sym_setup c 11 (by simp [setupBlock]))
          (codeAt_sym_setup c 12 (by simp [setupBlock]))
          (codeAt_sym_setup c 13 (by simp [setupBlock])) (by decide) (by decide) (by decide)
          (by decide) (by decide) hpow_le Nat.lt_log2_self
          (by
            have hlog_le : Nat.log2 w.length ≤ w.length :=
              (Nat.lt_two_pow_self (n := Nat.log2 w.length)).le.trans (Nat.log2_self_le (by omega))
            omega) hpowB
          ((r10.set 22 0).set 23 2) τ hBB hlenB
          ((hneB 10 (by decide) (by decide)).trans (h10_10.trans hlen_eq.symm))
          (hB22 (by decide) (by simp)) (hB23 (by simp))
        have hLg_lt22 : ∀ i < 22, rLg.getD i 0 = r10.getD i 0 := fun i hi =>
          (hLg_ne i (by omega) (by omega)).trans (hneB i (by omega) (by omega))
        simp only [Nat.zero_add] at hLg22
        have hpre14 := (((hrun_off.trans hs7').trans hs8).trans hs910).trans hlgRun
        have hs14 := Reaches.lt (w := w) (cat := τ) hBLg hlenLg
          (codeAt_sym_setup c 14 (by simp [setupBlock]))
        have hLg0 : rLg.getD 0 0 = d := (hLg_lt22 0 (by omega)).trans h10_0
        simp only [eval_mul, eval_const, eval_add, eval_reg, hLg22, hLg0] at hs14
        by_cases hdcap : d ≤ c * (Nat.log2 w.length + 1)
        · simp only [show ¬ c * (Nat.log2 w.length + 1) < d by omega, ↓reduceIte] at hs14
          refine Or.inl ⟨rLg, hpre14.trans hs14, hBLg, hlenLg, hout_s, hlen_eq, hhdr_eq, hdcap, ?_⟩
          exact
            { r0 := hLg0
              r1 := (hLg_lt22 1 (by omega)).trans ((h10_lt5 1 (by decide)).trans hH1')
              r2 := (hLg_lt22 2 (by omega)).trans ((h10_lt5 2 (by decide)).trans hH2')
              r3 := (hLg_lt22 3 (by omega)).trans ((h10_lt5 3 (by decide)).trans hH3')
              r4 := (hLg_lt22 4 (by omega)).trans ((h10_lt5 4 (by decide)).trans hH4')
              r5 := (hLg_lt22 5 (by omega)).trans ((hne10 5 (by decide) (by decide)).trans
                ((hne8 5 (by decide) (by decide)).trans (h6_5 (by decide) (by simp))))
              r6 := (hLg_lt22 6 (by omega)).trans ((hne10 6 (by decide) (by decide)).trans
                ((hne8 6 (by decide) (by decide)).trans (h6_6 (by simp))))
              r7 := (hLg_lt22 7 (by omega)).trans ((hne10 7 (by decide) (by decide)).trans
                (h8_7 (by decide) (by simp)))
              r8 := (hLg_lt22 8 (by omega)).trans ((hne10 8 (by decide) (by decide)).trans
                (h8_8 (by simp)))
              r9 := (hLg_lt22 9 (by omega)).trans (h10_9 (by decide) (by simp))
              r10 := (hLg_lt22 10 (by omega)).trans h10_10 }
        · simp only [show c * (Nat.log2 w.length + 1) < d by omega, ↓reduceIte] at hs14
          exact Or.inr (hrej hBLg hlenLg (hpre14.trans hs14) fun hv => hdcap hv.depth_cap)
      · have hlt2 : tot < w.length := by omega
        rw [List.getElem?_eq_getElem hlt2] at hs8
        have hs8' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨lblSetup + 8, r10, τ⟩ ⟨lblRej, r10, τ⟩ := by
          cases hb : w[tot]'hlt2
          · simp only [hb] at hs8
            exact hs8
          · simp only [hb] at hs8
            exact hs8
        exact Or.inr (hrej hB10 hlen10 ((hrun_off.trans hs7').trans hs8') fun hv =>
          hlen_eq hv.len_eq)
    · rw [List.getElem?_eq_none (by omega)] at hs7
      exact Or.inr (hrej hB10 hlen10 (hrun_off.trans hs7) fun hv => hlen_le hv.len_eq.symm.le)
  · simp only [hout_s, ↓reduceIte] at hs0
    exact Or.inr (hrej hBout' hlenH' hs0 fun hv => hout_s hv.out_lt)

/-- Combined header + setup reachability (`0 → lblValDepth` or `0 → lblRej`): either `w` fails
header, `out < s`, exact length, or logarithmic depth cap and halts `false` with `cat = τ`; or we
reach `lblValDepth` with `SetupRegs d s m n out regs`. -/
theorem reaches_hdr_setup (c : ℕ) (w τ : List Bool) :
    (∃ regs d s m n out,
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running (symCvpBound c w.length))
        ((symCvpProgram c).initCfg τ) ⟨lblValDepth, regs, τ⟩ ∧
      (∀ x ∈ regs, x ≤ symCvpBound c w.length) ∧ regs.length = 30 ∧
      out < s ∧ w.length = encodedLength d s m n out ∧
      w.take (depthOffset d s m n out) = SymCircuitValueInstance.headerBits d s m n out ∧
      d ≤ c * (Nat.log2 w.length + 1) ∧
      SetupRegs d s m n out regs) ∨
    ((¬ ∃ d s m n out, ValidWord c w d s m n out) ∧
      ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running (symCvpBound c w.length))
        ((symCvpProgram c).initCfg τ) cEnd ∧
        ValidHaltCfg c (symCvpBound c w.length) τ false cEnd) := by
  set B := symCvpBound c w.length
  have hLB : w.length ≤ B := by
    have h1 : w.length + 1 ≤ B := Nat.le_self_pow (by omega) (w.length + 1)
    omega
  let r0 : List ℕ := List.replicate 30 0
  have hB0 : ∀ x ∈ r0, x ≤ B := fun x hx => by
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact Nat.zero_le _
  have hlen0 : r0.length = 30 := by simp [r0]
  -- Phase 1: unary-field failure and single-field parsing helpers.
  have hfail_hdr : ∀ {off : ℕ}, (w.take off).count false < 5 →
      (∀ t, off + t < w.length → w[off + t]? = some true) →
      ∀ d s m n out, ¬ ValidWord c w d s m n out := by
    intro off hcnt hall d s m n out hv
    have hdrop0 : (w.drop off).count false = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_drop] at hi
      have ht := hall i (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ht
      rw [List.getElem_drop] at hget
      rw [hget] at ht
      cases ht
    have hw_lt : w.count false < 5 := by
      rw [← List.take_append_drop off w, List.count_append, hdrop0, Nat.add_zero]
      exact hcnt
    have hhdr5 : (w.take (depthOffset d s m n out)).count false = 5 := by
      rw [hv.hdr_eq]
      simp [SymCircuitValueInstance.headerBits, List.count_append, List.count_replicate]
    have hge5 : 5 ≤ w.count false := by
      rw [← List.take_append_drop (depthOffset d s m n out) w, List.count_append, hhdr5]
      omega
    omega
  have htake_seg : ∀ (off u : ℕ), off + u < w.length →
      (∀ t < u, w[off + t]? = some true) → w[off + u]? = some false →
      (w.drop off).take (u + 1) = List.replicate u true ++ [false] := by
    intro off u hu hpt hpf
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_take, List.length_drop] at h1
    rw [List.getElem_take, List.getElem_drop]
    by_cases hiu : i < u
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hti := hpt i hiu
      rw [List.getElem?_eq_getElem (by omega)] at hti
      exact Option.some.inj hti
    · obtain rfl : i = u := by
        simp at h2
        omega
      rw [List.getElem_append_right (by simp)]
      have hfi := hpf
      rw [List.getElem?_eq_getElem (by omega)] at hfi
      simpa using Option.some.inj hfi
  have hparse : ∀ {dst lRead lInc lNext off : ℕ} {addrE : Expr} {rg : List ℕ},
      (symCvpProgram c).instr lRead = .inRead addrE lInc lNext lblRej →
      (symCvpProgram c).instr lInc = .assign dst (add (reg dst) (const 1)) lRead →
      dst < 5 → (w.take off).count false = dst →
      (∀ x ∈ rg, x ≤ B) → rg.length = 30 → rg.getD dst 0 = 0 →
      (∀ rg', (∀ j < dst, rg'.getD j 0 = rg.getD j 0) → addrE.eval rg' = off + rg'.getD dst 0) →
      (∃ u, off + u < w.length ∧
          (w.drop off).take (u + 1) = List.replicate u true ++ [false] ∧
          (w.take (off + u + 1)).count false = dst + 1 ∧
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨lRead, rg, τ⟩ ⟨lNext, rg.set dst u, τ⟩ ∧
          (∀ x ∈ rg.set dst u, x ≤ B) ∧ (rg.set dst u).length = 30 ∧
          (∀ j, j ≠ dst → (rg.set dst u).getD j 0 = rg.getD j 0) ∧
          (rg.set dst u).getD dst 0 = u) ∨
      ((¬ ∃ d s m n out, ValidWord c w d s m n out) ∧
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lRead, rg, τ⟩ cEnd ∧
          ValidHaltCfg c B τ false cEnd) := by
    intro dst lRead lInc lNext off addrE rg hRead hInc hdst hcnt hBg hlenG h0 hAddr
    rcases Reaches.unaryRead (P := symCvpProgram c) (w := w) (B := B) hRead hInc
        (by simp; omega) (by omega)
        (fun rg' => ∀ j < dst, rg'.getD j 0 = rg.getD j 0)
        (fun rg' _ h j hj => (getD_set_ne (by omega)).trans (h j hj)) hAddr rg τ hBg hlenG h0
        (fun _ _ => rfl) with ⟨u, hu, hpt, hpf, hrun, hBu⟩ | ⟨hall, hrun, hBu⟩
    · have hseg := htake_seg off u hu hpt hpf
      have hcnt' : (w.take (off + u + 1)).count false = dst + 1 := by
        rw [Nat.add_assoc, List.take_add, List.count_append, hseg, hcnt]
        simp [List.count_append, List.count_replicate]
      exact Or.inl ⟨u, hu, hseg, hcnt', hrun, hBu, by simp [hlenG],
        fun j hj => getD_set_ne hj.symm, getD_set_self (by omega)⟩
    · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBu (by simp [hlenG])
      exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
        hfail_hdr (by omega) hall d' s' m' n' out' hv, cEnd, hrun.trans hEnd, hrest⟩
  -- Phase 2: parse `d`, `s`, `m`, `n`, `out` sequentially and run `reaches_setup_after_hdr`.
  rcases hparse (dst := 0) (off := 0) (codeAt_sym_hdr c 0 (by decide))
      (codeAt_sym_hdr c 1 (by decide)) (by decide) (by simp) hB0 hlen0 (by simp [r0])
      (fun _ _ => by simp) with
    ⟨d, hdlt, t0, hc1, hrun_d, hBd, hlen_d, hd_ne, hrd0⟩ | ⟨hnv, cEnd, hrun, hrest⟩
  · rcases hparse (dst := 1) (off := d + 1) (codeAt_sym_hdr c 2 (by decide))
        (codeAt_sym_hdr c 3 (by decide)) (by decide) (by simpa using hc1) hBd hlen_d
        ((hd_ne 1 (by decide)).trans (by simp [r0]))
        (fun rg h => by simp only [eval_add, eval_reg, eval_const, h 0 (by decide), hrd0]) with
      ⟨s, hslt, t1, hc2, hrun_s, hBs, hlen_s, hs_ne, hrds1⟩ | ⟨hnv, cEnd, hrun, hrest⟩
    · have hrds0 : ((r0.set 0 d).set 1 s).getD 0 0 = d := (hs_ne 0 (by decide)).trans hrd0
      rcases hparse (dst := 2) (off := d + s + 2) (codeAt_sym_hdr c 4 (by decide))
          (codeAt_sym_hdr c 5 (by decide)) (by decide)
          (by simpa only [Nat.add_right_comm d 1 s] using hc2) hBs
          hlen_s ((hs_ne 2 (by decide)).trans ((hd_ne 2 (by decide)).trans (by simp [r0])))
          (fun rg h => by
            simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
              hrds0, hrds1]) with
        ⟨m, hmlt, t2, hc3, hrun_m, hBm, hlen_m, hm_ne, hrdsm2⟩ | ⟨hnv, cEnd, hrun, hrest⟩
      · have hrdsm0 : (((r0.set 0 d).set 1 s).set 2 m).getD 0 0 = d :=
          (hm_ne 0 (by decide)).trans hrds0
        have hrdsm1 : (((r0.set 0 d).set 1 s).set 2 m).getD 1 0 = s :=
          (hm_ne 1 (by decide)).trans hrds1
        rcases hparse (dst := 3) (off := d + s + m + 3) (codeAt_sym_hdr c 6 (by decide))
            (codeAt_sym_hdr c 7 (by decide)) (by decide)
            (by simpa only [Nat.add_right_comm (d + s) 2 m] using hc3) hBm
            hlen_m ((hm_ne 3 (by decide)).trans ((hs_ne 3 (by decide)).trans
              ((hd_ne 3 (by decide)).trans (by simp [r0]))))
            (fun rg h => by
              simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
                h 2 (by decide), hrdsm0, hrdsm1, hrdsm2]) with
          ⟨n, hnlt, t3, hc4, hrun_n, hBn, hlen_n, hn_ne, h43⟩ | ⟨hnv, cEnd, hrun, hrest⟩
        · have h40 : ((((r0.set 0 d).set 1 s).set 2 m).set 3 n).getD 0 0 = d :=
            (hn_ne 0 (by decide)).trans hrdsm0
          have h41 : ((((r0.set 0 d).set 1 s).set 2 m).set 3 n).getD 1 0 = s :=
            (hn_ne 1 (by decide)).trans hrdsm1
          have h42 : ((((r0.set 0 d).set 1 s).set 2 m).set 3 n).getD 2 0 = m :=
            (hn_ne 2 (by decide)).trans hrdsm2
          rcases hparse (dst := 4) (off := d + s + m + n + 4) (codeAt_sym_hdr c 8 (by decide))
              (codeAt_sym_hdr c 9 (by decide)) (by decide)
              (by simpa only [Nat.add_right_comm (d + s + m) 3 n] using hc4) hBn
              hlen_n ((hn_ne 4 (by decide)).trans ((hm_ne 4 (by decide)).trans
                ((hs_ne 4 (by decide)).trans ((hd_ne 4 (by decide)).trans (by simp [r0])))))
              (fun rg h => by
                simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
                  h 2 (by decide), h 3 (by decide), h40, h41, h42, h43]) with
            ⟨out, houtlt, t4, _, hrun_out, hBout, hlenH, hout_ne, hH4⟩ | ⟨hnv, cEnd, hrun, hrest⟩
          · have hhdr_eq : w.take (depthOffset d s m n out) =
                SymCircuitValueInstance.headerBits d s m n out := by
              simp only [List.drop_zero] at t0
              have hlen_split : depthOffset d s m n out =
                  ((((d + 1) + (s + 1)) + (m + 1)) + (n + 1)) + (out + 1) := by
                simp only [depthOffset]
                omega
              calc w.take (depthOffset d s m n out)
                  = w.take ((((d + 1) + (s + 1)) + (m + 1)) + (n + 1) + (out + 1)) := by
                    rw [hlen_split]
                _ = w.take (d + 1) ++ (w.drop (d + 1)).take (s + 1) ++
                      (w.drop (d + s + 2)).take (m + 1) ++
                      (w.drop (d + s + m + 3)).take (n + 1) ++
                      (w.drop (d + s + m + n + 4)).take (out + 1) := by
                    rw [List.take_add, List.take_add, List.take_add, List.take_add]
                    have h1 : d + 1 + (s + 1) = d + s + 2 := by omega
                    have h2 : d + s + 2 + (m + 1) = d + s + m + 3 := by omega
                    have h3 : d + s + m + 3 + (n + 1) = d + s + m + n + 4 := by omega
                    rw [h1, h2, h3]
                _ = SymCircuitValueInstance.headerBits d s m n out := by
                    rw [t0, t1, t2, t3, t4]
                    simp [SymCircuitValueInstance.headerBits, List.append_assoc]
            have hrun_hdr := (((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hrun_out
            rcases reaches_setup_after_hdr c (by simp only [depthOffset]; omega) hhdr_eq
                (fun _ _ _ _ _ hv => validWord_header_unique hhdr_eq hv) _ hBout hlenH
                ((hout_ne 0 (by decide)).trans h40) ((hout_ne 1 (by decide)).trans h41)
                ((hout_ne 2 (by decide)).trans h42) ((hout_ne 3 (by decide)).trans h43) hH4 with
              ⟨rLg, hsetup, hrest⟩ | ⟨hnv, cEnd, hsetup, hrest⟩
            · exact Or.inl ⟨rLg, d, s, m, n, out, hrun_hdr.trans hsetup, hrest⟩
            · exact Or.inr ⟨hnv, cEnd, hrun_hdr.trans hsetup, hrest⟩
          · exact Or.inr ⟨hnv, cEnd,
              (((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hrun, hrest⟩
        · exact Or.inr ⟨hnv, cEnd, ((hrun_d.trans hrun_s).trans hrun_m).trans hrun, hrest⟩
      · exact Or.inr ⟨hnv, cEnd, (hrun_d.trans hrun_s).trans hrun, hrest⟩
    · exact Or.inr ⟨hnv, cEnd, hrun_d.trans hrun, hrest⟩
  · exact Or.inr ⟨hnv, cEnd, hrun, hrest⟩

/-! ### Structural validation blocks (`valDepth`, `valLeaf`, `valCA`, `kSetup`) -/

private theorem symCvp_branch_isLeaf (c : ℕ) {w : List Bool}
    {B d s m n out g lLt lRd lLeaf lInt lOob : ℕ}
    (hlenW : w.length = encodedLength d s m n out) (hg : g < s)
    (hiLt : (symCvpProgram c).instr lLt = .lt (const 0) (reg 0) lRd lLeaf)
    (hiRd : (symCvpProgram c).instr lRd =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) lInt lLeaf lOob)
    (rg : List ℕ) (ct : List Bool) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hS : SetupRegs d s m n out rg) (h22 : rg.getD 22 0 = g) :
    (isLeafBit w d s m n out g ∧
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lLt, rg, ct⟩ ⟨lLeaf, rg, ct⟩) ∨
    (¬ isLeafBit w d s m n out g ∧
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lLt, rg, ct⟩ ⟨lInt, rg, ct⟩) := by
  have hs0 := Reaches.lt (w := w) (cat := ct) hB hlen hiLt
  simp only [eval_const, eval_reg, hS.r0] at hs0
  rcases eq_or_ne d 0 with rfl | hdpos
  · simp only [Nat.lt_irrefl, ↓reduceIte] at hs0
    exact Or.inl ⟨Or.inl rfl, hs0⟩
  · have h0d : 0 < d := Nat.pos_of_ne_zero hdpos
    simp only [h0d, ↓reduceIte] at hs0
    have hltW : depthOffset d s m n out + g * d < w.length := by
      rw [hlenW]
      simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset]
      have : g * d < s * d := by nlinarith
      omega
    have hs1 := Reaches.inRead (w := w) (cat := ct) hB hlen hiRd
    rw [hS.eval_depthBase h22, List.getElem?_eq_getElem hltW] at hs1
    cases hb : w[depthOffset d s m n out + g * d]'hltW with
    | false =>
      simp only [hb] at hs1
      exact Or.inl ⟨Or.inr (by simp [List.getD_eq_getElem?_getD, hltW, hb]), hs0.trans hs1⟩
    | true =>
      simp only [hb] at hs1
      exact Or.inr ⟨by simp [isLeafBit, hdpos, List.getD_eq_getElem?_getD, hltW, hb], hs0.trans hs1⟩

/-- Exact specification of `valDepthBlock` (`lblValDepth → lblValLeaf` or `lblRej`). -/
theorem reaches_valDepth (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hlenW : w.length = encodedLength d s m n out)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    (DepthMono w d s m n out ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValDepth, rg, cat⟩ ⟨lblValLeaf, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg') ∨
    (¬ DepthMono w d s m n out ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValDepth, rg, cat⟩ ⟨lblRej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30) := by
  have hdB : d ≤ B := by
    rw [← hS.r0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have hsB : s ≤ B := by
    rw [← hS.r1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  let offD := depthOffset d s m n out
  exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := lblValDepth) (lHead := lblValDepth + 1) (lBody := lblValDepth + 2)
    (lInc := lblValDepth + 7) (lExit := lblValLeaf) (lRej := lblRej) (idxReg := 22) (bound := s)
    (lhsE := reg 22) (rhsE := reg 1) (codeAt_sym_valDepth c 0 (by decide))
    (codeAt_sym_valDepth c 1 (by decide)) (codeAt_sym_valDepth c 7 (by decide))
    (by simp) hsB
    (fun _ => SetupRegs d s m n out) (fun _ _ _ h => h.of_set (by decide))
    (fun _ _ _ h22 hS' => by simp only [eval_reg, h22, hS'.r1])
    (fun g => ∀ j, j + 1 < d → w.getD (offD + g * d + (j + 1)) false = true →
      w.getD (offD + g * d + j) false = true) cat
    (fun g hg rgG hBG hlenG h22G hSG => by
      rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
          (lInit := lblValDepth + 2) (lHead := lblValDepth + 3) (lBody := lblValDepth + 4)
          (lInc := lblValDepth + 6) (lExit := lblValDepth + 7) (lRej := lblRej)
          (idxReg := 23) (bound := d - 1) (lhsE := add (reg 23) (const 1)) (rhsE := reg 0)
          (codeAt_sym_valDepth c 2 (by decide)) (codeAt_sym_valDepth c 3 (by decide))
          (codeAt_sym_valDepth c 6 (by decide)) (by simp) (by omega)
          (fun _ rg' => SetupRegs d s m n out rg' ∧ rg'.getD 22 0 = g)
          (fun _ _ _ ⟨h1, h2⟩ => ⟨h1.of_set (by decide), (getD_set_ne (by decide)).trans h2⟩)
          (fun _ _ _ h23 ⟨h1, _⟩ => by
            simp only [eval_add, eval_reg, eval_const, h23, h1.r0]
            omega)
          (fun j => w.getD (offD + g * d + (j + 1)) false = true →
            w.getD (offD + g * d + j) false = true) cat
          (fun j hj rgJ hBJ hlenJ h23J ⟨hSJ, h22J⟩ => by
            have hltW1 : offD + g * d + (j + 1) < w.length := by
              rw [hlenW]
              simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset, offD]
              stride_omega
            have hltW0 : offD + g * d + j < w.length := by omega
            have hs4 := Reaches.inRead (w := w) (cat := cat) hBJ hlenJ
              (codeAt_sym_valDepth c 4 (by decide))
            rw [hSJ.eval_depthAddr_succ h22J h23J, List.getElem?_eq_getElem hltW1] at hs4
            cases hb1 : w[offD + g * d + (j + 1)]'hltW1 with
            | false =>
              simp only [hb1] at hs4
              exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltW1, hb1], rgJ, hs4, hBJ, hlenJ,
                h23J, hSJ, h22J⟩
            | true =>
              simp only [hb1] at hs4
              have hs5 := Reaches.inRead (w := w) (cat := cat) hBJ hlenJ
                (codeAt_sym_valDepth c 5 (by decide))
              rw [hSJ.eval_depthAddr h22J h23J, List.getElem?_eq_getElem hltW0] at hs5
              cases hb0 : w[offD + g * d + j]'hltW0 with
              | true =>
                simp only [hb0] at hs5
                exact Or.inl ⟨fun _ => by simp [List.getD_eq_getElem?_getD, hltW0, hb0],
                  rgJ, hs4.trans hs5, hBJ, hlenJ, h23J, hSJ, h22J⟩
              | false =>
                simp only [hb0] at hs5
                refine Or.inr ⟨fun h => ?_, rgJ, hs4.trans hs5, hBJ, hlenJ⟩
                have := h (by simp [List.getD_eq_getElem?_getD, hltW1, hb1])
                simp [List.getD_eq_getElem?_getD, hltW0, hb0] at this)
          rgG hBG hlenG ⟨hSG, h22G⟩ with
        ⟨hAll, rg1, hrun1, hB1, hlen1, hS1, h221⟩ | ⟨hnAll, rg1, hrun1, hB1, hlen1⟩
      · exact Or.inl ⟨fun j hj => hAll j (by omega), rg1, hrun1, hB1, hlen1, h221, hS1⟩
      · exact Or.inr ⟨fun h => hnAll fun j hj => h j (by omega), rg1, hrun1, hB1, hlen1⟩)
    rg hB hlen hS

/-- Exact specification of `valLeafBlock` (`lblValLeaf → lblValCA` or `lblRej`). -/
theorem reaches_valLeaf (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hlenW : w.length = encodedLength d s m n out)
    (hn2B : n + 2 ≤ B) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    (LeafCountValid w d s m n out ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValLeaf, rg, cat⟩ ⟨lblValCA, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg') ∨
    (¬ LeafCountValid w d s m n out ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValLeaf, rg, cat⟩ ⟨lblRej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30) := by
  have hsB : s ≤ B := by
    rw [← hS.r1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  let offL := leafOffset d s m n out
  exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := lblValLeaf) (lHead := lblValLeaf + 1) (lBody := lblValLeaf + 2)
    (lInc := lblValLeaf + 13) (lExit := lblValCA) (lRej := lblRej) (idxReg := 22) (bound := s)
    (lhsE := reg 22) (rhsE := reg 1) (codeAt_sym_valLeaf c 0 (by decide))
    (codeAt_sym_valLeaf c 1 (by decide)) (codeAt_sym_valLeaf c 13 (by decide))
    (by simp) hsB
    (fun _ => SetupRegs d s m n out) (fun _ _ _ h => h.of_set (by decide))
    (fun _ _ _ h22 hS' => by simp only [eval_reg, h22, hS'.r1])
    (fun g => ((List.range (n + 2)).filter fun t => w.getD (offL + g * (n + 2) + t) false).length =
      if isLeafBit w d s m n out g then 1 else 0) cat
    (fun g hg rgG hBG hlenG h22G hSG => by
      -- Phase 1: count active bits in `leafBits` for gate `g` into `r23`.
      let pfxCnt (t : ℕ) : ℕ :=
        ((List.range t).filter fun t' => w.getD (offL + g * (n + 2) + t') false).length
      have hpfx_le : ∀ t, pfxCnt t ≤ t := fun t => (List.length_filter_le ..).trans (by simp)
      obtain ⟨hs2, hB3, hlen3, h3_ne, h3_23⟩ := Reaches.assign_bound (w := w) (cat := cat) (v := 0)
        hBG hlenG (codeAt_sym_valLeaf c 2 (by decide)) rfl (Nat.zero_le _)
      let Inv (t : ℕ) (rgT : List ℕ) (ctT : List Bool) : Prop :=
        SetupRegs d s m n out rgT ∧ rgT.getD 22 0 = g ∧ rgT.getD 23 0 = pfxCnt t ∧ ctT = cat
      obtain ⟨rg8, ct8, hcntRun, hB8, hlen8, hS8, h8_22, h8_23, hct8⟩ :=
        Reaches.forLoop_init (P := symCvpProgram c) (w := w) (B := B)
          (lInit := lblValLeaf + 3) (lHead := lblValLeaf + 4) (lBody := lblValLeaf + 5)
          (lInc := lblValLeaf + 7) (lExit := lblValLeaf + 8) (idxReg := 24) (bound := n + 2)
          (boundE := add (reg 3) (const 2)) (codeAt_sym_valLeaf c 3 (by decide))
          (codeAt_sym_valLeaf c 4 (by decide)) (codeAt_sym_valLeaf c 7 (by decide))
          (by simp) hn2B Inv
          (fun _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
            ⟨h1.of_set (by decide), (getD_set_ne (by decide)).trans h2,
             (getD_set_ne (by decide)).trans h3, h4⟩)
          (fun _ _ _ _ hI => by simp only [eval_add, eval_reg, eval_const, hI.1.r3])
          (fun t ht rgT ctT hBT hlenT h24T ⟨hST, h22T, h23T, hctT⟩ => by
            subst ctT
            have hltW : offL + g * (n + 2) + t < w.length := by
              rw [hlenW]
              simp only [encodedLength, inputOffset, acceptOffset, childOffset, offL]
              have : g * (n + 2) + t < s * (n + 2) := by nlinarith
              omega
            have hs5 := Reaches.inRead (w := w) (cat := cat) hBT hlenT
              (codeAt_sym_valLeaf c 5 (by decide))
            rw [hST.eval_leafAddr h22T h24T, List.getElem?_eq_getElem hltW] at hs5
            have hnext : pfxCnt (t + 1) =
                pfxCnt t + if w[offL + g * (n + 2) + t]'hltW then 1 else 0 := by
              have hbit :
                  w.getD (offL + g * (n + 2) + t) false = w[offL + g * (n + 2) + t]'hltW := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW, Option.getD_some]
              simp only [pfxCnt, List.range_succ, List.filter_append, List.length_append,
                List.filter_cons, List.filter_nil, hbit]
              cases w[offL + g * (n + 2) + t]'hltW <;> simp
            cases hb : w[offL + g * (n + 2) + t]'hltW
            · simp only [hb] at hs5
              exact ⟨rgT, cat, hs5, hBT, hlenT, h24T, hST, h22T,
                by simpa only [hnext, hb, Bool.false_eq_true, ↓reduceIte, add_zero] using h23T, rfl⟩
            · simp only [hb] at hs5
              obtain ⟨hs6, hB6, hlen6, h6_ne, h6_23⟩ := Reaches.assign_bound (w := w) (cat := cat)
                (v := pfxCnt (t + 1)) hBT hlenT (codeAt_sym_valLeaf c 6 (by decide))
                (by simp only [eval_add, eval_reg, eval_const, h23T, hnext, hb, ↓reduceIte])
                ((hpfx_le (t + 1)).trans (by omega))
              exact ⟨rgT.set 23 (pfxCnt (t + 1)), cat, hs5.trans hs6, hB6, hlen6,
                (h6_ne 24 (by decide)).trans h24T, hST.of_set (by decide),
                (h6_ne 22 (by decide)).trans h22T, h6_23 (by simp), rfl⟩)
          (rgG.set 23 0) cat hB3 hlen3
          ⟨hSG.of_set (by decide), (h3_ne 22 (by decide)).trans h22G,
           by simpa [pfxCnt] using h3_23 (by simp), rfl⟩
      subst ct8
      -- Phase 2: compare `r23` against `1` (leaf gate) or `0` (internal gate).
      have hpre8 := hs2.trans hcntRun
      set cnt := pfxCnt (n + 2)
      rcases symCvp_branch_isLeaf c hlenW hg (codeAt_sym_valLeaf c 8 (by decide))
          (codeAt_sym_valLeaf c 9 (by decide)) rg8 cat hB8 hlen8 hS8 h8_22 with
        ⟨his, hto10⟩ | ⟨hnis, hto12⟩
      · have hs10 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
          (codeAt_sym_valLeaf c 10 (by decide))
        simp only [eval_const, eval_reg, h8_23] at hs10
        by_cases hc1 : cnt = 1
        · simp only [show 0 < cnt by omega, ↓reduceIte] at hs10
          have hs11 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
            (codeAt_sym_valLeaf c 11 (by decide))
          simp only [eval_reg, eval_const, h8_23, show cnt < 2 by omega, ↓reduceIte] at hs11
          exact Or.inl ⟨by rwa [ite_eq_left his], rg8,
            ((hpre8.trans hto10).trans hs10).trans hs11, hB8, hlen8, h8_22, hS8⟩
        · by_cases hpos : 0 < cnt
          · simp only [hpos, ↓reduceIte] at hs10
            have hs11 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
              (codeAt_sym_valLeaf c 11 (by decide))
            simp only [eval_reg, eval_const, h8_23, show ¬ cnt < 2 by omega, ↓reduceIte] at hs11
            exact Or.inr ⟨by rwa [ite_eq_left his], rg8,
              ((hpre8.trans hto10).trans hs10).trans hs11, hB8, hlen8⟩
          · simp only [hpos, ↓reduceIte] at hs10
            exact Or.inr ⟨by rwa [ite_eq_left his], rg8,
              (hpre8.trans hto10).trans hs10, hB8, hlen8⟩
      · have hs12 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
          (codeAt_sym_valLeaf c 12 (by decide))
        simp only [eval_const, eval_reg, h8_23] at hs12
        by_cases hc0 : cnt = 0
        · simp only [show ¬ 0 < cnt by omega, ↓reduceIte] at hs12
          exact Or.inl ⟨by rwa [ite_eq_right hnis], rg8,
            (hpre8.trans hto12).trans hs12, hB8, hlen8, h8_22, hS8⟩
        · simp only [show 0 < cnt by omega, ↓reduceIte] at hs12
          exact Or.inr ⟨by rwa [ite_eq_right hnis], rg8,
            (hpre8.trans hto12).trans hs12, hB8, hlen8⟩)
    rg hB hlen hS

/-- Named per-slot validity record checked by the `p`-loop inside `reaches_valCA_internal`. -/
private structure SlotValid (w : List Bool) (d s m n out g p : ℕ) : Prop where
  unique : ((List.range s).filter fun h =>
    w.getD (childOffset d s m n out + (g * m + p) * s + h) false).length ≤ 1
  depth_ok : ∀ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true →
    ∀ j < d, w.getD (depthOffset d s m n out + h * d + j) false = true →
      j + 1 < d ∧ w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true
  contiguous : (∃ r < p, childSlotActive w d s m n out g r = false) →
    childSlotActive w d s m n out g p = false

/-- Named per-candidate-child check verified by the `h`-loop inside `reaches_valCA_internal`. -/
private structure ChildScanStep (w : List Bool) (d s m n out g p h : ℕ) : Prop where
  no_gap : ¬ ∃ r < p, childSlotActive w d s m n out g r = false
  first_hit : ∀ h'' < h, w.getD (childOffset d s m n out + (g * m + p) * s + h'') false = false
  depth_ok : ∀ j < d, w.getD (depthOffset d s m n out + h * d + j) false = true →
    j + 1 < d ∧ w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true

private theorem reaches_valCA_internal (c : ℕ) {w : List Bool} {B d s m n out g : ℕ}
    (hlenW : w.length = encodedLength d s m n out)
    (hdB : d ≤ B) (hsB : s ≤ B) (hm1B : m + 1 ≤ B) (hg : g < s)
    (hnis : ¬ isLeafBit w d s m n out g)
    (rgG : List ℕ) (ct : List Bool)
    (hBG : ∀ x ∈ rgG, x ≤ B) (hlenG : rgG.length = 30) (h22G : rgG.getD 22 0 = g)
    (hSG : SetupRegs d s m n out rgG) :
    (ValidCAAt w d s m n out g ∧ ∃ rg1,
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValCA + 12, rgG, ct⟩ ⟨lblValCA + 38, rg1, ct⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ rg1.getD 22 0 = g ∧ SetupRegs d s m n out rg1) ∨
    (¬ ValidCAAt w d s m n out g ∧ ∃ rg1,
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValCA + 12, rgG, ct⟩ ⟨lblRej, rg1, ct⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
  let offD := depthOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  let slotAny (p : ℕ) : Bool := childSlotActive w d s m n out g p
  let pfxDeg (p : ℕ) : ℕ := ((List.range p).filter slotAny).length
  have hisInt : isInternalBit w d s m n out g := isInternalBit_iff_not_isLeafBit.mpr hnis
  -- Phase 1: outer `p`-loop scanning child slots `0 .. m - 1` (uniqueness, contiguity, DAG depth).
  obtain ⟨hs123, hB14, hlen14, h14_ne, h14_23, h14_24⟩ := Reaches.assign_pair (w := w) (cat := ct)
    (v₁ := 0) (v₂ := 0) hBG hlenG (codeAt_sym_valCA c 12 (by decide))
    (codeAt_sym_valCA c 13 (by decide)) rfl (Nat.zero_le _) rfl (Nat.zero_le _)
  let PInv (p : ℕ) (rgP : List ℕ) : Prop :=
    SetupRegs d s m n out rgP ∧ rgP.getD 22 0 = g ∧
      rgP.getD 23 0 = (if ∃ q < p, slotAny q = false then 1 else 0) ∧ rgP.getD 24 0 = pfxDeg p
  rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
      (lInit := lblValCA + 14) (lHead := lblValCA + 15) (lBody := lblValCA + 16)
      (lInc := lblValCA + 33) (lExit := lblValCA + 34) (lRej := lblRej) (idxReg := 25) (bound := m)
      (lhsE := reg 25) (rhsE := reg 2) (codeAt_sym_valCA c 14 (by decide))
      (codeAt_sym_valCA c 15 (by decide)) (codeAt_sym_valCA c 33 (by decide))
      (by simp) (by omega) PInv
      (fun _ _ _ ⟨h1, h2, h3, h4⟩ =>
        ⟨h1.of_set (by decide), (getD_set_ne (by decide)).trans h2,
         (getD_set_ne (by decide)).trans h3, (getD_set_ne (by decide)).trans h4⟩)
      (fun _ _ _ h25 ⟨h1, _⟩ => by simp only [eval_reg, h25, h1.r2])
      (SlotValid w d s m n out g) ct
      (fun p hpm rgP hBP hlenP h25P hPI => by
        -- Inner `h`-loop scanning candidate child indices `0 .. s - 1` for slot `p`.
        obtain ⟨hs16, hB17, hlen17, h17_ne, h17_26⟩ := Reaches.assign_bound (w := w) (cat := ct)
          (v := 0) hBP hlenP (codeAt_sym_valCA c 16 (by decide)) rfl (Nat.zero_le _)
        let pfxHas (h : ℕ) : Bool :=
          (List.range h).any fun h' => w.getD (offC + (g * m + p) * s + h') false
        let HBase (rgH : List ℕ) : Prop := PInv p rgH ∧ rgH.getD 25 0 = p
        have hBase_set : ∀ {r v : ℕ} {rgH : List ℕ}, 26 ≤ r → HBase rgH → HBase (rgH.set r v) :=
          fun {r _ _} hr ⟨⟨h1, h2, h3, h4⟩, h5⟩ =>
            ⟨⟨h1.of_set (by omega), (getD_set_ne (by omega)).trans h2,
              (getD_set_ne (by omega)).trans h3, (getD_set_ne (by omega)).trans h4⟩,
             (getD_set_ne (by omega)).trans h5⟩
        let HInv (h : ℕ) (rgH : List ℕ) : Prop :=
          HBase rgH ∧ rgH.getD 26 0 = if pfxHas h then 1 else 0
        rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
            (lInit := lblValCA + 17) (lHead := lblValCA + 18) (lBody := lblValCA + 19)
            (lInc := lblValCA + 29) (lExit := lblValCA + 30) (lRej := lblRej) (idxReg := 27)
            (bound := s) (lhsE := reg 27) (rhsE := reg 1) (codeAt_sym_valCA c 17 (by decide))
            (codeAt_sym_valCA c 18 (by decide)) (codeAt_sym_valCA c 29 (by decide))
            (by simp) hsB HInv
            (fun _ _ _ ⟨hb, h26⟩ => ⟨hBase_set (by decide) hb,
              (getD_set_ne (by decide)).trans h26⟩)
            (fun _ _ _ h27 ⟨⟨⟨hS, _⟩, _⟩, _⟩ => by simp only [eval_reg, h27, hS.r1])
            (fun h => w.getD (offC + (g * m + p) * s + h) false = true →
              ChildScanStep w d s m n out g p h) ct
            (fun h hhs rgH hBH hlenH h27H ⟨hBHbase, h26H⟩ => by
              have ⟨⟨hSH, h22H, h23H, _⟩, h25H⟩ := hBHbase
              have hltC : offC + (g * m + p) * s + h < w.length := by
                rw [hlenW]
                simp only [encodedLength, inputOffset, acceptOffset, offC]
                stride_omega
              have hs19 := Reaches.inRead (w := w) (cat := ct) hBH hlenH
                (codeAt_sym_valCA c 19 (by decide))
              rw [hSH.eval_childAddr h22H h25H h27H, List.getElem?_eq_getElem hltC] at hs19
              cases hcb : w[offC + (g * m + p) * s + h]'hltC with
              | false =>
                simp only [hcb] at hs19
                have hpfxN : pfxHas (h + 1) = pfxHas h := by
                  simp [pfxHas, List.range_succ, List.getD_eq_getElem?_getD, hltC, hcb]
                exact Or.inl ⟨fun ht => by simp [List.getD_eq_getElem?_getD, hltC, hcb] at ht,
                  rgH, hs19, hBH, hlenH, h27H, hBHbase, by rw [hpfxN]; exact h26H⟩
              | true =>
                simp only [hcb] at hs19
                have hcbD : w.getD (offC + (g * m + p) * s + h) false = true := by
                  simp [List.getD_eq_getElem?_getD, hltC, hcb]
                have hs20 := Reaches.lt (w := w) (cat := ct) hBH hlenH
                  (codeAt_sym_valCA c 20 (by decide))
                simp only [eval_const, eval_reg, h23H] at hs20
                by_cases hseen : ∃ q < p, slotAny q = false
                · simp only [hseen, ↓reduceIte, Nat.zero_lt_one] at hs20
                  exact Or.inr
                    ⟨fun hst => (hst hcbD).no_gap hseen, rgH, hs19.trans hs20, hBH, hlenH⟩
                · simp only [hseen, ↓reduceIte, Nat.lt_irrefl] at hs20
                  have hs21 := Reaches.lt (w := w) (cat := ct) hBH hlenH
                    (codeAt_sym_valCA c 21 (by decide))
                  simp only [eval_const, eval_reg, h26H] at hs21
                  cases hprev : pfxHas h with
                  | true =>
                    simp only [hprev, ↓reduceIte, Nat.zero_lt_one] at hs21
                    obtain ⟨h'', hh''m, hh''t⟩ := List.any_eq_true.mp hprev
                    refine Or.inr ⟨fun hst => ?_, rgH, (hs19.trans hs20).trans hs21, hBH, hlenH⟩
                    have hfalse := (hst hcbD).first_hit h'' (List.mem_range.mp hh''m)
                    rw [hh''t] at hfalse
                    cases hfalse
                  | false =>
                    simp only [hprev, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs21
                    have hprev0 : ∀ h'' < h, w.getD (offC + (g * m + p) * s + h'') false = false :=
                      fun h'' hh'' => by
                        cases hb'' : w.getD (offC + (g * m + p) * s + h'') false
                        · rfl
                        · have : pfxHas h = true :=
                            List.any_eq_true.mpr ⟨h'', List.mem_range.mpr hh'', hb''⟩
                          rw [hprev] at this
                          cases this
                    -- Innermost `j`-loop verifying strict depth dominance `depth h < depth g`.
                    obtain ⟨hs22, hB23, hlen23, h23_ne, h23_26⟩ := Reaches.assign_bound (w := w)
                      (cat := ct) (v := 1) hBH hlenH (codeAt_sym_valCA c 22 (by decide)) rfl
                      (by omega)
                    let JInv (_ : ℕ) (rgJ : List ℕ) : Prop :=
                      HBase rgJ ∧ rgJ.getD 26 0 = 1 ∧ rgJ.getD 27 0 = h
                    rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
                        (lInit := lblValCA + 23) (lHead := lblValCA + 24) (lBody := lblValCA + 25)
                        (lInc := lblValCA + 28) (lExit := lblValCA + 29) (lRej := lblRej)
                        (idxReg := 28) (bound := d) (lhsE := reg 28) (rhsE := reg 0)
                        (codeAt_sym_valCA c 23 (by decide)) (codeAt_sym_valCA c 24 (by decide))
                        (codeAt_sym_valCA c 28 (by decide)) (by simp) hdB JInv
                        (fun _ _ _ ⟨hb, h26, h27⟩ =>
                          ⟨hBase_set (by decide) hb, (getD_set_ne (by decide)).trans h26,
                           (getD_set_ne (by decide)).trans h27⟩)
                        (fun _ _ _ h28 ⟨⟨⟨hS, _⟩, _⟩, _⟩ => by simp only [eval_reg, h28, hS.r0])
                        (fun j => w.getD (offD + h * d + j) false = true →
                          j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true) ct
                        (fun j hj rgJ hBJ hlenJ h28J ⟨⟨⟨hSJ, h22J, _⟩, _⟩, h26J, h27J⟩ => by
                          have hltJh : offD + h * d + j < w.length := by
                            rw [hlenW]
                            simp only [encodedLength, inputOffset, acceptOffset, childOffset,
                              leafOffset, offD]
                            stride_omega
                          have hs25 := Reaches.inRead (w := w) (cat := ct) hBJ hlenJ
                            (codeAt_sym_valCA c 25 (by decide))
                          rw [hSJ.eval_depthAddr h27J h28J, List.getElem?_eq_getElem hltJh] at hs25
                          cases hbj : w[offD + h * d + j]'hltJh with
                          | false =>
                            simp only [hbj] at hs25
                            exact Or.inl ⟨fun ht => by
                              simp [List.getD_eq_getElem?_getD, hltJh, hbj] at ht,
                              rgJ, hs25, hBJ, hlenJ, h28J, ⟨⟨hSJ, h22J, ‹_›⟩, ‹_›⟩, h26J, h27J⟩
                          | true =>
                            simp only [hbj] at hs25
                            have hs26 := Reaches.lt (w := w) (cat := ct) hBJ hlenJ
                              (codeAt_sym_valCA c 26 (by decide))
                            simp only [eval_add, eval_reg, eval_const, h28J, hSJ.r0] at hs26
                            by_cases hj1 : j + 1 < d
                            · simp only [hj1, ↓reduceIte] at hs26
                              have hltJg : offD + g * d + (j + 1) < w.length := by
                                rw [hlenW]
                                simp only [encodedLength, inputOffset, acceptOffset, childOffset,
                                  leafOffset, offD]
                                stride_omega
                              have hs27 := Reaches.inRead (w := w) (cat := ct) hBJ hlenJ
                                (codeAt_sym_valCA c 27 (by decide))
                              rw [hSJ.eval_depthAddr_succ h22J h28J,
                                List.getElem?_eq_getElem hltJg] at hs27
                              cases hbg : w[offD + g * d + (j + 1)]'hltJg with
                              | true =>
                                simp only [hbg] at hs27
                                exact Or.inl ⟨fun _ => ⟨hj1, by
                                  simp [List.getD_eq_getElem?_getD, hltJg, hbg]⟩,
                                  rgJ, (hs25.trans hs26).trans hs27, hBJ, hlenJ, h28J,
                                  ⟨⟨hSJ, h22J, ‹_›⟩, ‹_›⟩, h26J, h27J⟩
                              | false =>
                                simp only [hbg] at hs27
                                refine Or.inr ⟨fun hok => ?_, rgJ, (hs25.trans hs26).trans hs27,
                                  hBJ, hlenJ⟩
                                have h2 := (hok (by
                                  simp [List.getD_eq_getElem?_getD, hltJh, hbj])).2
                                simp [List.getD_eq_getElem?_getD, hltJg, hbg] at h2
                            · simp only [hj1, ↓reduceIte] at hs26
                              exact Or.inr ⟨fun hok => hj1 (hok (by
                                simp [List.getD_eq_getElem?_getD, hltJh, hbj])).1,
                                rgJ, hs25.trans hs26, hBJ, hlenJ⟩)
                        (rgH.set 26 1) hB23 hlen23
                        ⟨hBase_set (by decide) hBHbase, h23_26 (by simp),
                         (h23_ne 27 (by decide)).trans h27H⟩ with
                      ⟨hDep, rg29, hrun29, hB29, hlen29, hBase29, h29_26, h29_27⟩ |
                      ⟨hnDep, rgR, hrunR, hBR, hlenR⟩
                    · have hpfxN : pfxHas (h + 1) = true := by
                        simp [-List.getD_eq_getElem?_getD, pfxHas, List.range_succ, hcbD]
                      exact Or.inl ⟨fun _ => ⟨hseen, hprev0, hDep⟩, rg29,
                        (((hs19.trans hs20).trans hs21).trans hs22).trans hrun29, hB29, hlen29,
                        h29_27, hBase29, by rw [hpfxN]; exact h29_26⟩
                    · exact Or.inr ⟨fun hst => hnDep (hst hcbD).depth_ok, rgR,
                        (((hs19.trans hs20).trans hs21).trans hs22).trans hrunR, hBR, hlenR⟩)
            (rgP.set 26 0) hB17 hlen17
            ⟨hBase_set (by decide) ⟨hPI, h25P⟩,
             by simpa only [pfxHas, List.range_zero, List.any_nil, Bool.false_eq_true, ↓reduceIte]
               using h17_26 (by simp)⟩ with
          ⟨hAllH, rg30, hrun30, hB30, hlen30, ⟨⟨hS30, h22_30, h23_30, h24_30⟩, h25_30⟩, h30_26⟩ |
          ⟨hnAllH, rgR, hrunR, hBR, hlenR⟩
        · -- Update `seenEmpty` (`r23`) or running fan-in `deg` (`r24`) from `slotAny p`.
          have hSlotOk_p : SlotValid w d s m n out g p := by
            refine ⟨length_filter_range_le_one_iff.mpr fun a ha b hb hta htb => ?_,
              fun h hh htr => (hAllH h hh htr).depth_ok, fun hex => ?_⟩
            · rcases lt_trichotomy a b with hlt | rfl | hgt
              · have hfalse := (hAllH b hb htb).first_hit a hlt
                rw [hta] at hfalse
                cases hfalse
              · rfl
              · have hfalse := (hAllH a ha hta).first_hit b hgt
                rw [htb] at hfalse
                cases hfalse
            · cases hsa : slotAny p with
              | false => exact hsa
              | true =>
                obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
                exact absurd hex (hAllH h (List.mem_range.mp hh) htr).no_gap
          have hs30 := Reaches.lt (w := w) (cat := ct) hB30 hlen30
            (codeAt_sym_valCA c 30 (by decide))
          change rg30.getD 26 0 = if slotAny p then 1 else 0 at h30_26
          simp only [eval_const, eval_reg, h30_26] at hs30
          have hpfxN : pfxDeg (p + 1) = pfxDeg p + if slotAny p then 1 else 0 := by
            simp only [pfxDeg, List.range_succ, List.filter_append, List.length_append]
            cases h : slotAny p <;> simp [h]
          have hpfx_le : pfxDeg (p + 1) ≤ m := by
            have h1 : pfxDeg (p + 1) ≤ (List.range (p + 1)).length := List.length_filter_le ..
            rw [List.length_range] at h1
            omega
          have hseenN : (∃ q < p + 1, slotAny q = false) ↔
              ((∃ q < p, slotAny q = false) ∨ slotAny p = false) :=
            ⟨fun ⟨q, hq, hqf⟩ => (lt_or_eq_of_le (Nat.lt_succ_iff.mp hq)).elim
              (fun h => Or.inl ⟨q, h, hqf⟩) (fun h => Or.inr (h ▸ hqf)),
             fun h => h.elim (fun ⟨q, hq, hqf⟩ => ⟨q, by omega, hqf⟩)
              (fun hpf => ⟨p, Nat.lt_succ_self p, hpf⟩)⟩
          cases hsa : slotAny p with
          | false =>
            simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs30
            obtain ⟨hs31, hB33, hlen33, h33_ne, h33_23⟩ := Reaches.assign_bound (w := w) (cat := ct)
              (v := 1) hB30 hlen30 (codeAt_sym_valCA c 31 (by decide)) rfl (by omega)
            have hex : ∃ q < p + 1, slotAny q = false := ⟨p, Nat.lt_succ_self p, hsa⟩
            exact Or.inl ⟨hSlotOk_p, rg30.set 23 1,
              ((hs16.trans hrun30).trans hs30).trans hs31, hB33, hlen33,
              (h33_ne 25 (by decide)).trans h25_30, hS30.of_set (by decide),
              (h33_ne 22 (by decide)).trans h22_30,
              by rw [h33_23 (by simp)]; simp only [hex, ↓reduceIte],
              (h33_ne 24 (by decide)).trans (by rw [h24_30, hpfxN, hsa]; simp)⟩
          | true =>
            simp only [hsa, ↓reduceIte, Nat.zero_lt_one] at hs30
            obtain ⟨hs32, hB33, hlen33, h33_ne, h33_24⟩ := Reaches.assign_bound (w := w) (cat := ct)
              (v := pfxDeg (p + 1)) hB30 hlen30 (codeAt_sym_valCA c 32 (by decide))
              (by simp only [eval_add, eval_reg, eval_const, h24_30, hpfxN, hsa, ↓reduceIte])
              (by omega)
            have hiff : (∃ q < p + 1, slotAny q = false) ↔ (∃ q < p, slotAny q = false) := by
              rw [hseenN]
              simp [hsa]
            exact Or.inl ⟨hSlotOk_p, rg30.set 24 (pfxDeg (p + 1)),
              ((hs16.trans hrun30).trans hs30).trans hs32, hB33, hlen33,
              (h33_ne 25 (by decide)).trans h25_30, hS30.of_set (by decide),
              (h33_ne 22 (by decide)).trans h22_30,
              (h33_ne 23 (by decide)).trans (by rw [h23_30]; exact if_congr hiff.symm rfl rfl),
              h33_24 (by simp)⟩
        · refine Or.inr ⟨fun hSlot => hnAllH fun h hh htr => ?_, rgR,
            hs16.trans hrunR, hBR, hlenR⟩
          refine ⟨fun hex => ?_, fun h'' hh'' => ?_, hSlot.depth_ok h hh htr⟩
          · have hsaf := hSlot.contiguous hex
            have hsat : slotAny p = true := List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩
            exact Bool.false_ne_true (hsaf.symm.trans hsat)
          · cases hb'' : w.getD (offC + (g * m + p) * s + h'') false
            · rfl
            · have := length_filter_range_le_one_iff.mp hSlot.unique h'' (by omega) h hh hb'' htr
              omega)
      ((rgG.set 23 0).set 24 0) hB14 hlen14
      ⟨hSG.of_eq (k := 23) (by decide) fun i hi => h14_ne i (by omega) (by omega),
       (h14_ne 22 (by decide) (by decide)).trans h22G,
       by simpa only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte] using
         h14_23 (by decide) (by simp),
       by simpa only [pfxDeg, List.range_zero, List.filter_nil, List.length_nil] using
         h14_24 (by simp)⟩ with
    ⟨hAllSlots, rg34, hrun34, hB34, hlen34, hS34, h34_22, _, h34_24⟩ |
    ⟨hnAllSlots, rgR, hrunR, hBR, hlenR⟩
  · -- Phase 2: verify `acceptBits[g, a] = false` for all `a ∈ (deg g, m]`.
    have hdeg_le : pfxDeg m ≤ m := (List.length_filter_le ..).trans (by simp)
    obtain ⟨hs34, hB35, hlen35, h35_ne, h35_25⟩ := Reaches.assign_bound (w := w) (cat := ct)
      (v := pfxDeg m + 1) hB34 hlen34 (codeAt_sym_valCA c 34 (by decide))
      (by simp only [eval_add, eval_reg, eval_const, h34_24]) (by omega)
    rcases Reaches.forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
        (lHead := lblValCA + 35) (lBody := lblValCA + 36) (lInc := lblValCA + 37)
        (lExit := lblValCA + 38) (lRej := lblRej) (idxReg := 25) (bound := m + 1)
        (k := pfxDeg m + 1) (lhsE := reg 25) (rhsE := add (reg 2) (const 1))
        (codeAt_sym_valCA c 35 (by decide)) (codeAt_sym_valCA c 37 (by decide))
        (by simp) hm1B (by omega)
        (fun _ rgA => SetupRegs d s m n out rgA ∧ rgA.getD 22 0 = g)
        (fun _ _ _ _ ⟨h1, h2⟩ => ⟨h1.of_set (by decide), (getD_set_ne (by decide)).trans h2⟩)
        (fun _ _ _ _ h25 ⟨h1, _⟩ => by simp only [eval_reg, eval_add, eval_const, h25, h1.r2])
        (fun a => w.getD (offA + g * (m + 1) + a) false = false) ct
        (fun a _ halt rgA hBA hlenA h25A ⟨hSA, h22A⟩ => by
          have hltA : offA + g * (m + 1) + a < w.length := by
            rw [hlenW]
            simp only [encodedLength, inputOffset, offA]
            stride_omega
          have hs36 := Reaches.inRead (w := w) (cat := ct) hBA hlenA
            (codeAt_sym_valCA c 36 (by decide))
          rw [hSA.eval_acceptAddr h22A h25A, List.getElem?_eq_getElem hltA] at hs36
          cases hab : w[offA + g * (m + 1) + a]'hltA with
          | false =>
            simp only [hab] at hs36
            exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltA, hab], rgA, hs36, hBA, hlenA,
              h25A, hSA, h22A⟩
          | true =>
            simp only [hab] at hs36
            exact Or.inr ⟨by simp [List.getD_eq_getElem?_getD, hltA, hab], rgA, hs36, hBA, hlenA⟩)
        (rg34.set 25 (pfxDeg m + 1)) hB35 hlen35 (h35_25 (by simp))
        ⟨hS34.of_set (by decide), (h35_ne 22 (by decide)).trans h34_22⟩ with
      ⟨hAcc, rg38, hrun38, hB38, hlen38, hS38, h38_22⟩ | ⟨hnAcc, rgR, hrunR, hBR, hlenR⟩
    · refine Or.inl ⟨?_, rg38, ((hs123.trans hrun34).trans hs34).trans hrun38, hB38, hlen38,
        h38_22, hS38⟩
      exact
        { leaf_valid := fun hleaf => absurd hleaf hnis
          internal_valid := fun _ =>
            { child_unique := fun p hp => (hAllSlots p hp).unique
              child_prefix := fun p hp ⟨h, hh, htr⟩ => by
                by_contra hnone
                have hsaf : slotAny p = false := by
                  cases hsa : slotAny p with
                  | false => rfl
                  | true =>
                    obtain ⟨h0, hh0, ht0⟩ := List.any_eq_true.mp hsa
                    exact absurd ⟨h0, List.mem_range.mp hh0, ht0⟩ hnone
                have hnextf := (hAllSlots (p + 1) hp).contiguous ⟨p, Nat.lt_succ_self p, hsaf⟩
                have hnextt : slotAny (p + 1) = true :=
                  List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩
                exact Bool.false_ne_true (hnextf.symm.trans hnextt)
              child_depth := fun p hp => (hAllSlots p hp).depth_ok
              acc_le := fun a ha hgt => hAcc a (by change pfxDeg m < a at hgt; omega) ha } }
    · refine Or.inr ⟨fun hV => hnAcc fun a h1 h2 => ?_, rgR,
        ((hs123.trans hrun34).trans hs34).trans hrunR, hBR, hlenR⟩
      exact (hV.internal_valid hisInt).acc_le a h2 (by change pfxDeg m < a; omega)
  · refine Or.inr ⟨fun hV => hnAllSlots fun q hqm => ?_, rgR, hs123.trans hrunR, hBR, hlenR⟩
    have hInt := hV.internal_valid hisInt
    refine ⟨hInt.child_unique q hqm, hInt.child_depth q hqm, fun ⟨r, hrq, hrf⟩ => ?_⟩
    have hdown : ∀ k, r + k < m → slotAny (r + k) = false := by
      intro k
      induction k with
      | zero =>
        intro _
        exact hrf
      | succ k ihk =>
        intro hlt
        cases hsa : slotAny (r + (k + 1)) with
        | false => rfl
        | true =>
          obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
          obtain ⟨h', hh', ht'⟩ := hInt.child_prefix (r + k) (by omega)
            ⟨h, List.mem_range.mp hh, htr⟩
          have : slotAny (r + k) = true := List.any_eq_true.mpr ⟨h', List.mem_range.mpr hh', ht'⟩
          rw [ihk (by omega)] at this
          cases this
    have := hdown (q - r) (by omega)
    rwa [Nat.add_sub_cancel' hrq.le] at this

/-- Exact specification of `valCABlock` (`lblValCA → lblKSetup` or `lblRej`). -/
theorem reaches_valCA (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hlenW : w.length = encodedLength d s m n out)
    (hm1B : m + 1 ≤ B)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    ((∀ g < s, ValidCAAt w d s m n out g) ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValCA, rg, cat⟩ ⟨lblKSetup, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg') ∨
    ((¬ ∀ g < s, ValidCAAt w d s m n out g) ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblValCA, rg, cat⟩ ⟨lblRej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30) := by
  have hdB : d ≤ B := by
    rw [← hS.r0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have hsB : s ≤ B := by
    rw [← hS.r1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have hmsB : m * s ≤ B := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have haccB : acceptOffset d s m n out ≤ B := by
        rw [← hS.r8, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hB _ (List.getElem_mem _)
      simp only [acceptOffset] at haccB
      have hle : m * s ≤ s * m * s :=
        (Nat.le_mul_of_pos_left (m * s) hs).trans_eq (Nat.mul_assoc s m s).symm
      omega
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := lblValCA) (lHead := lblValCA + 1) (lBody := lblValCA + 2)
    (lInc := lblValCA + 38) (lExit := lblKSetup) (lRej := lblRej) (idxReg := 22) (bound := s)
    (lhsE := reg 22) (rhsE := reg 1) (codeAt_sym_valCA c 0 (by decide))
    (codeAt_sym_valCA c 1 (by decide)) (codeAt_sym_valCA c 38 (by decide))
    (by simp) hsB
    (fun _ => SetupRegs d s m n out) (fun _ _ _ h => h.of_set (by decide))
    (fun _ _ _ h22 hS' => by simp only [eval_reg, h22, hS'.r1])
    (ValidCAAt w d s m n out) cat
    (fun g hg rgG hBG hlenG h22G hSG => by
      rcases symCvp_branch_isLeaf c hlenW hg (codeAt_sym_valCA c 2 (by decide))
          (codeAt_sym_valCA c 3 (by decide)) rgG cat hBG hlenG hSG h22G with
        ⟨his, hto4⟩ | ⟨hnis, hpre12⟩
      · -- Leaf-gate branch: verify all child and accepting-weight bits are `false`.
        have hVeq : ValidCAAt w d s m n out g ↔
            (∀ idx < m * s, w.getD (offC + g * m * s + idx) false = false) ∧
            (∀ a < m + 1, w.getD (offA + g * (m + 1) + a) false = false) := by
          constructor
          · intro hv
            have hL := hv.leaf_valid his
            refine ⟨fun idx hidx => ?_, hL.acc_zero⟩
            have hspos : 0 < s := by omega
            have hmpos : 0 < m := by
              by_contra h
              have hm0 : m = 0 := by omega
              simp [hm0] at hidx
            have hp : idx / s < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
            have hh : idx % s < s := Nat.mod_lt _ hspos
            have heq : offC + (g * m + idx / s) * s + idx % s = offC + g * m * s + idx := by
              have hdm := Nat.div_add_mod idx s
              rw [Nat.mul_comm] at hdm
              ring_nf
              omega
            rw [← heq]
            exact hL.child_zero _ hp _ hh
          · rintro ⟨hCh, hAcc⟩
            refine
              { leaf_valid := fun _ =>
                  { child_zero := fun p hp h hh => by
                      have hidx : p * s + h < m * s := by nlinarith
                      have heq : offC + (g * m + p) * s + h = offC + g * m * s + (p * s + h) := by
                        ring
                      rw [heq]
                      exact hCh _ hidx
                    acc_zero := hAcc }
                internal_valid := fun hInt =>
                  absurd his (isInternalBit_iff_not_isLeafBit.mp hInt) }
        have hzeroLoop : ∀ {l0 lExit bnd base : ℕ} {bndE addrE : Expr},
            (symCvpProgram c).instr l0 = .assign 23 (const 0) (l0 + 1) →
            (symCvpProgram c).instr (l0 + 1) = .lt (reg 23) bndE (l0 + 2) lExit →
            (symCvpProgram c).instr (l0 + 2) = .inRead addrE lblRej (l0 + 3) lblRej →
            (symCvpProgram c).instr (l0 + 3) = .assign 23 (add (reg 23) (const 1)) (l0 + 1) →
            bnd ≤ B → (∀ i < bnd, base + i < w.length) →
            (∀ rg', SetupRegs d s m n out rg' → rg'.getD 22 0 = g → bndE.eval rg' = bnd) →
            (∀ rg' i, SetupRegs d s m n out rg' → rg'.getD 22 0 = g → rg'.getD 23 0 = i →
              addrE.eval rg' = base + i) →
            ∀ rg0, (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 →
              SetupRegs d s m n out rg0 → rg0.getD 22 0 = g →
            ((∀ i < bnd, w.getD (base + i) false = false) ∧ ∃ rg1,
                (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                  ⟨l0, rg0, cat⟩ ⟨lExit, rg1, cat⟩ ∧
                (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧
                SetupRegs d s m n out rg1 ∧ rg1.getD 22 0 = g) ∨
            ((¬ ∀ i < bnd, w.getD (base + i) false = false) ∧ ∃ rgR,
                (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                  ⟨l0, rg0, cat⟩ ⟨lblRej, rgR, cat⟩ ∧
                (∀ x ∈ rgR, x ≤ B) ∧ rgR.length = 30) := by
          intro l0 lExit bnd base bndE addrE hi0 hi1 hi2 hi3 hbB hltA hbEv haEv rg0 hB0 hlen0
            hS0 h220
          exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
            (lInit := l0) (lHead := l0 + 1) (lBody := l0 + 2) (lInc := l0 + 3) (lExit := lExit)
            (lRej := lblRej) (idxReg := 23) (bound := bnd) (lhsE := reg 23) (rhsE := bndE)
            hi0 hi1 hi3 (by simp) hbB
            (fun _ rg' => SetupRegs d s m n out rg' ∧ rg'.getD 22 0 = g)
            (fun _ _ _ ⟨h1, h2⟩ => ⟨h1.of_set (by decide), (getD_set_ne (by decide)).trans h2⟩)
            (fun _ _ rg' h23 ⟨h1, h2⟩ => by simp only [eval_reg, h23, hbEv rg' h1 h2])
            (fun i => w.getD (base + i) false = false) cat
            (fun i hi rgI hBI hlenI h23I ⟨hSI, h22I⟩ => by
              have hltW := hltA i hi
              have hs := Reaches.inRead (w := w) (cat := cat) hBI hlenI hi2
              rw [haEv rgI i hSI h22I h23I, List.getElem?_eq_getElem hltW] at hs
              cases hb : w[base + i]'hltW with
              | false =>
                simp only [hb] at hs
                exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltW, hb], rgI, hs, hBI, hlenI,
                  h23I, hSI, h22I⟩
              | true =>
                simp only [hb] at hs
                exact Or.inr ⟨by simp [List.getD_eq_getElem?_getD, hltW, hb], rgI, hs, hBI, hlenI⟩)
            rg0 hB0 hlen0 ⟨hS0, h220⟩
        rcases hzeroLoop (l0 := lblValCA + 4) (lExit := lblValCA + 8) (bnd := m * s)
            (base := offC + g * m * s) (codeAt_sym_valCA c 4 (by decide))
            (codeAt_sym_valCA c 5 (by decide)) (codeAt_sym_valCA c 6 (by decide))
            (codeAt_sym_valCA c 7 (by decide)) hmsB
            (fun idx hidx => by
              rw [hlenW]
              simp only [encodedLength, inputOffset, acceptOffset, offC]
              stride_omega)
            (fun rg' h1 _ => by simp only [eval_mul, eval_reg, h1.r2, h1.r1])
            (fun rg' i h1 h22 h23 => h1.eval_childFlatAddr h22 h23)
            rgG hBG hlenG hSG h22G with
          ⟨hCh0, rg8, hrun8, hB8, hlen8, hS8, h228⟩ | ⟨hnCh0, rgR, hrunR, hBR, hlenR⟩
        · rcases hzeroLoop (l0 := lblValCA + 8) (lExit := lblValCA + 38) (bnd := m + 1)
              (base := offA + g * (m + 1)) (codeAt_sym_valCA c 8 (by decide))
              (codeAt_sym_valCA c 9 (by decide)) (codeAt_sym_valCA c 10 (by decide))
              (codeAt_sym_valCA c 11 (by decide)) hm1B
              (fun a ha => by
                rw [hlenW]
                simp only [encodedLength, inputOffset, offA]
                stride_omega)
              (fun rg' h1 _ => by simp only [eval_add, eval_reg, eval_const, h1.r2])
              (fun rg' a h1 h22 h23 => h1.eval_acceptAddr h22 h23)
              rg8 hB8 hlen8 hS8 h228 with
            ⟨hAcc0, rgE, hrunE, hBE, hlenE, hSE, h22E⟩ | ⟨hnAcc0, rgR, hrunR, hBR, hlenR⟩
          · exact Or.inl ⟨hVeq.mpr ⟨hCh0, hAcc0⟩, rgE, (hto4.trans hrun8).trans hrunE, hBE, hlenE,
              h22E, hSE⟩
          · exact Or.inr ⟨fun h => hnAcc0 (hVeq.mp h).2, rgR, (hto4.trans hrun8).trans hrunR, hBR,
              hlenR⟩
        · exact Or.inr ⟨fun h => hnCh0 (hVeq.mp h).1, rgR, hto4.trans hrunR, hBR, hlenR⟩
      · -- Internal-gate branch: delegate to `reaches_valCA_internal`.
        rcases reaches_valCA_internal c hlenW hdB hsB hm1B hg hnis rgG cat hBG hlenG h22G hSG with
          ⟨hOk, rg38, hrun38, hB38, hlen38, h2238, hS38⟩ | ⟨hnOk, rgR, hrunR, hBR, hlenR⟩
        · exact Or.inl ⟨hOk, rg38, hpre12.trans hrun38, hB38, hlen38, h2238, hS38⟩
        · exact Or.inr ⟨hnOk, rgR, hpre12.trans hrunR, hBR, hlenR⟩)
    rg hB hlen hS

/-- `kSetupBlock`: computes `r11 = Nat.log 2 m + 1`, `r12 = 2 ^ (Nat.log 2 m + 1)`, preserving
`r0..r10`. -/
theorem reaches_kSetup (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (h2kB : 2 ^ (Nat.log 2 m + 1) ≤ B)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨lblKSetup, rg, cat⟩ ⟨lblDriver, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg' ∧
      rg'.getD 11 0 = Nat.log 2 m + 1 ∧ rg'.getD 12 0 = 2 ^ (Nat.log 2 m + 1) := by
  have hkB : Nat.log 2 m + 1 ≤ B := Nat.lt_two_pow_self.le.trans h2kB
  have h2B : 2 ≤ B :=
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le _))).trans h2kB
  obtain ⟨hs01, hB2, hlen2, h2_ne, h2_11, h2_12⟩ := Reaches.assign_pair (w := w) (cat := cat)
    (v₁ := 1) (v₂ := 2) hB hlen (codeAt_sym_kSetup c 0 (by decide))
    (codeAt_sym_kSetup c 1 (by decide)) rfl (by omega) rfl h2B
  obtain ⟨rg', htail, hB', hlen', hpres', h11', h12'⟩ := reaches_pow2_loop c
    (targetReg := 2) (cntReg := 11) (powReg := 12) (val := m) (baseCnt := 1) (steps := Nat.log 2 m)
    (codeAt_sym_kSetup c 2 (by decide)) (codeAt_sym_kSetup c 3 (by decide))
    (codeAt_sym_kSetup c 4 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j hj => by
      have hmne : m ≠ 0 := by
        rintro rfl
        simp at hj
      nat_log)
    (Nat.lt_pow_succ_log_self (by decide) m) (by omega) h2kB
    ((rg.set 11 1).set 12 2) cat hB2 hlen2
    ((h2_ne 2 (by decide) (by decide)).trans hS.r2)
    (h2_11 (by decide) (by simp)) (h2_12 (by simp))
  exact ⟨rg', hs01.trans htail, hB', hlen',
    hS.of_eq le_rfl fun i hi =>
      (hpres' i (by omega) (by omega)).trans (h2_ne i (by omega) (by omega)),
    Nat.add_comm 1 _ ▸ h11', h12'⟩

end Cslib.Complexity.SymCircuitValue
