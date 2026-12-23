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

Validation phases bundle register bounds, length, and `SetupRegs` into `VState` and compose through
the rejecting-run contract `VRun` (`VRun.ok`, `VRun.rej`, `VRun.prepend`, `VRun.iff`, `VRun.trans`,
`VRun.step_lt_true`, `VRun.step_lt_false`, `VRun.step_inRead`, `VRun.step_assign`) together with
shared loop combinators (`valLoop`, `valGateLoop`, `zeroCheckLoop`, `symCvp_branch_isLeaf`).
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

theorem symCvp_poly_bounds {c L : ℕ} :
    (L + 1) ^ 2 ≤ symCvpBound c L ∧
      (L + 1) * (L + 1) ≤ symCvpBound c L ∧
      L + 1 ≤ symCvpBound c L := by
  have hB2 : (L + 1) ^ 2 ≤ symCvpBound c L := by
    unfold symCvpBound
    nat_log
  have hL2 : (L + 1) * (L + 1) ≤ symCvpBound c L := by simpa [sq] using hB2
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

/-! ### Validation state, rejecting-run contract `VRun`, and loop combinators -/

section ValidationPlumbing

attribute [-simp] List.getD_eq_getElem?_getD

private structure VState (B d s m n out : ℕ) (rg : List ℕ) : Prop where
  regs_le : ∀ x ∈ rg, x ≤ B
  regs_len : rg.length = 30
  setup : SetupRegs d s m n out rg

private abbrev VRun (c : ℕ) (w cat : List Bool) (B l₀ lExit : ℕ) (rg : List ℕ)
    (Q : Prop) (Post : List ℕ → Prop) : Prop :=
  (Q ∧ ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
      ⟨l₀, rg, cat⟩ ⟨lExit, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ Post rg') ∨
  (¬ Q ∧ ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
      ⟨l₀, rg, cat⟩ ⟨lblRej, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30)

private theorem VRun.ok {c B l : ℕ} {w cat : List Bool} {rg : List ℕ}
    {Q : Prop} {Post : List ℕ → Prop}
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hq : Q) (hp : Post rg) :
    VRun c w cat B l l rg Q Post :=
  Or.inl ⟨hq, rg, .refl _, hB, hlen, hp⟩

private theorem VRun.rej {c B lExit : ℕ} {w cat : List Bool} {rg : List ℕ}
    {Q : Prop} {Post : List ℕ → Prop}
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hnq : ¬ Q) :
    VRun c w cat B lblRej lExit rg Q Post :=
  Or.inr ⟨hnq, rg, .refl _, hB, hlen⟩

private theorem VRun.prepend {c B l₀ l₁ lExit : ℕ} {w cat : List Bool} {rg₀ rg₁ : List ℕ}
    {Q : Prop} {Post : List ℕ → Prop}
    (hpre : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨l₀, rg₀, cat⟩ ⟨l₁, rg₁, cat⟩)
    (h : VRun c w cat B l₁ lExit rg₁ Q Post) : VRun c w cat B l₀ lExit rg₀ Q Post :=
  h.elim (fun ⟨hq, rg', hr, hrest⟩ => Or.inl ⟨hq, rg', hpre.trans hr, hrest⟩)
    (fun ⟨hnq, rg', hr, hrest⟩ => Or.inr ⟨hnq, rg', hpre.trans hr, hrest⟩)

private theorem VRun.iff {c B l₀ lExit : ℕ} {w cat : List Bool} {rg : List ℕ}
    {Q Q' : Prop} {Post : List ℕ → Prop} (hiff : Q ↔ Q')
    (h : VRun c w cat B l₀ lExit rg Q Post) : VRun c w cat B l₀ lExit rg Q' Post :=
  h.elim (fun ⟨hq, hr⟩ => Or.inl ⟨hiff.mp hq, hr⟩)
    (fun ⟨hnq, hr⟩ => Or.inr ⟨fun hq' => hnq (hiff.mpr hq'), hr⟩)

private theorem VRun.trans {c B l₀ l₁ l₂ : ℕ} {w cat : List Bool} {rg₀ : List ℕ}
    {Q₁ Q₂ : Prop} {P₁ P₂ : List ℕ → Prop}
    (h₁ : VRun c w cat B l₀ l₁ rg₀ Q₁ P₁)
    (h₂ : Q₁ → ∀ rg₁, (∀ x ∈ rg₁, x ≤ B) → rg₁.length = 30 → P₁ rg₁ →
      VRun c w cat B l₁ l₂ rg₁ Q₂ P₂) :
    VRun c w cat B l₀ l₂ rg₀ (Q₁ ∧ Q₂) P₂ :=
  h₁.elim
    (fun ⟨hq1, rg₁, hr1, hB1, hlen1, hp1⟩ =>
      (h₂ hq1 rg₁ hB1 hlen1 hp1).elim
        (fun ⟨hq2, rg₂, hr2, hrest⟩ => Or.inl ⟨⟨hq1, hq2⟩, rg₂, hr1.trans hr2, hrest⟩)
        (fun ⟨hnq2, rg₂, hr2, hrest⟩ => Or.inr ⟨fun h => hnq2 h.2, rg₂, hr1.trans hr2, hrest⟩))
    (fun ⟨hnq1, rgR, hrR, hrest⟩ => Or.inr ⟨fun h => hnq1 h.1, rgR, hrR, hrest⟩)

private theorem step_inRead_bit (c : ℕ) (w cat : List Bool) {B l lt lf lo idx : ℕ}
    {addrE : Expr} {rg : List ℕ} {b : Bool}
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hi : (symCvpProgram c).instr l = .inRead addrE lt lf lo)
    (heval : addrE.eval rg = idx) (hlt : idx < w.length) (hb : w.getD idx false = b) :
    (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨l, rg, cat⟩
      ⟨if b then lt else lf, rg, cat⟩ := by
  have hs := Reaches.inRead (w := w) (cat := cat) hB hlen hi
  rw [heval, List.getElem?_eq_getElem hlt] at hs
  have hget : w[idx]'hlt = b := by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hb
  rw [hget] at hs
  cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hs

private theorem step_lt_true (c : ℕ) (w cat : List Bool) {B l lt lf : ℕ}
    {lhsE rhsE : Expr} {rg : List ℕ} (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hi : (symCvpProgram c).instr l = .lt lhsE rhsE lt lf) (hq : lhsE.eval rg < rhsE.eval rg) :
    (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨l, rg, cat⟩ ⟨lt, rg, cat⟩ := by
  simpa only [hq, ↓reduceIte] using Reaches.lt (w := w) (cat := cat) hB hlen hi

private theorem step_lt_false (c : ℕ) (w cat : List Bool) {B l lt lf : ℕ}
    {lhsE rhsE : Expr} {rg : List ℕ} (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hi : (symCvpProgram c).instr l = .lt lhsE rhsE lt lf) (hq : ¬ lhsE.eval rg < rhsE.eval rg) :
    (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨l, rg, cat⟩ ⟨lf, rg, cat⟩ := by
  simpa only [hq, ↓reduceIte] using Reaches.lt (w := w) (cat := cat) hB hlen hi

private theorem VRun.step_inRead {c B d s m n out l lt lf lo lExit idx : ℕ} {w cat : List Bool}
    {addrE : Expr} {rg : List ℕ} {b : Bool} {Q : Prop} {Post : List ℕ → Prop}
    (hV : VState B d s m n out rg) (hi : (symCvpProgram c).instr l = .inRead addrE lt lf lo)
    (heval : addrE.eval rg = idx) (hlt : idx < w.length) (hb : w.getD idx false = b)
    (hnext : VRun c w cat B (if b then lt else lf) lExit rg Q Post) :
    VRun c w cat B l lExit rg Q Post :=
  VRun.prepend (step_inRead_bit c w cat hV.regs_le hV.regs_len hi heval hlt hb) hnext

private theorem VRun.step_lt_true {c B d s m n out l lt lf lExit : ℕ} {w cat : List Bool}
    {lhsE rhsE : Expr} {rg : List ℕ} {Q : Prop} {Post : List ℕ → Prop}
    (hV : VState B d s m n out rg) (hi : (symCvpProgram c).instr l = .lt lhsE rhsE lt lf)
    (hq : lhsE.eval rg < rhsE.eval rg) (hnext : VRun c w cat B lt lExit rg Q Post) :
    VRun c w cat B l lExit rg Q Post :=
  VRun.prepend (SymCircuitValue.step_lt_true c w cat hV.regs_le hV.regs_len hi hq) hnext

private theorem VRun.step_lt_false {c B d s m n out l lt lf lExit : ℕ} {w cat : List Bool}
    {lhsE rhsE : Expr} {rg : List ℕ} {Q : Prop} {Post : List ℕ → Prop}
    (hV : VState B d s m n out rg) (hi : (symCvpProgram c).instr l = .lt lhsE rhsE lt lf)
    (hq : ¬ lhsE.eval rg < rhsE.eval rg) (hnext : VRun c w cat B lf lExit rg Q Post) :
    VRun c w cat B l lExit rg Q Post :=
  VRun.prepend (SymCircuitValue.step_lt_false c w cat hV.regs_le hV.regs_len hi hq) hnext

private theorem VRun.step_assign {c B d s m n out l r v l' lExit : ℕ} {w cat : List Bool}
    {e : Expr} {rg : List ℕ} {Q : Prop} {Post : List ℕ → Prop}
    (hV : VState B d s m n out rg) (hi : (symCvpProgram c).instr l = .assign r e l')
    (he : e.eval rg = v) (hvB : v ≤ B) (h11 : 11 ≤ r)
    (hnext : VState B d s m n out (rg.set r v) →
      (∀ i ≠ r, (rg.set r v).getD i 0 = rg.getD i 0) → (r < 30 → (rg.set r v).getD r 0 = v) →
      VRun c w cat B l' lExit (rg.set r v) Q Post) :
    VRun c w cat B l lExit rg Q Post := by
  obtain ⟨hs, hB1, hlen1, hne1, hr1⟩ :=
    Reaches.assign_bound (w := w) (cat := cat) (v := v) hV.regs_le hV.regs_len hi he hvB
  exact VRun.prepend hs (hnext ⟨hB1, hlen1, hV.setup.of_set h11⟩ hne1 fun hr => hr1 hr)

private theorem valLoop (c : ℕ) (w cat : List Bool)
    {B d s m n out lInit lHead lBody lInc lExit idxReg bound : ℕ} {lhsE rhsE : Expr}
    (Inv : ℕ → List ℕ → Prop) (P : ℕ → Prop)
    (hiInit : (symCvpProgram c).instr lInit = .assign idxReg (const 0) lHead)
    (hiHead : (symCvpProgram c).instr lHead = .lt lhsE rhsE lBody lExit)
    (hiInc : (symCvpProgram c).instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (h11 : 11 ≤ idxReg) (hidx : idxReg < 30) (hbnd : bound ≤ B)
    (hpres : ∀ i v rg, Inv i rg → Inv i (rg.set idxReg v))
    (hcond : ∀ i ≤ bound, ∀ rg, rg.getD idxReg 0 = i → SetupRegs d s m n out rg → Inv i rg →
      (lhsE.eval rg < rhsE.eval rg ↔ i < bound))
    (hbody : ∀ i < bound, ∀ rg, VState B d s m n out rg → rg.getD idxReg 0 = i → Inv i rg →
      VRun c w cat B lBody lInc rg (P i)
        (fun rg1 => rg1.getD idxReg 0 = i ∧ SetupRegs d s m n out rg1 ∧ Inv (i + 1) rg1))
    {rg0 : List ℕ} (hV0 : VState B d s m n out rg0) (hI0 : Inv 0 rg0) :
    VRun c w cat B lInit lExit rg0 (∀ i < bound, P i)
      (fun rg1 => SetupRegs d s m n out rg1 ∧ Inv bound rg1) :=
  Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := lInit) (lHead := lHead) (lBody := lBody) (lInc := lInc) (lExit := lExit)
    (lRej := lblRej) (idxReg := idxReg) (bound := bound) (lhsE := lhsE) (rhsE := rhsE)
    hiInit hiHead hiInc (by simpa using hidx) hbnd
    (fun i rg => SetupRegs d s m n out rg ∧ Inv i rg)
    (fun j _ rg ⟨hS, hI⟩ => ⟨hS.of_set h11, hpres j j rg hI⟩)
    (fun i hi rg hidxI ⟨hS, hI⟩ => hcond i hi rg hidxI hS hI) P cat
    (fun i hi rg hB hlen hidxI ⟨hS, hI⟩ => hbody i hi rg ⟨hB, hlen, hS⟩ hidxI hI)
    rg0 hV0.regs_le hV0.regs_len ⟨hV0.setup, hI0⟩

private theorem valGateLoop (c : ℕ) (w cat : List Bool)
    {B d s m n out lInit lInc lExit : ℕ} {P : ℕ → Prop}
    (hiInit : (symCvpProgram c).instr lInit = .assign 22 (const 0) (lInit + 1))
    (hiHead : (symCvpProgram c).instr (lInit + 1) = .lt (reg 22) (reg 1) (lInit + 2) lExit)
    (hiInc : (symCvpProgram c).instr lInc = .assign 22 (add (reg 22) (const 1)) (lInit + 1))
    {rg : List ℕ} (hV : VState B d s m n out rg)
    (hbody : ∀ g < s, ∀ rgG, VState B d s m n out rgG → rgG.getD 22 0 = g →
      VRun c w cat B (lInit + 2) lInc rgG (P g)
        (fun rg1 => rg1.getD 22 0 = g ∧ SetupRegs d s m n out rg1)) :
    VRun c w cat B lInit lExit rg (∀ g < s, P g) (SetupRegs d s m n out) :=
  (valLoop c w cat (fun _ _ => True) P hiInit hiHead hiInc (by decide) (by decide)
    (hV.setup.r1 ▸ List.getD_le_of_forall_le hV.regs_le 1) (fun _ _ _ _ => trivial)
    (fun _ _ _ h22 hS _ => by simp [h22, hS.r1])
    (fun g hg rgG hVG h22G _ => (hbody g hg rgG hVG h22G).elim
      (fun ⟨h1, rg1, hr1, hB1, hlen1, h221, hS1⟩ =>
        Or.inl ⟨h1, rg1, hr1, hB1, hlen1, h221, hS1, trivial⟩) Or.inr) hV trivial).elim
    (fun ⟨h1, rg1, hr1, hB1, hlen1, hS1, _⟩ => Or.inl ⟨h1, rg1, hr1, hB1, hlen1, hS1⟩) Or.inr

private theorem zeroCheckLoop (c : ℕ) (w cat : List Bool)
    {B d s m n out g l0 lExit idxReg k bnd base : ℕ} {initE bndE addrE : Expr}
    (hi0 : (symCvpProgram c).instr l0 = .assign idxReg initE (l0 + 1))
    (hi1 : (symCvpProgram c).instr (l0 + 1) = .lt (reg idxReg) bndE (l0 + 2) lExit)
    (hi2 : (symCvpProgram c).instr (l0 + 2) = .inRead addrE lblRej (l0 + 3) lblRej)
    (hi3 : (symCvpProgram c).instr (l0 + 3) = .assign idxReg (add (reg idxReg) (const 1)) (l0 + 1))
    (hidx_ge : 23 ≤ idxReg) (hidx_lt : idxReg < 30) (hkb : k ≤ bnd) (hbB : bnd ≤ B)
    (hltA : ∀ i < bnd, base + i < w.length)
    (hbEv : ∀ rg', SetupRegs d s m n out rg' → rg'.getD 22 0 = g → bndE.eval rg' = bnd)
    (haEv : ∀ rg' i, SetupRegs d s m n out rg' → rg'.getD 22 0 = g → rg'.getD idxReg 0 = i →
      addrE.eval rg' = base + i)
    {rg0 : List ℕ} (hV0 : VState B d s m n out rg0) (hinit : initE.eval rg0 = k)
    (h220 : rg0.getD 22 0 = g) :
    VRun c w cat B l0 lExit rg0
      (∀ i, k ≤ i → i < bnd → w.getD (base + i) false = false)
      (fun rg1 => rg1.getD 22 0 = g ∧ SetupRegs d s m n out rg1) :=
  VRun.step_assign hV0 hi0 hinit (hkb.trans hbB) (by omega) fun hV1 hne1 hself1 =>
    Reaches.forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
      (lHead := l0 + 1) (lBody := l0 + 2) (lInc := l0 + 3) (lExit := lExit) (lRej := lblRej)
      (idxReg := idxReg) (bound := bnd) (k := k) (lhsE := reg idxReg) (rhsE := bndE)
      hi1 hi3 (by simpa using hidx_lt) hbB hkb
      (fun _ rg' => rg'.getD 22 0 = g ∧ SetupRegs d s m n out rg')
      (fun _ _ _ _ ⟨h2, h1⟩ => ⟨(getD_set_ne (by omega)).trans h2, h1.of_set (by omega)⟩)
      (fun _ _ _ rg' hidx ⟨h2, h1⟩ => by simp [hidx, hbEv rg' h1 h2])
      (fun i => w.getD (base + i) false = false) cat
      (fun i _ hi rgI hBI hlenI hidxI ⟨h22I, hSI⟩ => by
        let hVI : VState B d s m n out rgI := ⟨hBI, hlenI, hSI⟩
        cases hb : w.getD (base + i) false with
        | false =>
          exact VRun.step_inRead hVI hi2 (haEv rgI i hSI h22I hidxI) (hltA i hi) hb
            (VRun.ok hBI hlenI rfl ⟨hidxI, h22I, hSI⟩)
        | true =>
          exact VRun.step_inRead hVI hi2 (haEv rgI i hSI h22I hidxI) (hltA i hi) hb
            (VRun.rej hBI hlenI Bool.true_eq_false.mp))
      (rg0.set idxReg k) hV1.regs_le hV1.regs_len (hself1 hidx_lt)
      ⟨(hne1 22 (by omega)).trans h220, hV1.setup⟩

/-! ### Header parsing and setup (`hdrBlock` + `setupBlock`) -/

private theorem reaches_setup_after_hdr (c : ℕ) {w τ : List Bool} {d s m n out : ℕ}
    (hhdr_le : depthOffset d s m n out ≤ w.length)
    (hhdr_eq : w.take (depthOffset d s m n out) = SymCircuitValueInstance.headerBits d s m n out)
    (huniq_hdr : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
      d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out)
    (rH' : List ℕ) (hBout' : ∀ x ∈ rH', x ≤ symCvpBound c w.length) (hlenH' : rH'.length = 30)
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
  let L := w.length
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
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lblSetup, rH', τ⟩ cEnd ∧
          ValidHaltCfg c B τ false cEnd := by
    intro rgR hBR hlenR htoRej hnot
    obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
    refine ⟨?_, cEnd, htoRej.trans hEnd, hrest⟩
    rintro ⟨d', s', m', n', out', hv⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
    exact hnot hv
  by_cases hout_s : out < s
  · have hs0 := step_lt_true c w τ hBout' hlenH' (codeAt_sym_setup c 0 (by decide : 0 < 15))
      (by simp [hH4', hH1', hout_s])
    have hhdr' : d + s + m + n + out + 5 ≤ L := hhdr_le
    have hB3 : (L + 1) ^ 3 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    have htot_B : tot ≤ B := by
      have hsd : s * d ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
      have hsn : s * (n + 2) ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
      have hsms : s * m * s ≤ L * L * L :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hsm1 : s * (m + 1) ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
      have hcube : L * L * L + 3 * (L * L) + 2 * L ≤ (L + 1) ^ 3 := by
        have h : (L + 1) ^ 3 = L * L * L + 3 * (L * L) + 3 * L + 1 := by ring
        omega
      have htot_le : tot ≤ L * L * L + 3 * (L * L) + 2 * L := by
        simp only [tot, encodedLength, inputOffset, acceptOffset, childOffset, leafOffset,
          depthOffset]
        omega
      exact (htot_le.trans hcube).trans hB3
    have hoff_B : hdr ≤ B ∧ offL ≤ B ∧ offC ≤ B ∧ offA ≤ B ∧ offI ≤ B := by
      simp only [tot, offI, offA, offC, offL, hdr, encodedLength, inputOffset, acceptOffset,
        childOffset, leafOffset] at htot_B ⊢
      omega
    have h2LB : 2 * L ≤ B := by
      have h1 : 2 * (L + 1) ≤ (L + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
      exact (by omega : 2 * L ≤ (L + 1) ^ 2).trans (symCvp_poly_bounds (c := c) (L := L)).1
    have hstep {l r v : ℕ} {e : Expr} {rg : List ℕ}
        (hB : ∀ x ∈ rg, x ≤ B) (hl : rg.length = 30)
        (hi : (symCvpProgram c).instr l = .assign r e (l + 1)) (he : e.eval rg = v) (hv : v ≤ B) :
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨l, rg, τ⟩ ⟨l + 1, rg.set r v, τ⟩ ∧
        (∀ x ∈ rg.set r v, x ≤ B) ∧ (rg.set r v).length = 30 := by
      obtain ⟨hs, hB', hl', _, _⟩ := Reaches.assign_bound (w := w) (cat := τ) hB hl hi he hv
      exact ⟨hs, hB', hl'⟩
    set r5 := rH'.set 5 hdr
    set r6 := r5.set 6 offL
    set r7 := r6.set 7 offC
    set r8 := r7.set 8 offA
    set r9 := r8.set 9 offI
    set r10 := r9.set 10 tot
    have ⟨hs1, hB5, hlen5⟩ := hstep hBout' hlenH' (codeAt_sym_setup c 1 (by decide : 1 < 15))
      (by simp [hH0', hH1', hH2', hH3', hH4', hdr, depthOffset]) hoff_B.1
    have ⟨hs2, hB6, hlen6⟩ := hstep hB5 hlen5 (codeAt_sym_setup c 2 (by decide : 2 < 15))
      (by simp [hlenH', getD_set_self, getD_set_ne, hH0', hH1', offL, hdr, leafOffset]) hoff_B.2.1
    have ⟨hs3, hB7, hlen7⟩ := hstep hB6 hlen6 (codeAt_sym_setup c 3 (by decide : 3 < 15))
      (by simp [hlenH', getD_set_self, getD_set_ne, hH1', hH3', offC, offL, childOffset])
      hoff_B.2.2.1
    have ⟨hs4, hB8, hlen8⟩ := hstep hB7 hlen7 (codeAt_sym_setup c 4 (by decide : 4 < 15))
      (by simp [hlenH', getD_set_self, getD_set_ne, hH1', hH2', offA, offC, acceptOffset])
      hoff_B.2.2.2.1
    have ⟨hs5, hB9, hlen9⟩ := hstep hB8 hlen8 (codeAt_sym_setup c 5 (by decide : 5 < 15))
      (by simp [hlenH', getD_set_self, getD_set_ne, hH1', hH2', offI, offA, inputOffset])
      hoff_B.2.2.2.2
    have ⟨hs6, hB10, hlen10⟩ := hstep hB9 hlen9 (codeAt_sym_setup c 6 (by decide : 6 < 15))
      (by simp [hlenH', getD_set_self, getD_set_ne, hH3', tot, offI, encodedLength]) htot_B
    have hSr10 : SetupRegs d s m n out r10 :=
      { r0 := by simp [r10, r9, r8, r7, r6, r5, getD_set_ne, hH0']
        r1 := by simp [r10, r9, r8, r7, r6, r5, getD_set_ne, hH1']
        r2 := by simp [r10, r9, r8, r7, r6, r5, getD_set_ne, hH2']
        r3 := by simp [r10, r9, r8, r7, r6, r5, getD_set_ne, hH3']
        r4 := by simp [r10, r9, r8, r7, r6, r5, getD_set_ne, hH4']
        r5 := by simp [r10, r9, r8, r7, r6, r5, hlenH', getD_set_self, getD_set_ne, hdr]
        r6 := by simp [r10, r9, r8, r7, r6, r5, hlenH', getD_set_self, getD_set_ne, offL]
        r7 := by simp [r10, r9, r8, r7, r6, r5, hlenH', getD_set_self, getD_set_ne, offC]
        r8 := by simp [r10, r9, r8, r7, r6, r5, hlenH', getD_set_self, getD_set_ne, offA]
        r9 := by simp [r10, r9, r8, r7, r6, r5, hlenH', getD_set_self, getD_set_ne, offI]
        r10 := by simp [r10, r9, r8, r7, r6, r5, hlenH', getD_set_self, tot] }
    have hrun_off := (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
    have htot_pos : 1 ≤ tot := by
      simp only [tot, encodedLength, inputOffset, acceptOffset, childOffset, leafOffset,
        depthOffset]
      omega
    by_cases hlen_le : tot ≤ w.length
    · have hs7' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lblSetup + 7, r10, τ⟩ ⟨lblSetup + 8, r10, τ⟩ := by
        simpa only [ite_self] using step_inRead_bit c w τ (idx := tot - 1) hB10 hlen10
          (codeAt_sym_setup c 7 (by decide : 7 < 15)) (congrArg (· - 1) hSr10.r10) (by omega) rfl
      by_cases hlen_eq : w.length = tot
      · have hs8 := Reaches.inRead (w := w) (cat := τ) hB10 hlen10
          (codeAt_sym_setup c 8 (by decide : 8 < 15))
        rw [show (reg 10).eval r10 = tot from hSr10.r10, List.getElem?_eq_none (by omega)] at hs8
        obtain ⟨hs910, hBB, hlenB, hneB, hB22, hB23⟩ := Reaches.assign_pair (w := w) (cat := τ)
          (v₁ := 0) (v₂ := 2) hB10 hlen10 (codeAt_sym_setup c 9 (by decide : 9 < 15))
          (codeAt_sym_setup c 10 (by decide : 10 < 15)) rfl (Nat.zero_le _) rfl (by omega)
        have hpow_le : ∀ j < Nat.log2 L, 2 ^ (j + 1) ≤ L := fun j hj =>
          (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.log2_self_le (by omega))
        have hpowB : 2 ^ (Nat.log2 L + 1) ≤ B := by
          rw [pow_succ']
          exact (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))).trans h2LB
        obtain ⟨rLg, hlgRun, hBLg, hlenLg, hLg_ne, hLg22, _⟩ := reaches_pow2_loop c
          (targetReg := 10) (cntReg := 22) (powReg := 23) (val := L) (baseCnt := 0)
          (steps := Nat.log2 L) (codeAt_sym_setup c 11 (by decide : 11 < 15))
          (codeAt_sym_setup c 12 (by decide : 12 < 15))
          (codeAt_sym_setup c 13 (by decide : 13 < 15)) (by decide) (by decide) (by decide)
          (by decide) (by decide) hpow_le Nat.lt_log2_self
          (by
            have : Nat.log2 L ≤ L :=
              (Nat.lt_two_pow_self (n := Nat.log2 L)).le.trans (Nat.log2_self_le (by omega))
            omega) hpowB
          ((r10.set 22 0).set 23 2) τ hBB hlenB
          ((hneB 10 (by decide) (by decide)).trans (hSr10.r10.trans hlen_eq.symm))
          (hB22 (by decide) (by simp)) (hB23 (by simp))
        have hSLg : SetupRegs d s m n out rLg := hSr10.of_eq (k := 22) (by decide) fun i hi =>
          (hLg_ne i (by omega) (by omega)).trans (hneB i (by omega) (by omega))
        simp only [Nat.zero_add] at hLg22
        have hpre14 := (((hrun_off.trans hs7').trans hs8).trans hs910).trans hlgRun
        by_cases hdcap : d ≤ c * (Nat.log2 L + 1)
        · exact Or.inl ⟨rLg, hpre14.trans (step_lt_false c w τ hBLg hlenLg
              (codeAt_sym_setup c 14 (by decide : 14 < 15)) (by simp [hLg22, hSLg.r0]; omega)),
            hBLg, hlenLg, hout_s, hlen_eq, hhdr_eq, hdcap, hSLg⟩
        · exact Or.inr (hrej hBLg hlenLg (hpre14.trans (step_lt_true c w τ hBLg hlenLg
              (codeAt_sym_setup c 14 (by decide : 14 < 15)) (by simp [hLg22, hSLg.r0]; omega)))
            fun hv => hdcap hv.depth_cap)
      · have hs8' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨lblSetup + 8, r10, τ⟩ ⟨lblRej, r10, τ⟩ := by
          simpa only [ite_self] using step_inRead_bit c w τ (idx := tot) hB10 hlen10
            (codeAt_sym_setup c 8 (by decide : 8 < 15)) hSr10.r10 (by omega) rfl
        exact Or.inr (hrej hB10 hlen10 ((hrun_off.trans hs7').trans hs8') fun hv =>
          hlen_eq hv.len_eq)
    · have hs7 := Reaches.inRead (w := w) (cat := τ) hB10 hlen10
        (codeAt_sym_setup c 7 (by decide : 7 < 15))
      rw [show (sub (reg 10) (const 1)).eval r10 = tot - 1 by simp [hSr10.r10, tot],
          List.getElem?_eq_none (by omega)] at hs7
      exact Or.inr (hrej hB10 hlen10 (hrun_off.trans hs7) fun hv => hlen_le hv.len_eq.symm.le)
  · exact Or.inr (hrej hBout' hlenH' (step_lt_false c w τ hBout' hlenH'
      (codeAt_sym_setup c 0 (by decide : 0 < 15)) (by simp [hH4', hH1', hout_s]))
      fun hv => hout_s hv.out_lt)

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
  have hLB : w.length ≤ B :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega) (w.length + 1))
  let r0 : List ℕ := List.replicate 30 0
  have hB0 : ∀ x ∈ r0, x ≤ B := fun x hx => (List.mem_replicate.mp hx).2 ▸ Nat.zero_le _
  have hlen0 : r0.length = 30 := List.length_replicate
  have hfail_hdr : ∀ {off : ℕ}, (w.take off).count false < 5 →
      (∀ t, off + t < w.length → w[off + t]? = some true) →
      ∀ d s m n out, ¬ ValidWord c w d s m n out := by
    intro off hcnt hall d s m n out hv
    have hdrop0 : (w.drop off).count false = 0 := List.count_eq_zero.mpr fun hmem => by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_drop] at hi
      have ht := hall i (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ht
      rw [List.getElem_drop] at hget
      exact Bool.false_ne_true (hget.symm.trans ht)
    have hw_lt : w.count false < 5 := by
      rw [← List.take_append_drop off w, List.count_append, hdrop0, Nat.add_zero]
      exact hcnt
    have hhdr5 : (w.take (depthOffset d s m n out)).count false = 5 := by
      rw [hv.hdr_eq]
      simp [SymCircuitValueInstance.headerBits, List.count_append, List.count_replicate]
    have : 5 ≤ w.count false := by
      rw [← List.take_append_drop (depthOffset d s m n out) w, List.count_append, hhdr5]
      omega
    omega
  have hparse : ∀ {dst lRead lInc lNext off : ℕ} {addrE : Expr} {rg : List ℕ} {pfx : List Bool}
      {P : Prop},
      (symCvpProgram c).instr lRead = .inRead addrE lInc lNext lblRej →
      (symCvpProgram c).instr lInc = .assign dst (add (reg dst) (const 1)) lRead →
      dst < 5 → (w.take off).count false = dst → w.take off = pfx →
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ((symCvpProgram c).initCfg τ) ⟨lRead, rg, τ⟩ →
      (∀ x ∈ rg, x ≤ B) → rg.length = 30 → rg.getD dst 0 = 0 →
      (∀ rg', (∀ j < dst, rg'.getD j 0 = rg.getD j 0) → addrE.eval rg' = off + rg'.getD dst 0) →
      (∀ u, off + u < w.length →
          w.take (off + u + 1) = pfx ++ (List.replicate u true ++ [false]) →
          (w.take (off + u + 1)).count false = dst + 1 →
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ((symCvpProgram c).initCfg τ) ⟨lNext, rg.set dst u, τ⟩ →
          (∀ x ∈ rg.set dst u, x ≤ B) → (rg.set dst u).length = 30 →
          P ∨ ((¬ ∃ d s m n out, ValidWord c w d s m n out) ∧
            ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ((symCvpProgram c).initCfg τ) cEnd ∧ ValidHaltCfg c B τ false cEnd)) →
      P ∨ ((¬ ∃ d s m n out, ValidWord c w d s m n out) ∧
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ((symCvpProgram c).initCfg τ) cEnd ∧ ValidHaltCfg c B τ false cEnd) := by
    intro dst lRead lInc lNext off addrE rg pfx P hRead hInc hdst hcnt hpfx hpre hBg hlenG h0
      hAddr hcont
    rcases Reaches.unaryRead (P := symCvpProgram c) (w := w) (B := B) hRead hInc
        (by simp; omega) (by omega)
        (fun rg' => ∀ j < dst, rg'.getD j 0 = rg.getD j 0)
        (fun rg' _ h j hj => (getD_set_ne (by omega)).trans (h j hj)) hAddr rg τ hBg hlenG h0
        (fun _ _ => rfl) with ⟨u, hu, hpt, hpf, hrun, hBu⟩ | ⟨hall, hrun, hBu⟩
    · have hseg : (w.drop off).take (u + 1) = List.replicate u true ++ [false] := by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
        simp only [List.length_take, List.length_drop] at h1
        rw [List.getElem_take, List.getElem_drop]
        by_cases hiu : i < u
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have hti := hpt i hiu
          rw [List.getElem?_eq_getElem (by omega)] at hti
          exact Option.some.inj hti
        · obtain rfl : i = u := by simp at h2; omega
          rw [List.getElem_append_right (by simp)]
          rw [List.getElem?_eq_getElem (by omega)] at hpf
          simpa using Option.some.inj hpf
      have htk : w.take (off + u + 1) = pfx ++ (List.replicate u true ++ [false]) := by
        rw [Nat.add_assoc, List.take_add, hpfx, hseg]
      have hcnt' : (w.take (off + u + 1)).count false = dst + 1 := by
        rw [Nat.add_assoc, List.take_add, List.count_append, hseg, hcnt]
        simp [List.count_append, List.count_replicate]
      exact hcont u hu htk hcnt' (hpre.trans hrun) hBu (by simp [hlenG])
    · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBu (by simp [hlenG])
      exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
        hfail_hdr (by omega) hall d' s' m' n' out' hv, cEnd, (hpre.trans hrun).trans hEnd, hrest⟩
  refine hparse (dst := 0) (off := 0) (pfx := []) (codeAt_sym_hdr c 0 (by decide))
    (codeAt_sym_hdr c 1 (by decide)) (by decide) (by simp) rfl (.refl _) hB0 hlen0
    (by simp [List.getD_eq_getElem?_getD]) (fun _ _ => by simp)
    fun d hdlt hp1 hc1 hrun1 hB1 hlen1 => ?_
  refine hparse (dst := 1) (off := d + 1) (codeAt_sym_hdr c 2 (by decide))
    (codeAt_sym_hdr c 3 (by decide)) (by decide) (by simpa using hc1) (by simpa using hp1)
    hrun1 hB1 hlen1 (by simp [List.getD_eq_getElem?_getD])
    (fun rg h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide)]
      simp [List.getD_eq_getElem?_getD])
    fun s hslt hp2 hc2 hrun2 hB2 hlen2 => ?_
  refine hparse (dst := 2) (off := d + s + 2) (codeAt_sym_hdr c 4 (by decide))
    (codeAt_sym_hdr c 5 (by decide)) (by decide)
    (by simpa only [Nat.add_right_comm d 1 s] using hc2)
    (by simpa only [Nat.add_right_comm d 1 s] using hp2) hrun2 hB2 hlen2
    (by simp [List.getD_eq_getElem?_getD])
    (fun rg h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide)]
      simp [List.getD_eq_getElem?_getD])
    fun m hmlt hp3 hc3 hrun3 hB3 hlen3 => ?_
  refine hparse (dst := 3) (off := d + s + m + 3) (codeAt_sym_hdr c 6 (by decide))
    (codeAt_sym_hdr c 7 (by decide)) (by decide)
    (by simpa only [Nat.add_right_comm (d + s) 2 m] using hc3)
    (by simpa only [Nat.add_right_comm (d + s) 2 m] using hp3) hrun3 hB3 hlen3
    (by simp [List.getD_eq_getElem?_getD])
    (fun rg h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
      simp [List.getD_eq_getElem?_getD])
    fun n hnlt hp4 hc4 hrun4 hB4 hlen4 => ?_
  refine hparse (dst := 4) (off := d + s + m + n + 4) (codeAt_sym_hdr c 8 (by decide))
    (codeAt_sym_hdr c 9 (by decide)) (by decide)
    (by simpa only [Nat.add_right_comm (d + s + m) 3 n] using hc4)
    (by simpa only [Nat.add_right_comm (d + s + m) 3 n] using hp4) hrun4 hB4 hlen4
    (by simp [List.getD_eq_getElem?_getD])
    (fun rg h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
        h 2 (by decide), h 3 (by decide)]
      simp [List.getD_eq_getElem?_getD])
    fun out houtlt hp5 _ hrun5 hB5 hlen5 => ?_
  have hhdr_eq : w.take (depthOffset d s m n out) =
      SymCircuitValueInstance.headerBits d s m n out := by
    have hlen_eq : depthOffset d s m n out = d + s + m + n + 4 + out + 1 := by
      simp only [depthOffset]
      omega
    rw [hlen_eq, hp5]
    simp [SymCircuitValueInstance.headerBits, List.append_assoc]
  exact (reaches_setup_after_hdr c (by simp only [depthOffset]; omega) hhdr_eq
      (fun _ _ _ _ _ hv => validWord_header_unique hhdr_eq hv) _ hB5 hlen5
      (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
      (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
      (by simp [List.getD_eq_getElem?_getD])).elim
    (fun ⟨rLg, hsetup, hrest⟩ => Or.inl ⟨rLg, d, s, m, n, out, hrun5.trans hsetup, hrest⟩)
    (fun ⟨hnv, cEnd, hsetup, hrest⟩ => Or.inr ⟨hnv, cEnd, hrun5.trans hsetup, hrest⟩)

/-! ### Structural validation blocks (`valDepth`, `valLeaf`, `valCA`, `kSetup`) -/

private theorem depth_addr_lt {w : List Bool} {d s m n out g j : ℕ}
    (hlenW : w.length = encodedLength d s m n out) (hg : g < s) (hj : j < d) :
    depthOffset d s m n out + g * d + j < w.length := by
  rw [hlenW]
  simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset]
  stride_omega

private theorem accept_addr_lt {w : List Bool} {d s m n out g : ℕ}
    (hlenW : w.length = encodedLength d s m n out) (hg : g < s) (a : ℕ) (ha : a < m + 1) :
    acceptOffset d s m n out + g * (m + 1) + a < w.length := by
  rw [hlenW]
  simp only [encodedLength, inputOffset]
  stride_omega

private theorem symCvp_branch_isLeaf (c : ℕ) {w : List Bool}
    {B d s m n out g lLt lRd lLeaf lInt lOob : ℕ}
    (hlenW : w.length = encodedLength d s m n out) (hg : g < s)
    (hiLt : (symCvpProgram c).instr lLt = .lt (const 0) (reg 0) lRd lLeaf)
    (hiRd : (symCvpProgram c).instr lRd =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) lInt lLeaf lOob)
    {rg : List ℕ} (ct : List Bool) (hV : VState B d s m n out rg) (h22 : rg.getD 22 0 = g) :
    (isLeafBit w d s m n out g ∧
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lLt, rg, ct⟩ ⟨lLeaf, rg, ct⟩) ∨
    (¬ isLeafBit w d s m n out g ∧
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lLt, rg, ct⟩ ⟨lInt, rg, ct⟩) := by
  rcases eq_or_ne d 0 with rfl | hdpos
  · exact Or.inl ⟨Or.inl rfl,
      step_lt_false c w ct hV.regs_le hV.regs_len hiLt (by simp [hV.setup.r0])⟩
  · have h0d : 0 < d := Nat.pos_of_ne_zero hdpos
    have hs0 := step_lt_true c w ct hV.regs_le hV.regs_len hiLt (by simp [hV.setup.r0, h0d])
    have hltW : depthOffset d s m n out + g * d < w.length :=
      Nat.add_zero _ ▸ depth_addr_lt hlenW hg h0d
    cases hb : w.getD (depthOffset d s m n out + g * d) false with
    | false => exact Or.inl ⟨Or.inr hb, hs0.trans (step_inRead_bit c w ct hV.regs_le hV.regs_len
        hiRd (hV.setup.eval_depthBase h22) hltW hb)⟩
    | true => exact Or.inr ⟨by simp [isLeafBit, hdpos, hb],
        hs0.trans (step_inRead_bit c w ct hV.regs_le hV.regs_len hiRd
          (hV.setup.eval_depthBase h22) hltW hb)⟩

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
  have hdB : d ≤ B := hS.r0 ▸ List.getD_le_of_forall_le hB 0
  let offD := depthOffset d s m n out
  exact valGateLoop c w cat (codeAt_sym_valDepth c 0 (by decide))
    (codeAt_sym_valDepth c 1 (by decide)) (codeAt_sym_valDepth c 7 (by decide)) ⟨hB, hlen, hS⟩
    fun g hg rgG hVG h22G =>
      (VRun.iff ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩ <|
        valLoop c w cat (bound := d - 1) (fun _ rg' => rg'.getD 22 0 = g)
          (fun j => w.getD (offD + g * d + (j + 1)) false = true →
            w.getD (offD + g * d + j) false = true)
          (codeAt_sym_valDepth c 2 (by decide)) (codeAt_sym_valDepth c 3 (by decide))
          (codeAt_sym_valDepth c 6 (by decide)) (by decide) (by decide) (by omega)
          (fun _ _ _ h2 => (getD_set_ne (by decide)).trans h2)
          (fun _ _ _ h23 hS' _ => by simp [h23, hS'.r0]; omega)
          (fun j hj rgJ hVJ h23J h22J => by
            have hltW1 : offD + g * d + (j + 1) < w.length := depth_addr_lt hlenW hg (by omega)
            cases hb1 : w.getD (offD + g * d + (j + 1)) false with
            | false =>
              exact VRun.step_inRead hVJ (codeAt_sym_valDepth c 4 (by decide))
                (hVJ.setup.eval_depthAddr_succ h22J h23J) hltW1 hb1
                (VRun.ok hVJ.regs_le hVJ.regs_len (by simp) ⟨h23J, hVJ.setup, h22J⟩)
            | true =>
              refine VRun.step_inRead hVJ (codeAt_sym_valDepth c 4 (by decide))
                (hVJ.setup.eval_depthAddr_succ h22J h23J) hltW1 hb1 ?_
              cases hb0 : w.getD (offD + g * d + j) false with
              | true =>
                exact VRun.step_inRead hVJ (codeAt_sym_valDepth c 5 (by decide))
                  (hVJ.setup.eval_depthAddr h22J h23J) (by omega) hb0
                  (VRun.ok hVJ.regs_le hVJ.regs_len (fun _ => rfl) ⟨h23J, hVJ.setup, h22J⟩)
              | false =>
                exact VRun.step_inRead hVJ (codeAt_sym_valDepth c 5 (by decide))
                  (hVJ.setup.eval_depthAddr h22J h23J) (by omega) hb0
                  (VRun.rej hVJ.regs_le hVJ.regs_len fun h => Bool.false_ne_true (h rfl)))
          hVG h22G).elim
        (fun ⟨h1, rg1, hr1, hB1, hlen1, hS1, h221⟩ => Or.inl ⟨h1, rg1, hr1, hB1, hlen1, h221, hS1⟩)
        Or.inr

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
  let offL := leafOffset d s m n out
  exact valGateLoop c w cat (codeAt_sym_valLeaf c 0 (by decide))
    (codeAt_sym_valLeaf c 1 (by decide)) (codeAt_sym_valLeaf c 13 (by decide)) ⟨hB, hlen, hS⟩
    fun g hg rgG hVG h22G => by
      let pfxCnt (t : ℕ) : ℕ :=
        ((List.range t).filter fun t' => w.getD (offL + g * (n + 2) + t') false).length
      have hpfx_le : ∀ t, pfxCnt t ≤ t := fun t => (List.length_filter_le ..).trans (by simp)
      refine VRun.step_assign hVG (codeAt_sym_valLeaf c 2 (by decide)) (v := 0) rfl
        (Nat.zero_le _) (by decide) fun hV3 h3_ne h3_23 => ?_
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
          (fun _ _ _ _ hI => by simp [hI.1.r3])
          (fun t ht rgT ctT hBT hlenT h24T ⟨hST, h22T, h23T, hctT⟩ => by
            subst ctT
            have hltW : offL + g * (n + 2) + t < w.length := by
              rw [hlenW]
              simp only [encodedLength, inputOffset, acceptOffset, childOffset, offL]
              stride_omega
            have hnext : pfxCnt (t + 1) =
                pfxCnt t + if w.getD (offL + g * (n + 2) + t) false then 1 else 0 := by
              simp only [pfxCnt, List.range_succ, List.filter_append, List.length_append,
                List.filter_cons, List.filter_nil]
              cases w.getD (offL + g * (n + 2) + t) false <;> simp
            cases hb : w.getD (offL + g * (n + 2) + t) false with
            | false =>
              exact ⟨rgT, cat,
                step_inRead_bit c w cat hBT hlenT (codeAt_sym_valLeaf c 5 (by decide))
                  (hST.eval_leafAddr_expr h22T h24T) hltW hb,
                hBT, hlenT, h24T, hST, h22T,
                by simpa only [hnext, hb, Bool.false_eq_true, ↓reduceIte, add_zero] using h23T, rfl⟩
            | true =>
              have hs5 := step_inRead_bit c w cat hBT hlenT (codeAt_sym_valLeaf c 5 (by decide))
                (hST.eval_leafAddr_expr h22T h24T) hltW hb
              obtain ⟨hs6, hB6, hlen6, h6_ne, h6_23⟩ := Reaches.assign_bound (w := w) (cat := cat)
                (v := pfxCnt (t + 1)) hBT hlenT (codeAt_sym_valLeaf c 6 (by decide))
                (by simp [h23T, hnext, hb]) ((hpfx_le (t + 1)).trans (by omega))
              exact ⟨rgT.set 23 (pfxCnt (t + 1)), cat, hs5.trans hs6, hB6, hlen6,
                (h6_ne 24 (by decide)).trans h24T, hST.of_set (by decide),
                (h6_ne 22 (by decide)).trans h22T, h6_23 (by simp), rfl⟩)
          (rgG.set 23 0) cat hV3.regs_le hV3.regs_len
          ⟨hV3.setup, (h3_ne 22 (by decide)).trans h22G,
           by simpa [pfxCnt] using h3_23 (by decide), rfl⟩
      subst ct8
      let hV8 : VState B d s m n out rg8 := ⟨hB8, hlen8, hS8⟩
      refine VRun.prepend hcntRun ?_
      set cnt := pfxCnt (n + 2)
      rcases symCvp_branch_isLeaf c hlenW hg (codeAt_sym_valLeaf c 8 (by decide))
          (codeAt_sym_valLeaf c 9 (by decide)) cat hV8 h8_22 with ⟨his, hto10⟩ | ⟨hnis, hto12⟩
      · refine VRun.prepend hto10 ?_
        by_cases hpos : 0 < cnt
        · refine VRun.step_lt_true hV8 (codeAt_sym_valLeaf c 10 (by decide))
            (by simp [h8_23, hpos]) ?_
          by_cases hc1 : cnt = 1
          · exact VRun.step_lt_true hV8 (codeAt_sym_valLeaf c 11 (by decide))
              (by simp [h8_23, hc1]) (VRun.ok hB8 hlen8 (by rwa [ite_eq_left his]) ⟨h8_22, hS8⟩)
          · exact VRun.step_lt_false hV8 (codeAt_sym_valLeaf c 11 (by decide))
              (by simp [h8_23]; omega) (VRun.rej hB8 hlen8 (by rwa [ite_eq_left his]))
        · exact VRun.step_lt_false hV8 (codeAt_sym_valLeaf c 10 (by decide))
            (by simp [h8_23, hpos])
            (VRun.rej hB8 hlen8 (by rw [ite_eq_left his]; change cnt ≠ 1; omega))
      · refine VRun.prepend hto12 ?_
        by_cases hc0 : cnt = 0
        · exact VRun.step_lt_false hV8 (codeAt_sym_valLeaf c 12 (by decide))
            (by simp [h8_23, hc0]) (VRun.ok hB8 hlen8 (by rwa [ite_eq_right hnis]) ⟨h8_22, hS8⟩)
        · exact VRun.step_lt_true hV8 (codeAt_sym_valLeaf c 12 (by decide))
            (by simp [h8_23]; omega) (VRun.rej hB8 hlen8 (by rwa [ite_eq_right hnis]))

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
    {rgG : List ℕ} (ct : List Bool) (hVG : VState B d s m n out rgG) (h22G : rgG.getD 22 0 = g) :
    VRun c w ct B (lblValCA + 12) (lblValCA + 38) rgG (ValidCAAt w d s m n out g)
      (fun rg1 => rg1.getD 22 0 = g ∧ SetupRegs d s m n out rg1) := by
  let offD := depthOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  let slotAny (p : ℕ) : Bool := childSlotActive w d s m n out g p
  let pfxDeg (p : ℕ) : ℕ := ((List.range p).filter slotAny).length
  have hisInt : isInternalBit w d s m n out g := isInternalBit_iff_not_isLeafBit.mpr hnis
  let PInv (p : ℕ) (rgP : List ℕ) : Prop :=
    rgP.getD 22 0 = g ∧
      rgP.getD 23 0 = (if ∃ q < p, slotAny q = false then 1 else 0) ∧ rgP.getD 24 0 = pfxDeg p
  have hPInv_set {p r v : ℕ} {rgP : List ℕ} (hr : 25 ≤ r) (h : PInv p rgP) :
      PInv p (rgP.set r v) :=
    ⟨(getD_set_ne (by omega)).trans h.1, (getD_set_ne (by omega)).trans h.2.1,
     (getD_set_ne (by omega)).trans h.2.2⟩
  have hV_iff : ((∀ p < m, SlotValid w d s m n out g p) ∧
      ∀ a, pfxDeg m + 1 ≤ a → a < m + 1 → w.getD (offA + g * (m + 1) + a) false = false) ↔
      ValidCAAt w d s m n out g := by
    refine ⟨fun ⟨hS, hA⟩ =>
      { leaf_valid := fun hleaf => absurd hleaf hnis
        internal_valid := fun _ =>
          { child_unique := fun p hp => (hS p hp).unique
            child_prefix := fun p hp ⟨h, hh, htr⟩ => by
              by_contra hnone
              have hsaf : slotAny p = false := Bool.eq_false_iff.mpr fun hsa => by
                obtain ⟨h0, hh0, ht0⟩ := List.any_eq_true.mp hsa
                exact hnone ⟨h0, List.mem_range.mp hh0, ht0⟩
              exact Bool.false_ne_true (((hS (p + 1) hp).contiguous
                ⟨p, Nat.lt_succ_self p, hsaf⟩).symm.trans
                (List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩))
            child_depth := fun p hp => (hS p hp).depth_ok
            acc_le := fun a ha hgt => hA a (by change pfxDeg m < a at hgt; omega) ha } },
      fun hV => ⟨fun q hqm => ?_, fun a h1 h2 =>
        (hV.internal_valid hisInt).acc_le a h2 (by change pfxDeg m < a; omega)⟩⟩
    have hInt := hV.internal_valid hisInt
    refine ⟨hInt.child_unique q hqm, hInt.child_depth q hqm, fun ⟨r, hrq, hrf⟩ => ?_⟩
    have hdown : ∀ t, r + t < m → slotAny (r + t) = false := fun t => by
      induction t with
      | zero => exact fun _ => hrf
      | succ t iht =>
        intro hlt
        refine Bool.eq_false_iff.mpr fun hsa => ?_
        obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
        obtain ⟨h', hh', ht'⟩ := hInt.child_prefix (r + t) (by omega) ⟨h, List.mem_range.mp hh, htr⟩
        exact Bool.false_ne_true ((iht (by omega)).symm.trans
          (List.any_eq_true.mpr ⟨h', List.mem_range.mpr hh', ht'⟩))
    simpa only [Nat.add_sub_cancel' hrq.le] using hdown (q - r) (by omega)
  have hJLoop {p h : ℕ} (hh : h < s) {rgJ0 : List ℕ} (hVJ0 : VState B d s m n out rgJ0)
      (hPI0 : PInv p rgJ0) (h25_0 : rgJ0.getD 25 0 = p) (h26_0 : rgJ0.getD 26 0 = 1)
      (h27_0 : rgJ0.getD 27 0 = h) :
      VRun c w ct B (lblValCA + 23) (lblValCA + 29) rgJ0
        (∀ j < d, w.getD (offD + h * d + j) false = true →
          j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)
        (fun rg29 => SetupRegs d s m n out rg29 ∧ rg29.getD 27 0 = h ∧ PInv p rg29 ∧
          rg29.getD 25 0 = p ∧ rg29.getD 26 0 = 1) :=
    valLoop c w ct (bound := d)
      (fun _ rgJ => rgJ.getD 27 0 = h ∧ PInv p rgJ ∧ rgJ.getD 25 0 = p ∧ rgJ.getD 26 0 = 1)
      (fun j => w.getD (offD + h * d + j) false = true →
        j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)
      (codeAt_sym_valCA c 23 (by decide)) (codeAt_sym_valCA c 24 (by decide))
      (codeAt_sym_valCA c 28 (by decide)) (by decide) (by decide) hdB
      (fun _ _ _ ⟨h27, hP, h25, h26⟩ =>
        ⟨(getD_set_ne (by decide)).trans h27, hPInv_set (by decide) hP,
         (getD_set_ne (by decide)).trans h25, (getD_set_ne (by decide)).trans h26⟩)
      (fun _ _ _ h28 hS _ => by simp [h28, hS.r0])
      (fun j hj rgJ hVJ h28J ⟨h27J, hPJ, h25J, h26J⟩ => by
        have hltJh : offD + h * d + j < w.length := depth_addr_lt hlenW hh hj
        cases hbj : w.getD (offD + h * d + j) false with
        | false =>
          exact VRun.step_inRead hVJ (codeAt_sym_valCA c 25 (by decide))
            (hVJ.setup.eval_depthAddr h27J h28J) hltJh hbj
            (VRun.ok hVJ.regs_le hVJ.regs_len (by simp) ⟨h28J, hVJ.setup, h27J, hPJ, h25J, h26J⟩)
        | true =>
          refine VRun.step_inRead hVJ (codeAt_sym_valCA c 25 (by decide))
            (hVJ.setup.eval_depthAddr h27J h28J) hltJh hbj ?_
          by_cases hj1 : j + 1 < d
          · refine VRun.step_lt_true hVJ (codeAt_sym_valCA c 26 (by decide))
              (by simp [h28J, hVJ.setup.r0, hj1]) ?_
            have hltJg : offD + g * d + (j + 1) < w.length := depth_addr_lt hlenW hg hj1
            cases hbg : w.getD (offD + g * d + (j + 1)) false with
            | true =>
              exact VRun.step_inRead hVJ (codeAt_sym_valCA c 27 (by decide))
                (hVJ.setup.eval_depthAddr_succ hPJ.1 h28J) hltJg hbg
                (VRun.ok hVJ.regs_le hVJ.regs_len (fun _ => ⟨hj1, rfl⟩)
                  ⟨h28J, hVJ.setup, h27J, hPJ, h25J, h26J⟩)
            | false =>
              exact VRun.step_inRead hVJ (codeAt_sym_valCA c 27 (by decide))
                (hVJ.setup.eval_depthAddr_succ hPJ.1 h28J) hltJg hbg
                (VRun.rej hVJ.regs_le hVJ.regs_len fun hok => Bool.false_ne_true (hok rfl).2)
          · exact VRun.step_lt_false hVJ (codeAt_sym_valCA c 26 (by decide))
              (by simp [h28J, hVJ.setup.r0, hj1])
              (VRun.rej hVJ.regs_le hVJ.regs_len fun hok => hj1 (hok rfl).1))
      hVJ0 ⟨h27_0, hPI0, h25_0, h26_0⟩
  have hPLoopBody (p : ℕ) (hpm : p < m) (rgP : List ℕ) (hVP : VState B d s m n out rgP)
      (h25P : rgP.getD 25 0 = p) (hPI : PInv p rgP) :
      VRun c w ct B (lblValCA + 16) (lblValCA + 33) rgP (SlotValid w d s m n out g p)
        (fun rg33 => rg33.getD 25 0 = p ∧ SetupRegs d s m n out rg33 ∧ PInv (p + 1) rg33) := by
    let pfxHas (h : ℕ) : Bool :=
      (List.range h).any fun h' => w.getD (offC + (g * m + p) * s + h') false
    let HInv (h : ℕ) (rgH : List ℕ) : Prop :=
      PInv p rgH ∧ rgH.getD 25 0 = p ∧ rgH.getD 26 0 = if pfxHas h then 1 else 0
    have hSlot_iff : (∀ h < s, w.getD (offC + (g * m + p) * s + h) false = true →
        ChildScanStep w d s m n out g p h) ↔ SlotValid w d s m n out g p :=
      ⟨fun hAllH =>
        ⟨length_filter_range_le_one_iff.mpr fun a ha b hb hta htb => by
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · exact absurd ((hAllH b hb htb).first_hit a hlt ▸ hta) Bool.false_ne_true
            · rfl
            · exact absurd ((hAllH a ha hta).first_hit b hgt ▸ htb) Bool.false_ne_true,
          fun h hh htr => (hAllH h hh htr).depth_ok, fun hex =>
            Bool.eq_false_iff.mpr fun hsa => by
              obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
              exact (hAllH h (List.mem_range.mp hh) htr).no_gap hex⟩,
       fun hSlot h hh htr => ⟨fun hex => Bool.false_ne_true
          ((hSlot.contiguous hex).symm.trans
            (List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩)),
          fun h'' hh'' => Bool.eq_false_iff.mpr fun hb'' => by
            have := length_filter_range_le_one_iff.mp hSlot.unique h'' (by omega) h hh hb'' htr
            omega,
          hSlot.depth_ok h hh htr⟩⟩
    refine VRun.step_assign hVP (codeAt_sym_valCA c 16 (by decide)) (v := 0) rfl
      (Nat.zero_le _) (by decide) fun hV17 h17_ne h17_26 => ?_
    have hHRun := valLoop c w ct (bound := s) HInv
      (fun h => w.getD (offC + (g * m + p) * s + h) false = true →
        ChildScanStep w d s m n out g p h)
      (codeAt_sym_valCA c 17 (by decide)) (codeAt_sym_valCA c 18 (by decide))
      (codeAt_sym_valCA c 29 (by decide)) (by decide) (by decide) hsB
      (fun _ _ _ ⟨hP, h25, h26⟩ =>
        ⟨hPInv_set (by decide) hP, (getD_set_ne (by decide)).trans h25,
         (getD_set_ne (by decide)).trans h26⟩)
      (fun _ _ _ h27 hS _ => by simp [h27, hS.r1])
      (fun h hhs rgH hVH h27H ⟨hPH, h25H, h26H⟩ => by
        have hltC : offC + (g * m + p) * s + h < w.length := by
          rw [hlenW]
          simp only [encodedLength, inputOffset, acceptOffset, offC]
          stride_omega
        cases hcb : w.getD (offC + (g * m + p) * s + h) false with
        | false =>
          have hpfxN : pfxHas (h + 1) = pfxHas h := by simp [pfxHas, List.range_succ, hcb]
          exact VRun.step_inRead hVH (codeAt_sym_valCA c 19 (by decide))
            (hVH.setup.eval_childAddr hPH.1 h25H h27H) hltC hcb
            (VRun.ok hVH.regs_le hVH.regs_len (by simp)
              ⟨h27H, hVH.setup, hPH, h25H, hpfxN.symm ▸ h26H⟩)
        | true =>
          refine VRun.step_inRead hVH (codeAt_sym_valCA c 19 (by decide))
            (hVH.setup.eval_childAddr hPH.1 h25H h27H) hltC hcb ?_
          by_cases hseen : ∃ q < p, slotAny q = false
          · exact VRun.step_lt_true hVH (codeAt_sym_valCA c 20 (by decide))
              (by simp [hPH.2.1, hseen])
              (VRun.rej hVH.regs_le hVH.regs_len fun hst => (hst rfl).no_gap hseen)
          · refine VRun.step_lt_false hVH (codeAt_sym_valCA c 20 (by decide))
              (by simp [hPH.2.1, hseen]) ?_
            cases hprev : pfxHas h with
            | true =>
              obtain ⟨h'', hh''m, hh''t⟩ := List.any_eq_true.mp hprev
              exact VRun.step_lt_true hVH (codeAt_sym_valCA c 21 (by decide))
                (by simp [h26H, hprev])
                (VRun.rej hVH.regs_le hVH.regs_len fun hst => Bool.false_ne_true
                  (((hst rfl).first_hit h'' (List.mem_range.mp hh''m)).symm.trans hh''t))
            | false =>
              refine VRun.step_lt_false hVH (codeAt_sym_valCA c 21 (by decide))
                (by simp [h26H, hprev]) ?_
              have hprev0 : ∀ h'' < h, w.getD (offC + (g * m + p) * s + h'') false = false :=
                fun h'' hh'' => Bool.eq_false_iff.mpr fun ht => Bool.false_ne_true
                  (hprev.symm.trans (List.any_eq_true.mpr ⟨h'', List.mem_range.mpr hh'', ht⟩))
              have hpfxN : pfxHas (h + 1) = true := by simp [pfxHas, List.range_succ, hcb]
              refine VRun.step_assign hVH (codeAt_sym_valCA c 22 (by decide)) (v := 1) rfl
                (by omega) (by decide) fun hV23 h23_ne h23_26 =>
                (VRun.iff ⟨fun hDep _ => ⟨hseen, hprev0, hDep⟩, fun hst => (hst rfl).depth_ok⟩ <|
                  hJLoop hhs hV23 (hPInv_set (by decide) hPH) ((h23_ne 25 (by decide)).trans h25H)
                    (h23_26 (by decide)) ((h23_ne 27 (by decide)).trans h27H)).elim
                  (fun ⟨h1, rg29, hr29, hB29, hlen29, hS29, h27', hP', h25', h26'⟩ =>
                    Or.inl ⟨h1, rg29, hr29, hB29, hlen29, h27', hS29, hP', h25',
                      by simpa [hpfxN] using h26'⟩) Or.inr)
      hV17 ⟨hPInv_set (by decide) hPI, (h17_ne 25 (by decide)).trans h25P,
        by simpa only [pfxHas, List.range_zero, List.any_nil, Bool.false_eq_true, ↓reduceIte]
          using h17_26 (by decide)⟩
    refine VRun.iff ⟨fun h => hSlot_iff.mp h.1, fun h => ⟨hSlot_iff.mpr h, trivial⟩⟩
      (VRun.trans (Q₂ := True) hHRun fun _ rg30 hB30 hlen30 ⟨hS30, ⟨h22_30, h23_30, h24_30⟩,
        h25_30, h30_26⟩ => by
      let hV30 : VState B d s m n out rg30 := ⟨hB30, hlen30, hS30⟩
      change rg30.getD 26 0 = if slotAny p then 1 else 0 at h30_26
      have hpfxN : pfxDeg (p + 1) = pfxDeg p + if slotAny p then 1 else 0 := by
        simp only [pfxDeg, List.range_succ, List.filter_append, List.length_append]
        cases h : slotAny p <;> simp [h]
      have hpfx_le : pfxDeg (p + 1) ≤ m := (List.length_filter_le ..).trans (by simp; omega)
      cases hsa : slotAny p with
      | false =>
        refine VRun.step_lt_false hV30 (codeAt_sym_valCA c 30 (by decide))
          (by simp [h30_26, hsa]) ?_
        refine VRun.step_assign hV30 (codeAt_sym_valCA c 31 (by decide)) (v := 1) rfl
          (by omega) (by decide) fun hV33 h33_ne h33_23 =>
          VRun.ok hV33.regs_le hV33.regs_len trivial
            ⟨(h33_ne 25 (by decide)).trans h25_30, hV33.setup,
             (h33_ne 22 (by decide)).trans h22_30,
             by rw [h33_23 (by decide), ite_eq_left ⟨p, Nat.lt_succ_self p, hsa⟩],
             (h33_ne 24 (by decide)).trans (by rw [h24_30, hpfxN, hsa]; simp)⟩
      | true =>
        refine VRun.step_lt_true hV30 (codeAt_sym_valCA c 30 (by decide))
          (by simp [h30_26, hsa]) ?_
        have hiff : (∃ q < p + 1, slotAny q = false) ↔ (∃ q < p, slotAny q = false) :=
          ⟨fun ⟨q, hq, hqf⟩ => ⟨q, by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | rfl
              · exact h
              · exact absurd (hqf.symm.trans hsa) Bool.false_ne_true, hqf⟩,
           fun ⟨q, hq, hqf⟩ => ⟨q, by omega, hqf⟩⟩
        refine VRun.step_assign hV30 (codeAt_sym_valCA c 32 (by decide)) (v := pfxDeg (p + 1))
          (by simp [h24_30, hpfxN, hsa]) (by omega) (by decide) fun hV33 h33_ne h33_24 =>
          VRun.ok hV33.regs_le hV33.regs_len trivial
            ⟨(h33_ne 25 (by decide)).trans h25_30, hV33.setup,
             (h33_ne 22 (by decide)).trans h22_30,
             (h33_ne 23 (by decide)).trans (by rw [h23_30]; exact if_congr hiff.symm rfl rfl),
             h33_24 (by decide)⟩)
  obtain ⟨hs123, hB14, hlen14, h14_ne, h14_23, h14_24⟩ := Reaches.assign_pair (w := w) (cat := ct)
    (v₁ := 0) (v₂ := 0) hVG.regs_le hVG.regs_len (codeAt_sym_valCA c 12 (by decide))
    (codeAt_sym_valCA c 13 (by decide)) rfl (Nat.zero_le _) rfl (Nat.zero_le _)
  have hV14 : VState B d s m n out ((rgG.set 23 0).set 24 0) :=
    ⟨hB14, hlen14, hVG.setup.of_eq (k := 23) (by decide) fun i hi => h14_ne i (by omega) (by omega)⟩
  have hPLoop := valLoop c w ct (bound := m) PInv (SlotValid w d s m n out g)
    (codeAt_sym_valCA c 14 (by decide)) (codeAt_sym_valCA c 15 (by decide))
    (codeAt_sym_valCA c 33 (by decide)) (by decide) (by decide) (by omega)
    (fun _ _ _ h => hPInv_set (by decide) h) (fun _ _ _ h25 hS _ => by simp [h25, hS.r2])
    hPLoopBody hV14 ⟨(h14_ne 22 (by decide) (by decide)).trans h22G,
      by simpa only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte] using
        h14_23 (by decide) (by simp),
      by simpa only [pfxDeg, List.range_zero, List.filter_nil, List.length_nil] using
        h14_24 (by simp)⟩
  refine VRun.prepend hs123 (VRun.iff hV_iff (VRun.trans hPLoop
    fun _ rg34 hB34 hlen34 ⟨hS34, h34_22, _, h34_24⟩ => by
      have hdeg_le : pfxDeg m ≤ m := (List.length_filter_le ..).trans (by simp)
      exact zeroCheckLoop c w ct (l0 := lblValCA + 34) (lExit := lblValCA + 38) (idxReg := 25)
        (k := pfxDeg m + 1) (bnd := m + 1) (base := offA + g * (m + 1))
        (codeAt_sym_valCA c 34 (by decide)) (codeAt_sym_valCA c 35 (by decide))
        (codeAt_sym_valCA c 36 (by decide)) (codeAt_sym_valCA c 37 (by decide))
        (by decide) (by decide) (by omega) hm1B (accept_addr_lt hlenW hg)
        (fun rg' h1 _ => by simp [h1.r2])
        (fun rg' a h1 h22 h25 => h1.eval_acceptAddr h22 h25)
        ⟨hB34, hlen34, hS34⟩ (by simp [h34_24]) h34_22))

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
  have hdB : d ≤ B := hS.r0 ▸ List.getD_le_of_forall_le hB 0
  have hsB : s ≤ B := hS.r1 ▸ List.getD_le_of_forall_le hB 1
  have hmsB : m * s ≤ B := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have haccB : acceptOffset d s m n out ≤ B := hS.r8 ▸ List.getD_le_of_forall_le hB 8
      simp only [acceptOffset] at haccB
      have : m * s ≤ s * m * s :=
        (Nat.le_mul_of_pos_left (m * s) hs).trans_eq (Nat.mul_assoc s m s).symm
      omega
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  exact valGateLoop c w cat (codeAt_sym_valCA c 0 (by decide))
    (codeAt_sym_valCA c 1 (by decide)) (codeAt_sym_valCA c 38 (by decide)) ⟨hB, hlen, hS⟩
    fun g hg rgG hVG h22G => by
      rcases symCvp_branch_isLeaf c hlenW hg (codeAt_sym_valCA c 2 (by decide))
          (codeAt_sym_valCA c 3 (by decide)) cat hVG h22G with ⟨his, hto4⟩ | ⟨hnis, hpre12⟩
      · have hVeq :
            ((∀ idx, 0 ≤ idx → idx < m * s → w.getD (offC + g * m * s + idx) false = false) ∧
              (∀ a, 0 ≤ a → a < m + 1 → w.getD (offA + g * (m + 1) + a) false = false)) ↔
            ValidCAAt w d s m n out g := by
          refine ⟨fun ⟨hCh, hAcc⟩ =>
              { leaf_valid := fun _ =>
                  { child_zero := fun p hp h hh => by
                      have : offC + (g * m + p) * s + h = offC + g * m * s + (p * s + h) := by ring
                      exact this ▸ hCh (p * s + h) (Nat.zero_le _) (by stride_omega)
                    acc_zero := fun a ha => hAcc a (Nat.zero_le _) ha }
                internal_valid := fun hI => absurd his (isInternalBit_iff_not_isLeafBit.mp hI) },
            fun hv => ⟨fun idx _ hidx => ?_, fun a _ ha => (hv.leaf_valid his).acc_zero a ha⟩⟩
          have hspos : 0 < s := by omega
          have hp : idx / s < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
          have heq : offC + (g * m + idx / s) * s + idx % s = offC + g * m * s + idx := by
            have hdm := Nat.div_add_mod idx s
            rw [Nat.mul_comm] at hdm
            ring_nf
            omega
          exact heq ▸ (hv.leaf_valid his).child_zero _ hp _ (Nat.mod_lt _ hspos)
        have hChLoop := zeroCheckLoop c w cat (l0 := lblValCA + 4) (lExit := lblValCA + 8)
          (idxReg := 23) (k := 0) (bnd := m * s) (base := offC + g * m * s)
          (codeAt_sym_valCA c 4 (by decide)) (codeAt_sym_valCA c 5 (by decide))
          (codeAt_sym_valCA c 6 (by decide)) (codeAt_sym_valCA c 7 (by decide))
          (by decide) (by decide) (Nat.zero_le _) hmsB
          (fun idx hidx => by
            rw [hlenW]
            simp only [encodedLength, inputOffset, acceptOffset, offC]
            stride_omega)
          (fun rg' h1 _ => by simp [h1.r2, h1.r1])
          (fun rg' i h1 h22 h23 => h1.eval_childFlatAddr h22 h23) hVG rfl h22G
        exact VRun.prepend hto4 (VRun.iff hVeq (VRun.trans hChLoop
          fun _ rg8 hB8 hlen8 ⟨h228, hS8⟩ =>
            zeroCheckLoop c w cat (l0 := lblValCA + 8) (lExit := lblValCA + 38) (idxReg := 23)
              (k := 0) (bnd := m + 1) (base := offA + g * (m + 1))
              (codeAt_sym_valCA c 8 (by decide)) (codeAt_sym_valCA c 9 (by decide))
              (codeAt_sym_valCA c 10 (by decide)) (codeAt_sym_valCA c 11 (by decide))
              (by decide) (by decide) (Nat.zero_le _) hm1B (accept_addr_lt hlenW hg)
              (fun rg' h1 _ => by simp [h1.r2])
              (fun rg' a h1 h22 h23 => h1.eval_acceptAddr h22 h23)
              ⟨hB8, hlen8, hS8⟩ rfl h228))
      · exact VRun.prepend hpre12 (reaches_valCA_internal c hlenW hdB hsB hm1B hg hnis cat hVG h22G)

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

end ValidationPlumbing

end Cslib.Complexity.SymCircuitValue
