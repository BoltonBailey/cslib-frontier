/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.CartesianTree
public import CslibFrontier.DataStructure.RMQ.WordRAM.PM1MicroTable

import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.DataStructure.RMQ.WordRAM.EulerTour
import CslibFrontier.DataStructure.RMQ.WordRAM.LCA
import CslibFrontier.Tactic.NatFarkas

/-!
# Linear-Time Word-RAM Cartesian Tree and End-to-End `O(n + q)` General Array RMQ

This module implements the linear-time Word-RAM monotonic-stack Cartesian tree builder
(`cartesianBuildCode`), its linear-time CSR converter (`cartesianToCSRCode`), and the complete
end-to-end Farach-Colton–Bender `⟨O(n), O(1)⟩` general-array RMQ program (`rmqCode` /
`rmqProgram`) over `Cslib.WordRAM.Basis.standard` (`Fin 28`).

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.optFinVal`: Word-RAM encoding of
  `Option (Fin n)` (`none ↦ n`, `some u ↦ u.val`).
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianBuildCode`,
  `cartesianToCSRCode`: linear-time Word-RAM Cartesian tree builder and CSR converter.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RMQInput`, `encodeRMQInput`,
  `rmqBatchAnswers`: canonical general-array batch RMQ input/output specification.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.rmqCode`, `rmqProgram`: end-to-end
  `O(n + q)` Word-RAM general RMQ program.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianBuildCode_spec`: constructs the
  Cartesian tree arrays `(left, right)` and root in `60 * n + 12` instructions via the potential
  `2 * (n - i) + stack.length`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianToCSRCode_spec`: converts
  `(left, right)` to CSR `(childOffset, flatChildren)` in `22 * n + 12` instructions.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.rmqCode_exec`,
  `rmqProgram_computesListInTime`: end-to-end `640 * n + 87 * q + 142` instruction certificate
  from `State.init`, with `¬ReadsWidth` and `IsRandFree`.

## Implementation notes

* `rmqCode` composes `rmqBuildTourCode` (Cartesian tree + CSR + Euler tour in `146 * n + 69`
  instructions) directly with `lcaIndexAndQueryCode` (`494 * n + 87 * q + 72` instructions).
* `cartesianToCSRStepCode` factors its left- and right-child emission into the shared
  `emitOptChildCode` subprogram, avoiding a 4-way case split in `cartesianToCSRCode_spec`.
* Tape readback in `init_rmq_mem` uses `init_mem_of_pos` and `List.getElem?_flatMap_mul_add`
  from `CslibFrontier.Foundations.Data.List.RowMajor`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ Reg

/-! ### Linear-Time Word-RAM Cartesian Tree Builder -/

/-- Push/attach subroutine of `cartesianStepCode`: sets `left[i] := last`, `right[i] := n`,
attaches `i` as the right child of the stack top (if nonempty), pushes `i`, and advances `i`. -/
private def cartesianPushCode : Code .standard 28 := ram[
  w8 ← blkSize + w0;
  *w8 ← w2;
  w8 ← blkSq + w0;
  *w8 ← nVerts;
  if zero < w1 then [
    w8 ← w1 - one;
    w8 ← numBlk + w8;
    w8 ← *w8;
    w8 ← blkSq + w8;
    *w8 ← w0
  ] else [
    w8 ← zero
  ];
  w8 ← numBlk + w1;
  *w8 ← w0;
  w1 ← w1 + one;
  w2 ← nVerts;
  w0 ← w0 + one ]

/-- One step of the single-loop linear-time monotonic-stack Cartesian tree builder: either pops a
strictly larger stack top (setting `last := top`) or pushes the current index `i`. -/
private def cartesianStepCode : Code .standard 28 := ram[
  if zero < w1 then [
    w3 ← w1 - one;
    w4 ← numBlk + w3;
    w4 ← *w4;
    w5 ← padBase + w0;
    w5 ← *w5;
    w6 ← padBase + w4;
    w6 ← *w6;
    if w5 < w6 then [
      w2 ← w4;
      w1 ← w3
    ] else [
      ⟪cartesianPushCode⟫
    ]
  ] else [
    ⟪cartesianPushCode⟫
  ] ]

/-- Linear-time Word-RAM monotonic-stack Cartesian tree builder: takes `n` in `nVerts`, `arrBase`
in `w0`, and `ctBase` in `w1`, writing `left[0..n-1]` at `ctBase` (`none` = `n`), `right[0..n-1]`
at `ctBase + n`, and returning `root.val` in `w0` and `ctBase` in `w1`. -/
def cartesianBuildCode : Code .standard 28 := ram[
  padBase ← w0;
  blkSize ← w1;
  blkSq ← w1 + nVerts;
  numBlk ← blkSq + nVerts;
  w0 ← zero;
  w1 ← zero;
  w2 ← nVerts;
  while w0 < nVerts do [
    ⟪cartesianStepCode⟫
  ];
  w0 ← *numBlk;
  w1 ← blkSize ]

/-- `cartesianBuildCode` never reads physical word width. -/
theorem cartesianBuildCode_not_readsWidth : ¬cartesianBuildCode.ReadsWidth := by decide

/-- `cartesianBuildCode` is deterministic (`rand`-free). -/
theorem cartesianBuildCode_isRandFree : cartesianBuildCode.IsRandFree := by decide

/-- Encoding of `Option (Fin n)` into Word-RAM cells (`none ↦ n`, `some u ↦ u.val`). -/
@[expose] def optFinVal {n : ℕ} : Option (Fin n) → ℕ
  | none => n
  | some u => u.val

/-- Loop-constant register invariant for `cartesianBuildCode` (all 8 registers `< 15`). -/
private structure CartBuildRegs (n arrBase ctBase : ℕ) (regs : Fin 28 → ℕ) : Prop where
  h0 : regs zero = 0
  h1 : regs one = 1
  h2 : regs two = 2
  hn : regs nVerts = n
  harr : regs padBase = arrBase
  hL : regs blkSize = ctBase
  hR : regs blkSq = ctBase + n
  hS : regs numBlk = ctBase + 2 * n

/-- Transport `CartBuildRegs` across any state update preserving registers `< 15`. -/
private theorem CartBuildRegs.of_eq_lt15 {n arrBase ctBase : ℕ} {r1 r2 : Fin 28 → ℕ}
    (h : CartBuildRegs n arrBase ctBase r1) (heq : ∀ r : Fin 28, r.val < 15 → r2 r = r1 r) :
    CartBuildRegs n arrBase ctBase r2 :=
  ⟨(heq zero (by decide)).trans h.h0, (heq one (by decide)).trans h.h1,
   (heq two (by decide)).trans h.h2, (heq nVerts (by decide)).trans h.hn,
   (heq padBase (by decide)).trans h.harr, (heq blkSize (by decide)).trans h.hL,
   (heq blkSq (by decide)).trans h.hR, (heq numBlk (by decide)).trans h.hS⟩

/-- Loop invariant for `cartesianBuildCode` at index `i ≤ n`, remaining stack `rem`, and
last-popped option `last`. -/
private structure CartBuildInv {n : ℕ} (A : Fin n → ℕ) (arrBase ctBase : ℕ) (m0 : ℕ → ℕ)
    (i : ℕ) (hi : i ≤ n) (rem : List (Fin n)) (last : Option (Fin n)) (z : Data 28) : Prop where
  hregs : CartBuildRegs n arrBase ctBase z.regs
  hi_reg : z.regs w0 = i
  hsp_reg : z.regs w1 = rem.length
  hlast_reg : z.regs w2 = optFinVal last
  hsp_le : rem.length ≤ i
  hrem_lt : ∀ u ∈ rem, u.val < i
  hstk_mem : ∀ j (hj : j < rem.length),
    z.mem (ctBase + 2 * n + (rem.length - 1 - j)) = (rem[j]'hj).val
  hL_mem : ∀ u (hu : u < i),
    z.mem (ctBase + u) = optFinVal ((cartesianRun A i hi).left ⟨u, lt_of_lt_of_le hu hi⟩)
  hR_mem : ∀ u (hu : u < i),
    z.mem (ctBase + n + u) = optFinVal ((cartesianRun A i hi).right ⟨u, lt_of_lt_of_le hu hi⟩)
  hpop : ∀ (hlt : i < n),
    popWhileGt A ⟨i, hlt⟩ rem last = popWhileGt A ⟨i, hlt⟩ (cartesianRun A i hi).stack none
  hdone : i = n → rem = (cartesianRun A i hi).stack
  hframe : ∀ a, ¬(ctBase ≤ a ∧ a < ctBase + 3 * n) → z.mem a = m0 a

private theorem cartesianPushCode_spec {w n arrBase ctBase : ℕ} {A : Fin n → ℕ} {m0 : ℕ → ℕ}
    (hfit : Fits w (ctBase + 3 * n)) {i : ℕ} {hi : i ≤ n} {rem : List (Fin n)}
    {last : Option (Fin n)} {z z1 : Data 28}
    (hinv : CartBuildInv A arrBase ctBase m0 i hi rem last z) (hi_lt : i < n)
    (hstop : popWhileGt A ⟨i, hi_lt⟩ rem last = (last, rem))
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw0 : z1.regs w0 = i) (hw1 : z1.regs w1 = rem.length) (hw2 : z1.regs w2 = optFinVal last) :
    ∃ z', ExecWithin w cartesianPushCode z1 z' 17 ∧
      CartBuildInv A arrBase ctBase m0 (i + 1) hi_lt (⟨i, hi_lt⟩ :: rem) none z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 := by
  set st := cartesianRun A i hi
  have hsp_le := hinv.hsp_le
  have hpop_eq : popWhileGt A ⟨i, hi_lt⟩ st.stack none = (last, rem) :=
    (hinv.hpop hi_lt).symm.trans hstop
  have hst_R_i : st.right ⟨i, hi_lt⟩ = none := cartesianRun_right_eq_none A hi_lt
  have hrun : cartesianRun A (i + 1) hi_lt = cartesianStep A st ⟨i, hi_lt⟩ := rfl
  have hr1 := hinv.hregs.of_eq_lt15 fun r hr => hregs_lt r (by nat_farkas)
  have hexec : ∃ z', ExecWithin w cartesianPushCode z1 z' 17 ∧
      (∀ r : Fin 28, r.val < 18 → z'.regs r = z1.regs r) ∧
      z'.regs w0 = i + 1 ∧ z'.regs w1 = rem.length + 1 ∧ z'.regs w2 = n ∧
      z'.mem (ctBase + i) = optFinVal last ∧ z'.mem (ctBase + n + i) = n ∧
      z'.mem (ctBase + 2 * n + rem.length) = i ∧
      (∀ p rest, rem = p :: rest → z'.mem (ctBase + n + p.val) = i) ∧
      (∀ a, a ≠ ctBase + i → a ≠ ctBase + n + i → a ≠ ctBase + 2 * n + rem.length →
        (∀ p rest, rem = p :: rest → a ≠ ctBase + n + p.val) → z'.mem a = z.mem a) := by
    cases hrem : rem with
    | nil =>
      subst hrem
      wram_exec * (disch := nat_farkas_disch) [cartesianPushCode, hr1.h0, hr1.h1, hr1.hn, hr1.hL,
        hr1.hR, hr1.hS, hw0, show z1.regs w1 = 0 from hw1, hw2]
      exact ⟨fun r hr18 => by
          simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18],
        by wram_simp, by wram_simp [List.length_nil], by wram_simp,
        by wram_simp (disch := nat_farkas_disch), by wram_simp (disch := nat_farkas_disch),
        by wram_simp [List.length_nil, Function.update_self],
        fun _ _ h => by simp at h, fun a h1 h2 h3 _ =>
          (Function.update_of_ne h3 _ _).trans ((Function.update_of_ne h2 _ _).trans
            ((Function.update_of_ne h1 _ _).trans (hmem_eq ▸ rfl)))⟩
    | cons p rest =>
      subst hrem
      have hp_lt := hinv.hrem_lt p (by simp)
      have hmem_top : z1.mem (ctBase + 2 * n + ((p :: rest).length - 1)) = p.val :=
        hmem_eq.symm ▸ hinv.hstk_mem 0 (Nat.zero_lt_succ _)
      wram_exec * (disch := nat_farkas_disch) [cartesianPushCode, hr1.h0, hr1.h1, hr1.hn, hr1.hL,
        hr1.hR, hr1.hS, hw0, hw1, hw2, show 0 < (p :: rest).length from Nat.succ_pos _, hmem_top]
      exact ⟨fun r hr18 => by
          simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18],
        by wram_simp, by wram_simp, by wram_simp,
        by wram_simp (disch := nat_farkas_disch), by wram_simp (disch := nat_farkas_disch),
        by wram_simp (disch := nat_farkas_disch),
        fun _ _ heq => (List.cons.inj heq).1 ▸ (by wram_simp (disch := nat_farkas_disch)),
        fun a h1 h2 h3 h4 =>
          (Function.update_of_ne h3 _ _).trans ((Function.update_of_ne (h4 p rest rfl) _ _).trans
            ((Function.update_of_ne h2 _ _).trans ((Function.update_of_ne h1 _ _).trans
              (hmem_eq ▸ rfl))))⟩
  obtain ⟨z', he, hr', hw0', hw1', hw2', hmL, hmRi, hmS, hmRp, hmOther⟩ := hexec
  have hr_eq : ∀ r : Fin 28, r.val < 18 → z'.regs r = z.regs r := fun r hr =>
    (hr' r hr).trans (hregs_lt r hr)
  refine ⟨z', he, ⟨hinv.hregs.of_eq_lt15 fun r hr => hr_eq r (by nat_farkas), hw0', hw1', hw2',
      Nat.succ_le_succ hsp_le,
      fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ Nat.lt_succ_self i)
        fun hu' => lt_trans (hinv.hrem_lt u hu') (Nat.lt_succ_self i),
      fun j hj => by
        cases j with
        | zero => simpa using hmS
        | succ j =>
          have hj' : j < rem.length := Nat.lt_of_succ_lt_succ hj
          rw [show (⟨i, hi_lt⟩ :: rem).length - 1 - (j + 1) = rem.length - 1 - j by
              simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm],
            hmOther _ (by nat_farkas) (by nat_farkas) (by nat_farkas)
              fun p _ h => by nat_farkas [hinv.hrem_lt p (h ▸ List.mem_cons_self ..)]]
          exact hinv.hstk_mem j hj',
      fun u hu => by
        simp only [hrun, cartesianStep, hpop_eq]
        by_cases hui : u = i
        · subst hui
          simpa using hmL
        · rw [Function.update_of_ne (fun h => hui (congrArg Fin.val h))]
          exact (hmOther _ (by nat_farkas) (by nat_farkas) (by nat_farkas)
            fun _ _ _ => by nat_farkas).trans (hinv.hL_mem u (by nat_farkas)),
      fun u hu => by
        simp only [hrun, cartesianStep, hpop_eq]
        by_cases hui : u = i
        · subst hui
          cases hrem : rem with
          | nil => simpa [hst_R_i, optFinVal] using hmRi
          | cons p rest =>
            have hne_p : (⟨u, hi_lt⟩ : Fin n) ≠ p :=
              Fin.ne_of_gt (hinv.hrem_lt p (hrem ▸ List.mem_cons_self ..))
            simpa [Function.update_of_ne hne_p, hst_R_i, optFinVal] using hmRi
        · cases hrem : rem with
          | nil =>
            exact (hmOther _ (by nat_farkas) (by nat_farkas) (by nat_farkas)
              fun _ _ h => by simp [hrem] at h).trans (hinv.hR_mem u (by nat_farkas))
          | cons p rest =>
            by_cases hup : u = p.val
            · simpa [show (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) = p from Fin.ext hup, hup,
                optFinVal] using hmRp p rest hrem
            · dsimp only
              rw [Function.update_of_ne (fun h => hup (congrArg Fin.val h))]
              exact (hmOther _ (by nat_farkas) (by nat_farkas) (by nat_farkas) fun p' _ h => by
                cases hrem.symm.trans h
                nat_farkas).trans (hinv.hR_mem u (by nat_farkas)),
      fun _ => by simp [hrun, cartesianStep, hpop_eq],
      fun _ => by simp [hrun, cartesianStep, hpop_eq],
      fun a ha => (hmOther a (by nat_farkas) (by nat_farkas) (by nat_farkas)
        fun p _ h => by nat_farkas [hinv.hrem_lt p (h ▸ List.mem_cons_self ..)]).trans
        (hinv.hframe a ha)⟩,
    fun r _ hr18 => hr_eq r hr18, by nat_farkas [hw0', hw1', hinv.hi_reg, hinv.hsp_reg]⟩

private theorem cartesianStepCode_spec {w n arrBase ctBase : ℕ} {A : Fin n → ℕ} {m0 : ℕ → ℕ}
    (harr_disj : arrBase + n ≤ ctBase) (hfit : Fits w (ctBase + 3 * n))
    (harr_mem : ∀ u (hu : u < n), m0 (arrBase + u) = A ⟨u, hu⟩)
    {i : ℕ} {hi : i ≤ n} {rem : List (Fin n)} {last : Option (Fin n)} {z : Data 28}
    (hinv : CartBuildInv A arrBase ctBase m0 i hi rem last z) (hi_lt : i < n) :
    ∃ z' i', ∃ (hi' : i' ≤ n), ∃ rem' last', ExecWithin w cartesianStepCode z z' 28 ∧
      CartBuildInv A arrBase ctBase m0 i' hi' rem' last' z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 := by
  refine (fun h : WP w cartesianStepCode z fun z' T_s =>
      T_s ≤ 28 ∧ ∃ i', ∃ (hi' : i' ≤ n), ∃ rem' last',
        CartBuildInv A arrBase ctBase m0 i' hi' rem' last' z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 =>
    let ⟨z', _, he, ht, i', hi', rem', last', hci, hfr, hd⟩ := h
    ⟨z', i', hi', rem', last', he.mono ht, hci, hfr, hd⟩) ?_
  cases hrem : rem with
  | nil =>
    have hsp0 : z.regs w1 = 0 := by simpa [hrem] using hinv.hsp_reg
    wram_exec (disch := nat_farkas_disch) [cartesianStepCode, hinv.hregs.h0, hsp0]
    refine WP.of_spec (cartesianPushCode_spec hfit (z := z) (hrem ▸ hinv) hi_lt rfl rfl
      (fun _ _ => rfl) hinv.hi_reg (by simpa [hrem] using hinv.hsp_reg) hinv.hlast_reg) ?_
    rintro z' ⟨hci, hfr, hd⟩
    exact ⟨by nat_farkas, i + 1, hi_lt, [⟨i, hi_lt⟩], none, hci, hfr, hd⟩
  | cons top rest =>
    subst hrem
    have hsp_eq : z.regs w1 = (top :: rest).length := hinv.hsp_reg
    have hsp_le_i : (top :: rest).length ≤ i := hinv.hsp_le
    have hmem_top : z.mem (ctBase + 2 * n + ((top :: rest).length - 1)) = top.val :=
      hinv.hstk_mem 0 (Nat.zero_lt_succ _)
    have hmem_Ai : z.mem (arrBase + i) = A ⟨i, hi_lt⟩ := by
      rw [hinv.hframe _ (by nat_farkas)]
      exact harr_mem i hi_lt
    have hmem_At : z.mem (arrBase + top.val) = A top := by
      rw [hinv.hframe _ (by nat_farkas)]
      exact harr_mem top.val top.isLt
    wram_exec * (disch := nat_farkas_disch) [cartesianStepCode, hinv.hregs.h0, hinv.hregs.h1,
      hinv.hregs.harr, hinv.hregs.hS, hinv.hi_reg, hsp_eq,
      show 0 < (top :: rest).length from Nat.succ_pos _, hmem_top, hmem_Ai, hmem_At]
    · refine ⟨i, hi, rest, some top, ?_, fun r _ hr18 => by
          simp (discharger := decide) only [regs_set_of_lt18 hr18],
        by
          wram_simp [hinv.hi_reg, hsp_eq, List.length_cons]
          nat_farkas⟩
      exact
        { hregs := hinv.hregs.of_eq_lt15 fun r hr => by
            simp (discharger := decide) only [regs_set_of_lt18 (by nat_farkas : r.val < 18)]
          hi_reg := by wram_simp [hinv.hi_reg]
          hsp_reg := by
            wram_simp
            simp
          hlast_reg := by wram_simp [optFinVal]
          hsp_le := by
            simp only [List.length_cons] at hsp_le_i
            nat_farkas
          hrem_lt := fun u hu => hinv.hrem_lt u (List.mem_cons_of_mem top hu)
          hstk_mem := fun j hj => by
            wram_simp
            have hidx : rest.length - 1 - j = (top :: rest).length - 1 - (j + 1) := by
              rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm]
            rw [hidx]
            exact hinv.hstk_mem (j + 1) (Nat.succ_lt_succ hj)
          hL_mem := by
            wram_simp
            exact hinv.hL_mem
          hR_mem := by
            wram_simp
            exact hinv.hR_mem
          hpop := fun hlt => by
            have h1 := hinv.hpop hlt
            dsimp only [popWhileGt] at h1
            simpa [hc] using h1
          hdone := fun h => False.elim (by nat_farkas)
          hframe := by
            wram_simp
            exact hinv.hframe }
    · have hstop : popWhileGt A ⟨i, hi_lt⟩ (top :: rest) last = (last, top :: rest) := by
        simp [popWhileGt, hc]
      refine WP.of_spec (cartesianPushCode_spec hfit (z := z) hinv hi_lt hstop rfl
        (fun r hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18])
        (by wram_simp [hinv.hi_reg]) (by wram_simp [hsp_eq]) (by wram_simp [hinv.hlast_reg])) ?_
      rintro z' ⟨hci, hfr, hd⟩
      exact ⟨by nat_farkas, i + 1, hi_lt, ⟨i, hi_lt⟩ :: top :: rest, none, hci, hfr, hd⟩

/-- **Linear-time Word-RAM Cartesian tree theorem:** `cartesianBuildCode` constructs the exact
Cartesian tree of `A : Fin n → ℕ` (`1 ≤ n`) in `60 * n + 12` instructions, writing `left` and
`right` child arrays into `[ctBase, ctBase + 2 * n)` and returning `(cartesianTree A hn).root` in
`w0` and `ctBase` in `w1`. -/
theorem cartesianBuildCode_spec {w n arrBase ctBase : ℕ} (A : Fin n → ℕ) (hn : 1 ≤ n)
    (harr_disj : arrBase + n ≤ ctBase) (hfit : Fits w (ctBase + 3 * n)) {x : Data 28}
    (harr_mem : ∀ u (hu : u < n), x.mem (arrBase + u) = A ⟨u, hu⟩)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = arrBase) (hw1 : x.regs w1 = ctBase) :
    ∃ y, ExecWithin w cartesianBuildCode x y (60 * n + 12) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      y.regs w0 = (cartesianTree A hn).root.val ∧ y.regs w1 = ctBase ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ u : Fin n, y.mem (ctBase + u.val) = optFinVal ((cartesianRun A n le_rfl).left u) ∧
        y.mem (ctBase + n + u.val) = optFinVal ((cartesianRun A n le_rfl).right u)) ∧
      (∀ a, ¬(ctBase ≤ a ∧ a < ctBase + 3 * n) → y.mem a = x.mem a) := by
  wram_exec * (disch := nat_farkas_disch) [cartesianBuildCode, h0, h1, h2, hn_reg, hw0, hw1]
  let I (z : Data 28) : Prop :=
    (∃ i, ∃ (hi : i ≤ n), ∃ rem last, CartBuildInv A arrBase ctBase x.mem i hi rem last z) ∧
    ∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z.regs r = x.regs r
  let meas (z : Data 28) : ℕ := 2 * (n - z.regs w0) + z.regs w1
  refine WP.of_spec (ExecWithin.loop_invariant (T := 28) I meas
    (fun s ⟨⟨i, hi, rem, last, hinv⟩, hfr⟩ hc => by
      have hi_lt : i < n := by simpa only [Cond.holds_lt, hinv.hi_reg, hinv.hregs.hn] using hc
      obtain ⟨s', i', hi', rem', last', he, hinv', hfr', hdec⟩ :=
        cartesianStepCode_spec harr_disj hfit harr_mem hinv hi_lt
      exact ⟨s', he, ⟨⟨i', hi', rem', last', hinv'⟩,
        fun r hr15 hr18 => (hfr' r hr15 hr18).trans (hfr r hr15 hr18)⟩, hdec⟩) ?_) ?_
  · refine ⟨⟨0, Nat.zero_le n, [], none, ?_⟩, fun r hr15 hr18 => by
      simp (discharger := decide) only [regs_set_of_lt18 hr18, regs_set_of_ge15 hr15]⟩
    exact
      { hregs := ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [hn_reg],
          by wram_simp, by wram_simp, by wram_simp, by
            wram_simp
            nat_farkas⟩
        hi_reg := by wram_simp
        hsp_reg := by wram_simp [List.length_nil]
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := Nat.zero_le 0
        hrem_lt := fun _ h => by simp at h
        hstk_mem := fun _ hj => by simp at hj
        hL_mem := fun _ hu => False.elim (by nat_farkas)
        hR_mem := fun _ hu => False.elim (by nat_farkas)
        hpop := fun _ => rfl
        hdone := fun h => False.elim (by nat_farkas)
        hframe := fun _ _ => by wram_simp }
  · rintro y1 ⟨⟨⟨i, hi, rem, last, hinv⟩, hfr⟩, hstop⟩
    have hi_eq : i = n := by
      simp only [Cond.holds_lt, hinv.hi_reg, hinv.hregs.hn, not_lt] at hstop
      nat_farkas
    subst hi_eq
    have hrem_eq : rem = (cartesianRun A i le_rfl).stack := hinv.hdone rfl
    have hne : rem ≠ [] := hrem_eq.symm ▸ cartesianRun_stack_ne_nil A hn
    have hrt_mem : y1.mem (ctBase + 2 * i) = (cartesianTree A hn).root.val := by
      have h0 := hinv.hstk_mem (rem.length - 1)
        (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)
      rw [Nat.sub_self, Nat.add_zero] at h0
      rw [h0, ← List.getLast_eq_getElem hne, cartesianTree_root_eq]
      congr 1
      simp [hrem_eq]
    wram_exec (disch := nat_farkas_disch) [hinv.hregs.hS, hinv.hregs.hL, hrt_mem]
    refine ⟨by
        dsimp only [meas]
        wram_simp
        nat_farkas,
      by wram_simp [hinv.hregs.h0], by wram_simp [hinv.hregs.h1], by wram_simp [hinv.hregs.h2],
      by wram_simp [hinv.hregs.hn], by wram_simp, by wram_simp,
      fun r hr15 hr18 => by
        simp (discharger := decide) only [regs_set_of_lt18 hr18]
        exact hfr r hr15 hr18,
      fun u => by
        wram_simp
        exact ⟨hinv.hL_mem u.val u.isLt, hinv.hR_mem u.val u.isLt⟩,
      by
        wram_simp
        exact hinv.hframe⟩

/-! ### Linear-Time Cartesian-to-CSR Conversion -/

/-- Shared child-emission subprogram: reads `arrReg[w0]`, and if `< nVerts` appends it to
`padBase[w1]` and increments `w1`. -/
private def emitOptChildCode (arrReg : Fin 28) : Code .standard 28 := ram[
  w4 ← arrReg + w0;
  w4 ← *w4;
  if w4 < nVerts then [
    w5 ← padBase + w1;
    *w5 ← w4;
    w1 ← w1 + one
  ] else [
    w4 ← w4
  ] ]

/-- Specification of `emitOptChildCode`: executes in at most 8 instructions, preserving all
registers `≤ 18` (`0..17` and `w0`) and updating `padBase[e0]` when `child = some c`. -/
private theorem emitOptChildCode_spec {w n : ℕ} (arrReg : Fin 28) (arrBase chB u e0 : ℕ)
    (child : Option (Fin n)) {z : Data 28}
    (h1 : z.regs one = 1) (hn : z.regs nVerts = n) (harr : z.regs arrReg = arrBase)
    (hch : z.regs padBase = chB) (hw0 : z.regs w0 = u) (hw1 : z.regs w1 = e0)
    (hmem : z.mem (arrBase + u) = optFinVal child)
    (hf_arr : Fits w (arrBase + u)) (hf_ch : Fits w (chB + e0)) (hf_e1 : Fits w (e0 + 1)) :
    ∃ z', ExecWithin w (emitOptChildCode arrReg) z z' 8 ∧
      (∀ r : Fin 28, r.val ≤ 18 → z'.regs r = z.regs r) ∧
      z'.regs w1 = e0 + child.toList.length ∧
      (∀ i (hi : i < child.toList.length), z'.mem (chB + (e0 + i)) = (child.toList[i]'hi).val) ∧
      (∀ a, (1 ≤ child.toList.length → a ≠ chB + e0) → z'.mem a = z.mem a) := by
  cases child with
  | none =>
    have hmem' : z.mem (arrBase + u) = n := hmem
    wram_exec (disch := nat_farkas_disch) [emitOptChildCode, hn, harr, hw0, hmem', hf_arr]
    exact ⟨fun r hr => by
        have h4 : r ≠ w4 := fun h => by simp [h, w4] at hr
        rw [Data.set_regs_of_ne h4, Data.set_regs_of_ne h4, Data.set_regs_of_ne h4],
      by wram_simp [hw1, Option.toList_none, List.length_nil],
      fun _ hi => by simp at hi, fun _ _ => rfl⟩
  | some c =>
    have hmem' : z.mem (arrBase + u) = c.val := hmem
    wram_exec (disch := nat_farkas_disch) [emitOptChildCode, h1, hn, harr, hch, hw0, hw1, hmem',
      c.isLt, hf_arr, hf_ch, hf_e1]
    exact ⟨fun r hr => by
        have h1' : r ≠ w1 := fun h => by simp [h, w1] at hr
        have h4 : r ≠ w4 := fun h => by simp [h, w4] at hr
        have h5 : r ≠ w5 := fun h => by simp [h, w5] at hr
        rw [Data.set_regs_of_ne h1', Data.write_regs, Data.set_regs_of_ne h5,
          Data.set_regs_of_ne h4, Data.set_regs_of_ne h4],
      by wram_simp [Option.toList_some, List.length_singleton], fun i hi => by
        have hi0 : i = 0 := by
          simp only [Option.toList_some, List.length_singleton] at hi
          nat_farkas
        subst hi0
        simp only [Nat.add_zero, Option.toList_some, List.getElem_singleton]
        wram_simp,
      fun a ha => Function.update_of_ne (ha (by simp)) _ _⟩

/-- One step of `cartesianToCSRCode`: emits `offset[u]` and appends `left[u]` / `right[u]`
(when `< n`) to `flatChildren`. -/
private def cartesianToCSRStepCode : Code .standard 28 := ram[
  w4 ← numBlk + w0;
  *w4 ← w1;
  ⟪emitOptChildCode blkSize⟫;
  ⟪emitOptChildCode blkSq⟫;
  w0 ← w0 + one ]

/-- Linear-time converter from `(left, right)` Cartesian tree arrays at `ctBase` to CSR `(offset,
flatChildren)` at `offBase = ctBase + 3 * n` and `childBase = ctBase + 4 * n + 1`. -/
def cartesianToCSRCode : Code .standard 28 := ram[
  blkSize ← w0;
  blkSq ← w0 + nVerts;
  numBlk ← blkSq + nVerts;
  numBlk ← numBlk + nVerts;
  padBase ← numBlk + nVerts;
  padBase ← padBase + one;
  w0 ← zero;
  w1 ← zero;
  while w0 < nVerts do [
    ⟪cartesianToCSRStepCode⟫
  ];
  w4 ← numBlk + nVerts;
  *w4 ← w1 ]

/-- `cartesianToCSRCode` never reads physical word width. -/
theorem cartesianToCSRCode_not_readsWidth : ¬cartesianToCSRCode.ReadsWidth := by decide

/-- `cartesianToCSRCode` is deterministic (`rand`-free). -/
theorem cartesianToCSRCode_isRandFree : cartesianToCSRCode.IsRandFree := by decide

/-- **Linear-time Word-RAM Cartesian-to-CSR theorem:** `cartesianToCSRCode` converts the `(left,
right)` arrays at `[ctBase, ctBase + 2 * n)` into the exact CSR arrays `(childOffset, flatChildren)`
of `cartesianTree A hn` at `[ctBase + 3 * n, ctBase + 5 * n)` in `22 * n + 12` instructions. -/
theorem cartesianToCSRCode_spec {w n ctBase : ℕ} (A : Fin n → ℕ) (hn : 1 ≤ n)
    (hfit : Fits w (ctBase + 5 * n)) {x : Data 28}
    (hLR : ∀ u : Fin n, x.mem (ctBase + u.val) = optFinVal ((cartesianRun A n le_rfl).left u) ∧
      x.mem (ctBase + n + u.val) = optFinVal ((cartesianRun A n le_rfl).right u))
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = ctBase) :
    ∃ y, ExecWithin w cartesianToCSRCode x y (22 * n + 12) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ u ≤ n, y.mem (ctBase + 3 * n + u) = (cartesianTree A hn).childOffset u) ∧
      (∀ e (he : e < n - 1), y.mem (ctBase + 4 * n + 1 + e) =
        ((cartesianTree A hn).flatChildren[e]'((RootedTree.length_flatChildren _).symm ▸ he)).val) ∧
      (∀ a, ¬(ctBase + 3 * n ≤ a ∧ a < ctBase + 5 * n) → y.mem a = x.mem a) := by
  set T := cartesianTree A hn
  set st := cartesianRun A n le_rfl
  set offB := ctBase + 3 * n
  set chB := ctBase + 4 * n + 1
  wram_exec * (disch := nat_farkas_disch) [cartesianToCSRCode, h0, h1, hn_reg, hw0]
  have hoff_eq : ctBase + n + n + n = offB := by nat_farkas
  have hch_eq_base : offB + n + 1 = chB := by nat_farkas
  wram_loop_count
    (fun u z => u ≤ n ∧ z.regs w1 = T.childOffset u ∧
      (∀ k < u, z.mem (offB + k) = T.childOffset k) ∧
      (∀ e (he : e < n - 1), e < T.childOffset u → z.mem (chB + e) =
        (T.flatChildren[e]'(T.length_flatChildren.symm ▸ he)).val) ∧
      (∀ a, ¬(offB ≤ a ∧ a < ctBase + 5 * n) → z.mem a = x.mem a))
    limit n cost 20 [hn_reg, Nat.zero_le]
  · exact ⟨by simp [RootedTree.childOffset], fun _ _ h => by simp [RootedTree.childOffset] at h⟩
  · intro u hu_lt vr mem hu ⟨_, hze, hzoff, hzch, hzout⟩
    set lc := st.left ⟨u, hu_lt⟩
    set rc := st.right ⟨u, hu_lt⟩
    have hch_eq : T.children ⟨u, hu_lt⟩ = lc.toList ++ rc.toList :=
      cartesianTree_children_eq A hn ⟨u, hu_lt⟩
    have hoff_succ := T.childOffset_succ hu_lt
    have hch_len : (T.children ⟨u, hu_lt⟩).length = lc.toList.length + rc.toList.length :=
      hch_eq ▸ List.length_append
    have hoff_u1_le : T.childOffset (u + 1) ≤ n - 1 := T.childOffset_n ▸ T.childOffset_mono hu_lt
    wram_exec * (disch := nat_farkas_disch) [cartesianToCSRStepCode, hoff_eq, hu, hze]
    refine WP.of_spec (emitOptChildCode_spec blkSize ctBase chB u (T.childOffset u) lc
      (by wram_simp [h1]) (by wram_simp [hn_reg]) (by wram_simp)
      (by wram_simp [hoff_eq, hch_eq_base]) (by wram_simp [hu]) (by wram_simp [hze])
      (by wram_simp (disch := nat_farkas_disch)
        [hzout (ctBase + u) (by nat_farkas), (hLR ⟨u, hu_lt⟩).1, lc])
      (by nat_farkas) (by nat_farkas) (by nat_farkas)) ?_
    rintro z1 ⟨hz1r, hz1w1, hz1mL, hz1oth⟩
    refine WP.seq <| WP.of_spec (emitOptChildCode_spec blkSq (ctBase + n) chB u
      (T.childOffset u + lc.toList.length) rc
      ((hz1r one (by decide)).trans (by wram_simp [h1]))
      ((hz1r nVerts (by decide)).trans (by wram_simp [hn_reg]))
      ((hz1r blkSq (by decide)).trans (by wram_simp))
      ((hz1r padBase (by decide)).trans (by wram_simp [hoff_eq, hch_eq_base]))
      ((hz1r w0 (by decide)).trans (by wram_simp [hu])) hz1w1
      (by wram_simp (disch := nat_farkas_disch) [hz1oth (ctBase + n + u) fun _ => by nat_farkas,
        hzout (ctBase + n + u) (by nat_farkas), (hLR ⟨u, hu_lt⟩).2, rc])
      (by nat_farkas) (by nat_farkas) (by nat_farkas)) ?_
    rintro z2 ⟨hz2r, hz2w1, hz2mR, hz2oth⟩
    wram_exec * (disch := nat_farkas_disch) [
      show z2.regs one = 1 from
        (hz2r one (by decide)).trans ((hz1r one (by decide)).trans (by wram_simp [h1])),
      show z2.regs w0 = u from
        (hz2r w0 (by decide)).trans ((hz1r w0 (by decide)).trans (by wram_simp [hu]))]
    refine ⟨by wram_simp, by nat_farkas,
      by wram_simp [hz2w1, hoff_succ, hch_len, Nat.add_assoc],
      fun k hk => ?_, fun e he he_lt => ?_, fun a ha => ?_⟩
    · rw [Data.set_mem, hz2oth _ fun _ => by nat_farkas, hz1oth _ fun _ => by nat_farkas]
      by_cases hku : k = u
      · exact hku ▸ by wram_simp
      · wram_simp (disch := nat_farkas_disch) [hzoff k (by nat_farkas)]
    · by_cases he_old : e < T.childOffset u
      · wram_simp (disch := nat_farkas_disch) [hz2oth (chB + e) fun _ => by nat_farkas,
          hz1oth (chB + e) fun _ => by nat_farkas, hzch e he he_old]
      · have hj_lt : e - T.childOffset u < (T.children ⟨u, hu_lt⟩).length := by nat_farkas
        have he_eq : T.childOffset u + (e - T.childOffset u) = e := by nat_farkas
        rw [show (T.flatChildren[e]'(T.length_flatChildren.symm ▸ he)).val =
            ((T.children ⟨u, hu_lt⟩)[e - T.childOffset u]'hj_lt).val by
          simpa [he_eq] using congrArg Fin.val (T.flatChildren_getElem ⟨u, hu_lt⟩ hj_lt).2]
        by_cases heL : e < T.childOffset u + lc.toList.length
        · have hle : e - T.childOffset u < lc.toList.length := by nat_farkas
          rw [Data.set_mem, hz2oth _ fun _ => by nat_farkas]
          simpa [hch_eq, List.getElem_append_left hle, he_eq] using hz1mL (e - T.childOffset u) hle
        · have hre : e - (T.childOffset u + lc.toList.length) < rc.toList.length := by nat_farkas
          have hge : lc.toList.length ≤ e - T.childOffset u := by nat_farkas
          simpa [Data.set_mem, hch_eq, List.getElem_append_right hge, Nat.sub_sub,
            show T.childOffset u + lc.toList.length +
              (e - (T.childOffset u + lc.toList.length)) = e by nat_farkas]
            using hz2mR (e - (T.childOffset u + lc.toList.length)) hre
    · wram_simp (disch := nat_farkas_disch) [hz2oth a fun _ => by nat_farkas,
        hz1oth a fun _ => by nat_farkas, hzout a ha]
  · intro vr mem _ ⟨_, hye, hyoff, hych, hyout⟩
    wram_exec * (disch := nat_farkas_disch) [hn_reg, hoff_eq, hye]
    refine ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [hn_reg],
      fun r hr12 hr18 => ?_, fun u hu => ?_,
      fun e he => by wram_simp (disch := nat_farkas_disch) [hych e he (T.childOffset_n ▸ he)],
      fun a ha => by wram_simp (disch := nat_farkas_disch) [hyout a ha]⟩
    · obtain ⟨hp, hw0', hw1', hw4', hblk, hblkSq, hnb, hpad⟩ :
          Code.Preserves r cartesianToCSRStepCode ∧ r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w4 ∧ r ≠ blkSize ∧
          r ≠ blkSq ∧ r ≠ numBlk ∧ r ≠ padBase := by
        revert r hr12 hr18
        decide +kernel
      wram_simp [hw0', hw1', hw4', hblk, hblkSq, hnb, hpad, Data.havoc_regs_of_preserves hp]
    · by_cases hun : u = n
      · exact hun ▸ by wram_simp
      · wram_simp (disch := nat_farkas_disch) [hyoff u (by nat_farkas)]

/-! ### General Array Batch RMQ Program (`O(n + q)` time from `State.init`) -/

/-- Batch general-array RMQ input instance: an arbitrary array `arr : Fin n → ℕ` (`0 < n`) and a
list of valid query ranges `(l, r)` with `l ≤ r`. -/
structure RMQInput where
  /-- Array length (`0 < n`). -/
  n : ℕ
  /-- Positivity proof (`0 < n`). -/
  n_pos : 0 < n
  /-- Arbitrary natural-number array `A : Fin n → ℕ`. -/
  arr : Fin n → ℕ
  /-- Query ranges `(l, r)` with `l ≤ r`. -/
  queries : List (Fin n × Fin n)
  /-- Every query satisfies `l ≤ r`. -/
  queries_le : ∀ p ∈ queries, p.1.val ≤ p.2.val

/-- Canonical Word-RAM input tape encoding for general array RMQ:
`[n, q, A[0], ..., A[n-1], l_0, r_0, ..., l_{q-1}, r_{q-1}]`. -/
@[expose] def encodeRMQInput (inp : RMQInput) : List ℕ :=
  [inp.n, inp.queries.length] ++ (List.finRange inp.n).map inp.arr ++
    inp.queries.flatMap (fun p => [p.1.val, p.2.val])

/-- Exact RMQ answer list computed via LCA on the Cartesian tree of `inp.arr`. -/
@[expose] def rmqBatchAnswers (inp : RMQInput) : List ℕ :=
  inp.queries.map (fun p => ((cartesianTree inp.arr inp.n_pos).lca p.1 p.2).val)

/-- Length of `rmqBatchAnswers inp` equals `inp.queries.length`. -/
theorem length_rmqBatchAnswers (inp : RMQInput) :
    (rmqBatchAnswers inp).length = inp.queries.length := by
  simp [rmqBatchAnswers]

/-- Every decoded answer of `rmqBatchAnswers inp` is `some k` where `k` is an exact RMQ minimum
index on `inp.arr`. -/
theorem decodeAnswer_rmqBatch (inp : RMQInput) {j : ℕ} (hj : j < inp.queries.length) :
    ∃ k, decodeAnswer (rmqBatchAnswers inp) j = some k ∧
      IsRMQ (fun m => if hm : m < inp.n then inp.arr ⟨m, hm⟩ else 0)
        inp.queries[j].1.val inp.queries[j].2.val k := by
  refine ⟨((cartesianTree inp.arr inp.n_pos).lca inp.queries[j].1 inp.queries[j].2).val,
    by simp [decodeAnswer, rmqBatchAnswers, hj], ?_⟩
  have hle : inp.queries[j].1.val ≤ inp.queries[j].2.val :=
    inp.queries_le _ (List.getElem_mem hj)
  have hrmq := isRMQ_lca_cartesianTree inp.arr inp.n_pos hle inp.queries[j].2.isLt
  refine ⟨hrmq.left_le, hrmq.le_right, fun k hlk hkr => ?_⟩
  have hkn : k < inp.n := lt_of_le_of_lt hkr inp.queries[j].2.isLt
  have hln : ((cartesianTree inp.arr inp.n_pos).lca inp.queries[j].1 inp.queries[j].2).val <
      inp.n := Fin.isLt _
  simpa [hln, hkn] using hrmq.min_le k hlk hkr

/-- Initial tape layout lemma for `Data.init (encodeRMQInput inp)`. -/
private theorem init_rmq_mem (inp : RMQInput) :
    (Data.init (encodeRMQInput inp) : Data 28).mem 1 = inp.n ∧
    (Data.init (encodeRMQInput inp) : Data 28).mem 2 = inp.queries.length ∧
    (∀ u (hu : u < inp.n),
      (Data.init (encodeRMQInput inp) : Data 28).mem (3 + u) = inp.arr ⟨u, hu⟩) ∧
    (∀ j (hj : j < inp.queries.length),
      (Data.init (encodeRMQInput inp) : Data 28).mem (3 + inp.n + 2 * j) =
        inp.queries[j].1.val ∧
      (Data.init (encodeRMQInput inp) : Data 28).mem (3 + inp.n + 2 * j + 1) =
        inp.queries[j].2.val) := by
  refine ⟨by simp [encodeRMQInput], by simp [encodeRMQInput], fun u hu => ?_, fun j hj => ?_⟩
  · have h := Data.init_mem_slice (r := 28) (encodeRMQInput inp) [inp.n, inp.queries.length]
      ((List.finRange inp.n).map inp.arr)
      (inp.queries.flatMap fun p => [p.1.val, p.2.val])
      (addr := 3 + u) (i := u) (by simp [encodeRMQInput]) (by simp [hu]) rfl
    simpa using h
  · set hdr := [inp.n, inp.queries.length] ++ (List.finRange inp.n).map inp.arr
    have hlen : hdr.length + 1 = 3 + inp.n := by
      simp only [hdr, List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_finRange]
      nat_farkas
    have h := Data.init_mem_flatMap_pair (r := 28) hdr inp.queries
      (fun p => p.1.val) (fun p => p.2.val) hj
    simp only [hlen] at h
    exact h

/-- First half of `rmqCode`: reads header, builds the Cartesian tree, converts to CSR, and
computes its Euler tour in `O(n)` time. -/
private def rmqBuildTourCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  two ← #2;
  nVerts ← *one;
  qCount ← *two;
  w4 ← #3;
  qBase ← w4 + nVerts;
  w1 ← two * qCount;
  w1 ← qBase + w1;
  w0 ← w4;
  ⟪cartesianBuildCode⟫;
  tourBase ← w0;
  w0 ← w1;
  firstBase ← w1;
  ⟪cartesianToCSRCode⟫;
  w0 ← tourBase;
  w1 ← firstBase + nVerts;
  w1 ← w1 + nVerts;
  w1 ← w1 + nVerts;
  w2 ← w1 + nVerts;
  w2 ← w2 + one;
  w3 ← w2 + nVerts;
  w3 ← w3 - one;
  ⟪eulerTourCode⟫ ]

/-- **Complete Farach-Colton–Bender `⟨O(n), O(1)⟩` Word-RAM RMQ program code:** builds the
Cartesian tree in `O(n)`, converts to CSR in `O(n)`, computes its Euler tour in `O(n)`, builds the
Four-Russians `±1` RMQ index in `O(n)`, and answers every RMQ query in `O(1)` worst-case time. -/
def rmqCode : Code .standard 28 := .seq rmqBuildTourCode lcaIndexAndQueryCode

/-- Compiled canonical Word-RAM `Program` for general array RMQ (`O(n)` build + `O(1)`/query). -/
def rmqProgram : Program .standard 28 := rmqCode.program out

/-- `rmqCode` never reads physical word width. -/
theorem rmqCode_not_readsWidth : ¬rmqCode.ReadsWidth := by
  simp only [rmqCode, rmqBuildTourCode, Code.ReadsWidth, cartesianBuildCode_not_readsWidth,
    cartesianToCSRCode_not_readsWidth, eulerTourCode_not_readsWidth,
    lcaIndexAndQueryCode_not_readsWidth]
  decide

/-- `rmqCode` is deterministic (`rand`-free). -/
theorem rmqCode_isRandFree : rmqCode.IsRandFree := by
  simp only [rmqCode, rmqBuildTourCode, Code.IsRandFree, cartesianBuildCode_isRandFree,
    cartesianToCSRCode_isRandFree, eulerTourCode_isRandFree, lcaIndexAndQueryCode_isRandFree]
  decide

/-- `rmqProgram` never reads physical word width. -/
theorem rmqProgram_not_readsWidth : ¬rmqProgram.ReadsWidth :=
  Code.not_readsWidth_program rmqCode_not_readsWidth out

/-- `rmqProgram` is deterministic (`rand`-free). -/
theorem rmqProgram_isRandFree : rmqProgram.IsRandFree :=
  Code.isRandFree_program.mpr rmqCode_isRandFree

/-- Postcondition of `rmqBuildTourCode`: Euler tour, depth, first-occurrence, and query arrays
ready for `lcaIndexAndQueryCode`. -/
private structure RMQTourState (inp : RMQInput) (y : Data 28) : Prop where
  h0 : y.regs zero = 0
  h1 : y.regs one = 1
  h2 : y.regs two = 2
  hn : y.regs nVerts = inp.n
  hm : y.regs mLen = 2 * inp.n - 1
  htb : y.regs tourBase = (3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 2 * inp.n
  hfb : y.regs firstBase = (3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 6 * inp.n - 2
  hqb : y.regs qBase = 3 + inp.n
  hqc : y.regs qCount = inp.queries.length
  htour : ∀ i (hi : i < 2 * inp.n - 1),
    y.mem ((3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 2 * inp.n + i) =
      ((cartesianTree inp.arr inp.n_pos).eulerTour[i]'
        ((RootedTree.length_eulerTour _).symm ▸ hi)).val ∧
    y.mem ((3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 4 * inp.n - 1 + i) =
      (cartesianTree inp.arr inp.n_pos).eulerDepth i
  hfirst : ∀ v : Fin inp.n,
    y.mem ((3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 6 * inp.n - 2 + v.val) =
      (cartesianTree inp.arr inp.n_pos).firstOcc v
  hqs : ∀ j (hj : j < inp.queries.length),
    y.mem (3 + inp.n + 2 * j) = inp.queries[j].1.val ∧
    y.mem (3 + inp.n + 2 * j + 1) = inp.queries[j].2.val

/-- Execution certificate for `rmqBuildTourCode`: builds the Cartesian tree, CSR arrays, and Euler
tour of `inp.arr` in `146 * n + 69` instructions. -/
private theorem rmqBuildTourCode_spec {w : ℕ} (inp : RMQInput)
    (hw : Fits w (38 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w rmqBuildTourCode (Data.init (encodeRMQInput inp)) y (146 * inp.n + 69) ∧
      RMQTourState inp y := by
  set n := inp.n
  set q := inp.queries.length
  set T := cartesianTree inp.arr inp.n_pos
  set ctBase := 3 + n + 2 * q
  set etBase := ctBase + 5 * n
  have hn : 1 ≤ n := inp.n_pos
  obtain ⟨hn1, hq2, harr_m, hq_m⟩ := init_rmq_mem inp
  wram_exec * (disch := nat_farkas_disch) [rmqBuildTourCode, hn1, hq2]
  refine WP.of_spec (cartesianBuildCode_spec inp.arr hn (arrBase := 3) (ctBase := ctBase)
    (by nat_farkas) (by nat_farkas) harr_m (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp [n]) (by wram_simp) (by wram_simp [ctBase, n, q])) ?_
  rintro y1 ⟨hy1_0, hy1_1, hy1_2, hy1_n, hy1_rt, hy1_ct, hy1_hi, hy1_LR, hy1_frame⟩
  have hy1_qb : y1.regs qBase = 3 + n :=
    (hy1_hi qBase (by decide) (by decide)).trans (by wram_simp [n])
  have hy1_qc : y1.regs qCount = q :=
    (hy1_hi qCount (by decide) (by decide)).trans (by wram_simp [q])
  wram_exec (disch := nat_farkas_disch) [hy1_rt, hy1_ct]
  refine WP.of_spec (cartesianToCSRCode_spec inp.arr hn (ctBase := ctBase) (by nat_farkas)
    hy1_LR (by wram_simp [hy1_0]) (by wram_simp [hy1_1]) (by wram_simp [hy1_2])
    (by wram_simp [hy1_n]) (by wram_simp)) ?_
  rintro y2 ⟨hy2_0, hy2_1, hy2_2, hy2_n, hy2_hi, hy2_off, hy2_ch, hy2_frame⟩
  have hy2_rt : y2.regs tourBase = T.root.val :=
    (hy2_hi tourBase (by decide) (by decide)).trans (by wram_simp [T])
  have hy2_ct : y2.regs firstBase = ctBase :=
    (hy2_hi firstBase (by decide) (by decide)).trans (by wram_simp)
  have hy2_qb : y2.regs qBase = 3 + n :=
    (hy2_hi qBase (by decide) (by decide)).trans (by wram_simp [hy1_qb])
  have hy2_qc : y2.regs qCount = q :=
    (hy2_hi qCount (by decide) (by decide)).trans (by wram_simp [hy1_qc])
  wram_exec * (disch := nat_farkas_disch) [hy2_1, hy2_n, hy2_rt, hy2_ct]
  refine WP.of_spec (eulerTourCode_spec T (offBase := ctBase + 3 * n)
    (childBase := ctBase + 4 * n + 1) (etBase := etBase) hn (by nat_farkas) (by nat_farkas)
    (by nat_farkas) hy2_off hy2_ch (by wram_simp [hy2_0]) (by wram_simp [hy2_1])
    (by wram_simp [hy2_2]) (by wram_simp [hy2_n]) (by wram_simp)
    (by
      wram_simp
      nat_farkas)
    (by
      wram_simp
      nat_farkas)
    (by
      wram_simp [etBase]
      nat_farkas)) ?_
  rintro y3 ⟨hy3_0, hy3_1, hy3_2, hy3_n, hy3_m, hy3_tb, hy3_fb, hy3_hi, hy3_tour, hy3_first,
    hy3_frame⟩
  refine ⟨by nat_farkas,
    { h0 := hy3_0
      h1 := hy3_1
      h2 := hy3_2
      hn := hy3_n
      hm := hy3_m
      htb := hy3_tb
      hfb := hy3_fb
      hqb := (hy3_hi qBase (by decide) (by decide)).trans (by wram_simp [hy2_qb, n])
      hqc := (hy3_hi qCount (by decide) (by decide)).trans (by wram_simp [hy2_qc, q])
      htour := hy3_tour
      hfirst := hy3_first
      hqs := fun j hj => by
        rw [hy3_frame _ (by nat_farkas), hy3_frame _ (by nat_farkas)]
        simp only [Data.set_mem]
        rw [hy2_frame _ (by nat_farkas), hy2_frame _ (by nat_farkas)]
        simp only [Data.set_mem]
        rw [hy1_frame _ (by nat_farkas), hy1_frame _ (by nat_farkas)]
        exact hq_m j hj }⟩

/-- End-to-end execution theorem for `rmqCode`: computes `rmqBatchAnswers inp` in
`640 * n + 87 * q + 141` instructions (`O(n + q)` time, `O(n + q)` space). -/
theorem rmqCode_exec {w : ℕ} (inp : RMQInput)
    (hw : Fits w (38 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w rmqCode (Data.init (encodeRMQInput inp)) y
        (640 * inp.n + 87 * inp.queries.length + 141) ∧
      outputList y.mem (y.regs out) = rmqBatchAnswers inp ∧
      Fits w (y.regs out + (rmqBatchAnswers inp).length) := by
  set n := inp.n
  set q := inp.queries.length
  set T := cartesianTree inp.arr inp.n_pos
  set etBase := 3 + n + 2 * q + 5 * n
  have hn : 1 ≤ n := inp.n_pos
  wram_exec (disch := nat_farkas_disch) [rmqCode]
  refine WP.of_spec (rmqBuildTourCode_spec inp hw) ?_
  rintro y3 hy3
  refine WP.of_spec (lcaIndexAndQueryCode_spec T inp.queries (etBase := etBase)
    (qBaseVal := 3 + n) hn (by nat_farkas) (by nat_farkas)
    hy3.h0 hy3.h1 hy3.h2 hy3.hn hy3.hm hy3.htb hy3.hfb hy3.hqb hy3.hqc
    hy3.htour hy3.hfirst hy3.hqs) ?_
  rintro y ⟨hlist, hfit_out⟩
  refine ⟨by nat_farkas, hlist, ?_⟩
  rwa [length_rmqBatchAnswers]

/-- **Canonical Word-RAM `ComputesListInTime` certificate for general array RMQ:** `rmqProgram`
computes `rmqBatchAnswers inp` from `State.init (encodeRMQInput inp)` in `640 * n + 87 * q + 142`
instructions (`O(n + q)` time, `O(n + q)` space, `O(1)` worst-case query time via `lcaQueryCode`,
`¬ReadsWidth`, `IsRandFree`). -/
theorem rmqProgram_computesListInTime :
    rmqProgram.ComputesListInTime (fun _ inp => encodeRMQInput inp)
      (fun inp _ => 640 * inp.n + 87 * inp.queries.length + 142)
      (fun inp w => Fits w (38 * inp.n + 3 * inp.queries.length + 16))
      rmqBatchAnswers :=
  rmqCode.computesListInTime_program out fun inp _ hw _ => rmqCode_exec inp hw

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
