/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.LinearJuntaCharacterization
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` Pivot Decider for `LinearJuntaDimMCSP`

Constructs and verifies `linearJuntaFWHTCode`, a 20-register Word-RAM program deciding
`LinearJuntaDimMCSP` in `44 * (n + 1) * 2 ^ n + 128` instructions via an offset-unsigned
in-place Fast Walsh–Hadamard Transform (`fwhtCode`) followed by incremental lowest-bit `𝔽₂`
pivot elimination (`pivotCode`) over the nonzero Walsh support.

## Main definitions

* `Cslib.MCSP.linearJuntaFWHTCode`: structured 20-register Word-RAM FWHT + `𝔽₂` pivot decider.

## Main results

* `Cslib.MCSP.linearJuntaFWHTCode_exec`: structured execution bound
  (`≤ 44 * (x.arity + 1) * 2 ^ x.arity + 127`) at word width `w ≥ x.arity + 6`.

## Implementation notes

To avoid signed integers on the unsigned Word-RAM, every stage-`s` FWHT entry is stored shifted by
`+ 2 ^ n`: `(u + v - 2^n)` and `(u + 2^n - v)` stay in `[0, 2 * 2^n]` by `whtStage_bounds`.
All loop invariants (`InitFwhtInv`, `ButterflyInv`, `BlockInv`, `StageInv`, `PivotOuterInv`,
`PivotInnerInv`) are documented `Prop`-valued structures with named fields.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace FWHTReg

private abbrev rOut : Fin 20 := ⟨0, by omega⟩
private abbrev rZero : Fin 20 := ⟨1, by omega⟩
private abbrev rOne : Fin 20 := ⟨2, by omega⟩
private abbrev rThree : Fin 20 := ⟨3, by omega⟩
private abbrev rN : Fin 20 := ⟨4, by omega⟩
private abbrev rThr : Fin 20 := ⟨5, by omega⟩
private abbrev rTwoN : Fin 20 := ⟨6, by omega⟩
private abbrev rFwhtBase : Fin 20 := ⟨7, by omega⟩
private abbrev rPivBase : Fin 20 := ⟨8, by omega⟩
private abbrev rS : Fin 20 := ⟨9, by omega⟩
private abbrev rStep : Fin 20 := ⟨10, by omega⟩
private abbrev rStride : Fin 20 := ⟨11, by omega⟩
private abbrev rBase : Fin 20 := ⟨12, by omega⟩
private abbrev rP : Fin 20 := ⟨13, by omega⟩
private abbrev rQ : Fin 20 := ⟨14, by omega⟩
private abbrev rK : Fin 20 := ⟨15, by omega⟩
private abbrev rU : Fin 20 := ⟨16, by omega⟩
private abbrev rV : Fin 20 := ⟨17, by omega⟩
private abbrev rTmp1 : Fin 20 := ⟨18, by omega⟩
private abbrev rTmp2 : Fin 20 := ⟨19, by omega⟩

private def fwhtBase (n : ℕ) : ℕ := 2 ^ n + 4
private def pivBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4

attribute [local wram_arith] fwhtBase pivBase

private theorem fwht_val_fits {n w v : ℕ} (hw : n + 6 ≤ w) (hv : v ≤ 5 * 2 ^ n + 4) :
    Fits w v :=
  fits_of_le_mul_two_pow_add hw (by decide) hv

/-- Constant base registers (`1..8`) preserved across all FWHT and pivot phases. -/
private abbrev FWHTBase (x : MCSP.Instance) (d : Data 20) : Prop :=
  MCSPBase (by decide : 8 < 20) x d

private theorem FWHTBase.fwhtB {x : MCSP.Instance} {d : Data 20} (hb : FWHTBase x d) :
    d.regs rFwhtBase = fwhtBase x.arity := hb.base1

private theorem FWHTBase.pivB {x : MCSP.Instance} {d : Data 20} (hb : FWHTBase x d) :
    d.regs rPivBase = pivBase x.arity := hb.base2

/-! ### Structured Word-RAM FWHT and `𝔽₂` pivot programs -/

/-- Load parameters and array bases (`10` instructions). -/
private abbrev setupCode : Code .standard 20 :=
  mcspSetupCode (by decide : 8 < 20) rTmp1

/-- Copy truth table into `fwht[0 .. N - 1]` with offset `+ 2 ^ n`. -/
private def initFwhtBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rK;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rTwoN;
  rTmp1 ← rFwhtBase + rK;
  *rTmp1 ← rTmp2;
  rK ← rK + rOne ]

private def initFwhtCode : Code .standard 20 := ram[
  rK ← #0;
  while rK < rTwoN do [ ⟪initFwhtBody⟫ ] ]

/-- Single offset-unsigned FWHT butterfly (`11` instructions). -/
private def butterflyBody : Code .standard 20 := ram[
  rU ← *rP;
  rV ← *rQ;
  rTmp1 ← rU + rV;
  rTmp1 ← rTmp1 - rTwoN;
  *rP ← rTmp1;
  rTmp1 ← rU + rTwoN;
  rTmp1 ← rTmp1 - rV;
  *rQ ← rTmp1;
  rP ← rP + rOne;
  rQ ← rQ + rOne;
  rK ← rK + rOne ]

/-- Single FWHT block of `rStep` butterflies at offset `rBase`. -/
private def blockBody : Code .standard 20 := ram[
  rP ← rFwhtBase + rBase;
  rQ ← rP + rStep;
  rK ← #0;
  while rK < rStep do [ ⟪butterflyBody⟫ ];
  rBase ← rBase + rStride ]

/-- Single FWHT stage `s = rS` (`rStep = 2 ^ s`). -/
private def stageBody : Code .standard 20 := ram[
  rStride ← rStep + rStep;
  rBase ← #0;
  while rBase < rTwoN do [ ⟪blockBody⟫ ];
  rStep ← rStride;
  rS ← rS + rOne ]

/-- Complete `n`-stage in-place offset-unsigned FWHT. -/
private def fwhtCode : Code .standard 20 := ram[
  rS ← #0;
  rStep ← #1;
  while rS < rN do [ ⟪stageBody⟫ ] ]

/-- Single lowest-bit `𝔽₂` pivot reduction / insertion step at bit `j = rBase` (`rP = 2 ^ j`). -/
private def pivotInnerBody : Code .standard 20 := ram[
  rTmp1 ← rStride &&& rP;
  if rTmp1 = rZero then [
    rBase ← rBase + rOne;
    rP ← rP + rP
  ] else [
    rTmp1 ← rPivBase + rBase;
    rTmp2 ← *rTmp1;
    if rTmp2 = rZero then [
      *rTmp1 ← rStride;
      rStep ← rStep + rOne;
      rBase ← rN
    ] else [
      rStride ← rStride ^^^ rTmp2;
      rBase ← rBase + rOne;
      rP ← rP + rP
    ]
  ] ]

/-- Outer pivot-elimination step for frequency `γ = rS` (`rStep = rank`). -/
private def pivotOuterBody : Code .standard 20 := ram[
  rTmp1 ← rFwhtBase + rS;
  rTmp2 ← *rTmp1;
  if rTmp2 = rTwoN then [
    rS ← rS + rOne
  ] else [
    rStride ← rS;
    rBase ← #0;
    rP ← #1;
    while rBase < rN do [ ⟪pivotInnerBody⟫ ];
    rS ← rS + rOne
  ] ]

/-- Phase 3: compute `𝔽₂` rank of Walsh support and compare against `threshold`. -/
private def pivotCode : Code .standard 20 := ram[
  rS ← #0;
  rStep ← #0;
  while rS < rTwoN do [ ⟪pivotOuterBody⟫ ];
  ⟪thresholdDecisionCode rOut rZero rOne rThr rStep⟫ ]

/-- Complete `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot Word-RAM decider for `LinearJuntaDimMCSP`. -/
private def mainCode : Code .standard 20 := ram[
  ⟪setupCode⟫;
  ⟪initFwhtCode⟫;
  ⟪fwhtCode⟫;
  ⟪pivotCode⟫ ]

/-! ### Phase 1 & 2 execution proofs (`initFwhtCode`, `fwhtCode`) -/

/-- Loop invariant for copying `table[0..k)` into `fwht[0..k)` with offset `+ 2 ^ n`. -/
private structure InitFwhtInv (x : MCSP.Instance) (k : ℕ) (d : Data 20) : Prop where
  k_le : k ≤ 2 ^ x.arity
  base : FWHTBase x d
  rK_eq : d.regs rK = k
  fwht_eq : ∀ u < k, (d.mem (fwhtBase x.arity + u) : ℤ) =
    whtStage x.function 0 u + (2 ^ x.arity : ℤ)
  frame : ∀ a, ¬(fwhtBase x.arity ≤ a ∧ a < fwhtBase x.arity + k) →
    d.mem a = (Data.init (encodeMCSPWords x) : Data 20).mem a

private theorem exec_initFwhtCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hmem : d0.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    ∃ y, ExecWithin w initFwhtCode d0 y (8 * 2 ^ x.arity + 3) ∧
      FWHTBase x y ∧
      (∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
        whtStage x.function 0 u + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  let d1 := d0.set rK 0
  have hd1_rK : d1.regs rK = 0 := by wram_simp [d1]
  have hd1_I : InitFwhtInv x 0 d1 :=
    { k_le := Nat.zero_le N, base := hb.st (Or.inr (by decide)) _, rK_eq := hd1_rK
      fwht_eq := fun _ h => by omega, frame := fun a _ => hmem ▸ rfl }
  obtain ⟨z, hloop, hzI, _⟩ :
      ∃ z, ExecWithin w (.loop (.lt rK rTwoN) initFwhtBody) d1 z
        ((N - 0) * (6 + 2) + 2) ∧ InitFwhtInv x N z ∧ z.regs rK = N := by
    rw [← hd1_rK]
    apply ExecWithin.loop_count (index := rK) (limit := rTwoN) (N := N) (T := 6) (InitFwhtInv x)
    · exact fun _ hy => hy.base.twoN
    · intro y hy hlt
      set k := y.regs rK
      have hk_lt : k < N := hlt
      have htab : y.mem (3 + k) = (x.table ⟨k, hk_lt⟩).toNat :=
        mem_table_of_frame x (by wram_omega) hk_lt hy.frame
      have htab_le : (x.table ⟨k, hk_lt⟩).toNat ≤ 1 := by cases x.table ⟨k, hk_lt⟩ <;> decide
      wram_exec [initFwhtBody, fwht_val_fits hw, hy.base.three, hy.base.twoN, hy.base.fwhtB,
        hy.base.one, hy.rK_eq, htab]
      let entry (u : ℕ) : ℕ :=
        if hu : u < N then (x.table ⟨u, hu⟩).toNat + N else 0
      have hcast (u : ℕ) (hu : u < N) :
          (entry u : ℤ) = whtStage x.function 0 u + (N : ℤ) := by
        simp only [entry, dite_eq_left hu, whtStage_zero, function_decodeBit x hu]
        push_cast
        rfl
      have ⟨hfw', hfr'⟩ := prefix_write_step
        (z := Function.update y.mem (fwhtBase x.arity + k) ((x.table ⟨k, hk_lt⟩).toNat + N))
        (d := fwhtBase x.arity) (j := k) (e := entry)
        (fun u hu => Int.ofNat.inj ((hy.fwht_eq u hu).trans (hcast u (lt_trans hu hk_lt)).symm))
        hy.frame (by simp only [entry, dite_eq_left hk_lt])
      exact ⟨{
        k_le := by omega
        base := by
          repeat (first | exact hy.base | apply MCSPBase.wr | apply MCSPBase.st _ (by decide))
        rK_eq := by wram_simp [k]
        fwht_eq := fun u hu => by
          simpa only [Data.set_mem, Data.write_mem, hcast u (by omega), N, Nat.cast_pow,
            Nat.cast_ofNat] using congrArg ((↑· : ℕ → ℤ)) (hfw' u hu)
        frame := fun a ha => by simpa only [Data.set_mem, Data.write_mem] using hfr' a ha },
        by wram_simp [k]⟩
    · omega
    · simpa only [hd1_rK] using hd1_I
  exact ⟨z, ((ExecWithin.const (fits_zero w)).seq hloop).mono (by dsimp only [N]; omega),
    hzI.base, hzI.fwht_eq,
    fun j hj => mem_zero_of_frame x (by wram_omega) (by wram_omega) hzI.frame⟩

/-- Loop invariant for `butterflyBody` inside block `b` of stage `s`. -/
private structure ButterflyInv (x : MCSP.Instance) (s b k : ℕ) (m : Data 20) : Prop where
  k_le : k ≤ 2 ^ s
  base : FWHTBase x m
  rS_eq : m.regs rS = s
  rStep_eq : m.regs rStep = 2 ^ s
  rStride_eq : m.regs rStride = 2 ^ (s + 1)
  rBase_eq : m.regs rBase = b * 2 ^ (s + 1)
  rP_eq : m.regs rP = fwhtBase x.arity + b * 2 ^ (s + 1) + k
  rQ_eq : m.regs rQ = fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s + k
  rK_eq : m.regs rK = k
  fwht_eq : ∀ u < 2 ^ x.arity, (m.mem (fwhtBase x.arity + u) : ℤ) =
    (if u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + k) ∨
        (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + k)
      then whtStage x.function (s + 1) u
      else whtStage x.function s u) + (2 ^ x.arity : ℤ)
  piv_zero : ∀ j < x.arity, m.mem (pivBase x.arity + j) = 0

private theorem exec_butterflyBody (x : MCSP.Instance) {w s b k : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    (hbase : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity) (hk : k < 2 ^ s)
    {m : Data 20} (hm : ButterflyInv x s b k m) :
    ∃ z, ExecWithin w butterflyBody m z 11 ∧ ButterflyInv x s b (k + 1) z ∧ z.regs rK = k + 1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hstep_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hstride_eq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := (pow_succ' 2 s).trans (two_mul _)
  have hstride_le : 2 ^ (s + 1) ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (by omega)
  set p := b * 2 ^ (s + 1) + k
  set q := b * 2 ^ (s + 1) + 2 ^ s + k
  have hq_eq : q = p + 2 ^ s := by omega
  have hp_bit : p.testBit s = false := by
    have hp_rew : p = k + (2 * b) * 2 ^ s := by
      dsimp only [p]
      ring
    have hdiv2 : p / 2 ^ s = 2 * b := by
      rw [hp_rew, Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt hk, Nat.zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    simp
  set P : ℕ → ℕ → Prop := fun m u =>
    u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + m) ∨
      (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + m)
  set uVal := m.mem (fwhtBase x.arity + p)
  set vVal := m.mem (fwhtBase x.arity + q)
  have hcastN : (2 ^ x.arity : ℤ) = ((2 ^ x.arity : ℕ) : ℤ) := by norm_cast
  have hread_p : (uVal : ℤ) = whtStage x.function s p + ((2 ^ x.arity : ℕ) : ℤ) := by
    have h := hm.fwht_eq p (by omega)
    rw [ite_eq_right (by dsimp only [P, p]; omega : ¬P k p), hcastN] at h
    exact h
  have hread_q : (vVal : ℤ) = whtStage x.function s q + ((2 ^ x.arity : ℕ) : ℤ) := by
    have h := hm.fwht_eq q (by omega)
    rw [ite_eq_right (by dsimp only [P, q]; omega : ¬P k q), hcastN] at h
    exact h
  have hbp := whtStage_bounds x.function (u := p) (s := s) (by omega)
  have hbq := whtStage_bounds x.function (u := q) (s := s) (by omega)
  have hstep_le_half : 2 * (2 ^ s : ℤ) ≤ ((2 ^ x.arity : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 2 * 2 ^ s ≤ 2 ^ x.arity)
  have hu_bnd : uVal ≤ 2 * 2 ^ x.arity := by omega
  have hv_bnd : vVal ≤ 2 * 2 ^ x.arity := by omega
  have huv_ge : 2 ^ x.arity ≤ uVal + vVal := by omega
  have hv_le : vVal ≤ uVal + 2 ^ x.arity := by omega
  have hmP' : m.regs rP = fwhtBase x.arity + p := by have := hm.rP_eq; omega
  have hmQ' : m.regs rQ = fwhtBase x.arity + q := by have := hm.rQ_eq; omega
  wram_exec [butterflyBody, fwht_val_fits hw, hm.base.twoN, hm.base.one, hmP', hmQ', hm.rK_eq]
  refine ⟨{
    k_le := by omega
    base := by repeat (first | exact hm.base | apply MCSPBase.wr | apply MCSPBase.st _ (by decide))
    rS_eq := by wram_simp [hm.rS_eq], rStep_eq := by wram_simp [hm.rStep_eq]
    rStride_eq := by wram_simp [hm.rStride_eq], rBase_eq := by wram_simp [hm.rBase_eq]
    rP_eq := by wram_simp [p]; omega
    rQ_eq := by wram_simp [q]; omega
    rK_eq := by wram_simp
    fwht_eq := ?_, piv_zero := fun j hj => by update_simp; exact hm.piv_zero j hj }, by wram_simp⟩
  intro u hu
  by_cases huq : u = q
  · subst huq
    update_simp
    have hcast : ((uVal + 2 ^ x.arity - vVal : ℕ) : ℤ) =
        (uVal : ℤ) + ((2 ^ x.arity : ℕ) : ℤ) - (vVal : ℤ) := by omega
    change ((uVal + 2 ^ x.arity - vVal : ℕ) : ℤ) = _
    rw [hcast, hread_p, hread_q, hq_eq, whtStage_succ_true x.function hs hp_bit, ← hcastN]
    ring
  · by_cases hup : u = p
    · subst hup
      update_simp
      have hcast : ((uVal + vVal - 2 ^ x.arity : ℕ) : ℤ) =
          (uVal : ℤ) + (vVal : ℤ) - ((2 ^ x.arity : ℕ) : ℤ) := by omega
      change ((uVal + vVal - 2 ^ x.arity : ℕ) : ℤ) = _
      rw [hcast, hread_p, hread_q, hq_eq, whtStage_succ_false x.function hs hp_bit, ← hcastN]
      ring
    · update_simp
      rw [hm.fwht_eq u hu]
      have hiff : P k u ↔ P (k + 1) u := by dsimp only [P, p, q] at hup huq ⊢; omega
      change (if P k u then _ else _) + _ = (if P (k + 1) u then _ else _) + _
      simp only [hiff]

/-- Loop invariant for `blockBody` scanning blocks `0..b` of stage `s`. -/
private structure BlockInv (x : MCSP.Instance) (s b : ℕ) (d : Data 20) : Prop where
  b_le : b ≤ 2 ^ (x.arity - 1 - s)
  base : FWHTBase x d
  rS_eq : d.regs rS = s
  rStep_eq : d.regs rStep = 2 ^ s
  rStride_eq : d.regs rStride = 2 ^ (s + 1)
  rBase_eq : d.regs rBase = b * 2 ^ (s + 1)
  fwht_eq : ∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
    (if u < b * 2 ^ (s + 1) then whtStage x.function (s + 1) u
      else whtStage x.function s u) + (2 ^ x.arity : ℤ)
  piv_zero : ∀ j < x.arity, d.mem (pivBase x.arity + j) = 0

private theorem exec_blockBody (x : MCSP.Instance) {w s b : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    (hbase : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity)
    {d : Data 20} (hd : BlockInv x s b d) (hb1 : b + 1 ≤ 2 ^ (x.arity - 1 - s)) :
    ∃ d', ExecWithin w blockBody d d' (13 * 2 ^ s + 6) ∧ BlockInv x s (b + 1) d' := by
  have hstride_eq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := (pow_succ' 2 s).trans (two_mul _)
  unfold blockBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [fwht_val_fits hw, hd.base.fwhtB, hd.rBase_eq, hd.rStep_eq]
  refine WP.name fun d3 hd3 => ?_
  have hd3_rK : d3.regs rK = 0 := hd3 ▸ (by wram_simp)
  have hd3_I : ButterflyInv x s b 0 d3 := by
    subst hd3
    exact
      { k_le := Nat.zero_le _
        base := by repeat (first | exact hd.base | apply MCSPBase.st _ (by decide))
        rS_eq := by wram_simp [hd.rS_eq], rStep_eq := by wram_simp [hd.rStep_eq]
        rStride_eq := by wram_simp [hd.rStride_eq], rBase_eq := by wram_simp [hd.rBase_eq]
        rP_eq := by wram_simp, rQ_eq := by wram_simp, rK_eq := by wram_simp
        fwht_eq := fun u hu => by
          simp only [Data.set_mem, Nat.add_zero]
          rw [hd.fwht_eq u hu]
          split_ifs <;> first | rfl | omega
        piv_zero := hd.piv_zero }
  have hbut_loop : ∃ z2, ExecWithin w (.loop (.lt rK rStep) butterflyBody) d3 z2
      ((2 ^ s - 0) * (11 + 2) + 2) ∧ ButterflyInv x s b (2 ^ s) z2 ∧ z2.regs rK = 2 ^ s := by
    rw [← hd3_rK]
    exact ExecWithin.loop_count (index := rK) (limit := rStep) (N := 2 ^ s) (T := 11)
      (ButterflyInv x s b) (fun _ hm => hm.rStep_eq)
      (fun _ hm hklt => exec_butterflyBody x hw hs hbase hklt hm)
      (by rw [hd3_rK]; exact Nat.zero_le _) (by simpa only [hd3_rK] using hd3_I)
  wram_call hbut_loop with z2 ⟨hz2I, _⟩
  wram_exec [fwht_val_fits hw, hz2I.rBase_eq, hz2I.rStride_eq]
  refine
    { b_le := hb1
      base := by repeat (first | exact hz2I.base | apply MCSPBase.st _ (by decide))
      rS_eq := by wram_simp [hz2I.rS_eq], rStep_eq := by wram_simp [hz2I.rStep_eq]
      rStride_eq := by wram_simp [hz2I.rStride_eq], rBase_eq := by wram_simp [Nat.succ_mul]
      fwht_eq := fun u hu => by
        simp only [Data.set_mem]
        rw [hz2I.fwht_eq u hu]
        have hiff : (u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s) ∨
            (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + 2 ^ s)) ↔
            u < (b + 1) * 2 ^ (s + 1) := by rw [Nat.succ_mul]; omega
        simp only [hiff]
      piv_zero := hz2I.piv_zero }

/-- Outer stage loop invariant for `fwhtCode` at stage `s ≤ x.arity`. -/
private structure StageInv (x : MCSP.Instance) (s : ℕ) (d : Data 20) : Prop where
  s_le : s ≤ x.arity
  base : FWHTBase x d
  rS_eq : d.regs rS = s
  rStep_eq : d.regs rStep = 2 ^ s
  fwht_eq : ∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
    whtStage x.function s u + (2 ^ x.arity : ℤ)
  piv_zero : ∀ j < x.arity, d.mem (pivBase x.arity + j) = 0

private theorem exec_stageBody (x : MCSP.Instance) {w s : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    {y : Data 20} (hy : StageInv x s y) :
    ∃ z, ExecWithin w stageBody y z (12 * 2 ^ x.arity + 10) ∧
      StageInv x (s + 1) z ∧ z.regs rS = s + 1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hstep_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hstride_add : 2 ^ s + 2 ^ s = 2 ^ (s + 1) := (two_mul _).symm.trans (pow_succ' 2 s).symm
  have hstride_le : 2 ^ (s + 1) ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (by omega)
  let numB := 2 ^ (x.arity - 1 - s)
  have hnum_blocks : 2 ^ x.arity = numB * 2 ^ (s + 1) := by
    dsimp only [numB]
    have hexp : x.arity - 1 - s + (s + 1) = x.arity := by omega
    rw [← pow_add, hexp]
  have hnumB_step : numB * 2 ^ s * 2 = 2 ^ x.arity := by
    have h1 : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [pow_succ]
    rw [hnum_blocks, h1, mul_assoc]
  have hnumB_le : numB * 2 ≤ 2 ^ x.arity := by
    have := Nat.mul_le_mul_left numB hstep_pos
    omega
  have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
  unfold stageBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [fwht_val_fits hw, hy.rStep_eq, hstride_add]
  refine WP.name fun d2 hd2 => ?_
  have hd2_I : BlockInv x s 0 d2 := by
    subst hd2
    exact
      { b_le := Nat.zero_le _
        base := by repeat (first | exact hy.base | apply MCSPBase.st _ (by decide))
        rS_eq := by wram_simp [hy.rS_eq], rStep_eq := by wram_simp [hy.rStep_eq]
        rStride_eq := by wram_simp, rBase_eq := by wram_simp [Nat.zero_mul]
        fwht_eq := fun u hu => by
          simpa only [Data.set_mem, Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte] using hy.fwht_eq u hu
        piv_zero := hy.piv_zero }
  -- Run `blockBody` over all `numB = 2 ^ (n - 1 - s)` blocks of stride `2 ^ (s + 1)`.
  have hblk_loop : ∃ z1, ExecWithin w (.loop (.lt rBase rTwoN) blockBody) d2 z1
      (numB * ((13 * 2 ^ s + 6) + 2) + 2) ∧ BlockInv x s numB z1 := by
    obtain ⟨bEnd, z1, he_blk, hIbEnd, hexit_blk⟩ :=
      ExecWithin.loop_invariant_state (w := w) (T := 13 * 2 ^ s + 6)
        (cond := .lt rBase rTwoN) (body := blockBody) (BlockInv x s) (fun b => numB - b)
        (s := 0) (x := d2) (fun b d hIb hcond => by
          have hb_lt : b < numB := by
            simp only [Cond.holds_lt, hIb.rBase_eq, hIb.base.twoN] at hcond
            by_contra hge
            linarith [Nat.mul_le_mul_right (2 ^ (s + 1)) (by omega : numB ≤ b)]
          have hbase_lt : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity := by
            linarith [Nat.mul_le_mul_right (2 ^ (s + 1)) (by omega : b + 1 ≤ numB),
              Nat.succ_mul b (2 ^ (s + 1))]
          obtain ⟨d', he', hIb'⟩ := exec_blockBody x hw hs hbase_lt hIb (by omega)
          exact ⟨b + 1, d', he', hIb', by omega⟩) hd2_I
    have hbEnd_eq : bEnd = numB := by
      have hle := hIbEnd.b_le
      simp only [Cond.holds_lt, hIbEnd.rBase_eq, hIbEnd.base.twoN] at hexit_blk
      by_contra hne
      linarith [Nat.mul_le_mul_right (2 ^ (s + 1)) (by omega : bEnd + 1 ≤ numB),
        Nat.succ_mul bEnd (2 ^ (s + 1))]
    subst hbEnd_eq
    exact ⟨z1, by simpa only [Nat.sub_zero] using he_blk, hIbEnd⟩
  wram_call hblk_loop with z1 hz1I
  have hcost_blk : numB * (13 * 2 ^ s + 6 + 2) + 2 ≤ 12 * 2 ^ x.arity + 2 := by
    have hexp : 2 * (numB * (13 * 2 ^ s + 6 + 2)) =
        13 * (numB * 2 ^ s * 2) + 8 * (numB * 2) := by ring
    omega
  wram_exec [fwht_val_fits hw, hz1I.rStride_eq, hz1I.rS_eq, hz1I.base.one]
  refine ⟨{
    s_le := by omega
    base := by repeat (first | exact hz1I.base | apply MCSPBase.st _ (by decide))
    rS_eq := by wram_simp, rStep_eq := by wram_simp
    fwht_eq := fun u hu => by
      simp only [Data.set_mem]
      rw [hz1I.fwht_eq u hu, ← hnum_blocks]
      simp only [hu, ↓reduceIte]
    piv_zero := hz1I.piv_zero }, by wram_simp⟩

private theorem exec_fwhtCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hfw0 : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      whtStage x.function 0 u + (2 ^ x.arity : ℤ))
    (hpiv0 : ∀ j < x.arity, d0.mem (pivBase x.arity + j) = 0) :
    ∃ y, ExecWithin w fwhtCode d0 y (12 * x.arity * 2 ^ x.arity + 12 * x.arity + 4) ∧
      FWHTBase x y ∧
      (∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
        wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  let d1 := (d0.set rS 0).set rStep 1
  have hd1_rS : d1.regs rS = 0 := by wram_simp [d1]
  have hd1_I : StageInv x 0 d1 :=
    { s_le := Nat.zero_le _, base := (hb.st (Or.inr (by decide)) _).st (Or.inr (by decide)) _
      rS_eq := hd1_rS, rStep_eq := by wram_simp [d1, Nat.pow_zero]
      fwht_eq := hfw0, piv_zero := hpiv0 }
  obtain ⟨z, hstage_loop, hzI, _⟩ :
      ∃ z, ExecWithin w (.loop (.lt rS rN) stageBody) d1 z
        ((x.arity - 0) * ((12 * 2 ^ x.arity + 10) + 2) + 2) ∧
        StageInv x x.arity z ∧ z.regs rS = x.arity := by
    rw [← hd1_rS]
    exact ExecWithin.loop_count (index := rS) (limit := rN) (N := x.arity)
      (T := 12 * 2 ^ x.arity + 10) (StageInv x) (fun _ hy => hy.base.n)
      (fun _ hy hs_lt => exec_stageBody x hw hs_lt hy) (by omega)
      (by simpa only [hd1_rS] using hd1_I)
  have hmul_eq : (x.arity - 0) * (12 * 2 ^ x.arity + 10 + 2) =
      12 * x.arity * 2 ^ x.arity + 12 * x.arity := by rw [Nat.sub_zero]; ring
  exact ⟨z, ((ExecWithin.const (fits_zero w)).seq
    ((ExecWithin.const (fwht_val_fits hw (by omega))).seq hstage_loop)).mono (by omega),
    hzI.base, fun u hu => by rw [hzI.fwht_eq u hu, whtStage_arity], hzI.piv_zero⟩

/-! ### Phase 3 execution proofs (`pivotInnerBody`, `pivotOuterBody`, `pivotCode`) -/

private def pivSpan (n : ℕ) (mem : ℕ → ℕ) : Submodule Bool (BitString n) :=
  Submodule.span Bool {v : BitString n |
    ∃ j < n, mem (pivBase n + j) ≠ 0 ∧ v = decodeBit n (mem (pivBase n + j))}

private def whtSpan (x : MCSP.Instance) (g : ℕ) : Submodule Bool (BitString x.arity) :=
  Submodule.span Bool {v : BitString x.arity |
    ∃ γ < g, γ < 2 ^ x.arity ∧ wht x.function (decodeBit x.arity γ) ≠ 0 ∧
      v = decodeBit x.arity γ}

/-- Outer loop invariant for `pivotCode` after processing Walsh frequencies `0..g`. -/
private structure PivotOuterInv (x : MCSP.Instance) (d0 : Data 20) (g : ℕ) (d : Data 20) :
    Prop where
  g_le : g ≤ 2 ^ x.arity
  base : FWHTBase x d
  rS_eq : d.regs rS = g
  rStep_eq : d.regs rStep = ((Finset.range x.arity).filter fun j =>
    d.mem (pivBase x.arity + j) ≠ 0).card
  fwht_eq : ∀ u < 2 ^ x.arity, d.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)
  piv_low : ∀ j < x.arity, d.mem (pivBase x.arity + j) ≠ 0 →
    IsLowestBit x.arity (d.mem (pivBase x.arity + j)) j
  span_eq : pivSpan x.arity d.mem = whtSpan x g

/-- Inner loop invariant for `pivotInnerBody` searching/reducing frequency `g` at bit `j`. -/
private structure PivotInnerInv (x : MCSP.Instance) (d0 y : Data 20) (g j : ℕ)
    (m : Data 20) : Prop where
  base : FWHTBase x m
  rS_eq : m.regs rS = g
  rStep_eq : m.regs rStep = ((Finset.range x.arity).filter fun k =>
    m.mem (pivBase x.arity + k) ≠ 0).card
  fwht_eq : ∀ u < 2 ^ x.arity, m.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)
  piv_low : ∀ k < x.arity, m.mem (pivBase x.arity + k) ≠ 0 →
    IsLowestBit x.arity (m.mem (pivBase x.arity + k)) k
  rBase_eq : m.regs rBase = j
  rP_eq : m.regs rP = 2 ^ j
  vec_lt : m.regs rStride < 2 ^ x.arity
  below_zero : ∀ k < j, (m.regs rStride).testBit k = false
  diff_mem : decodeBit x.arity (m.regs rStride) + decodeBit x.arity g ∈ pivSpan x.arity y.mem
  mem_eq : m.mem = y.mem

/-- Early-break postcondition when `pivotInnerBody` inserts a new pivot for frequency `g`. -/
private structure PivotInserted (x : MCSP.Instance) (d0 y : Data 20) (g : ℕ)
    (m : Data 20) : Prop where
  base : FWHTBase x m
  rS_eq : m.regs rS = g
  rStep_eq : m.regs rStep = ((Finset.range x.arity).filter fun k =>
    m.mem (pivBase x.arity + k) ≠ 0).card
  fwht_eq : ∀ u < 2 ^ x.arity, m.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)
  piv_low : ∀ k < x.arity, m.mem (pivBase x.arity + k) ≠ 0 →
    IsLowestBit x.arity (m.mem (pivBase x.arity + k)) k
  span_eq : pivSpan x.arity m.mem =
    pivSpan x.arity y.mem ⊔ Submodule.span Bool {decodeBit x.arity g}

private theorem whtSpan_succ_of_eq_zero (x : MCSP.Instance) {g : ℕ}
    (h0 : wht x.function (decodeBit x.arity g) = 0) :
    whtSpan x (g + 1) = whtSpan x g := by
  dsimp only [whtSpan]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨γ, hγ1, hγN, hne, hv⟩ =>
    ⟨γ, if h : γ = g then absurd (h ▸ h0) hne else by omega, hγN, hne, hv⟩,
    fun ⟨γ, hγ, hγN, hne, hv⟩ => ⟨γ, by omega, hγN, hne, hv⟩⟩

private theorem whtSpan_succ_of_ne_zero (x : MCSP.Instance) {g : ℕ}
    (hg : g < 2 ^ x.arity) (hne : wht x.function (decodeBit x.arity g) ≠ 0) :
    whtSpan x (g + 1) = whtSpan x g ⊔ Submodule.span Bool {decodeBit x.arity g} := by
  dsimp only [whtSpan]
  have hset : {v : BitString x.arity | ∃ γ < g + 1, γ < 2 ^ x.arity ∧
      wht x.function (decodeBit x.arity γ) ≠ 0 ∧ v = decodeBit x.arity γ} =
      insert (decodeBit x.arity g) {v : BitString x.arity | ∃ γ < g, γ < 2 ^ x.arity ∧
        wht x.function (decodeBit x.arity γ) ≠ 0 ∧ v = decodeBit x.arity γ} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun ⟨γ, hγ1, hγN, hne', hv⟩ => if h : γ = g then Or.inl (h ▸ hv)
        else Or.inr ⟨γ, by omega, hγN, hne', hv⟩,
      fun h => h.elim (fun hv => ⟨g, Nat.lt_succ_self g, hg, hne, hv⟩)
        (fun ⟨γ, hγ, hγN, hne', hv⟩ => ⟨γ, by omega, hγN, hne', hv⟩)⟩
  rw [hset, Submodule.span_insert, sup_comm]

private theorem pivSpan_insert_eq {n j vec g : ℕ} {mem : ℕ → ℕ}
    (hj : j < n) (hp0 : mem (pivBase n + j) = 0) (hvec_ne0 : vec ≠ 0)
    (hdiff : decodeBit n vec + decodeBit n g ∈ pivSpan n mem) :
    pivSpan n (Function.update mem (pivBase n + j) vec) =
      pivSpan n mem ⊔ Submodule.span Bool {decodeBit n g} := by
  have hset_eq : {v : BitString n | ∃ k < n,
      Function.update mem (pivBase n + j) vec (pivBase n + k) ≠ 0 ∧
        v = decodeBit n (Function.update mem (pivBase n + j) vec (pivBase n + k))} =
      insert (decodeBit n vec) {v : BitString n |
        ∃ k < n, mem (pivBase n + k) ≠ 0 ∧ v = decodeBit n (mem (pivBase n + k))} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨k, hk, hne, rfl⟩
      by_cases hkj : k = j
      · subst hkj; left; rw [Function.update_self]
      · right; rw [Function.update_of_ne (by omega)] at hne ⊢; exact ⟨k, hk, hne, rfl⟩
    · rintro (rfl | ⟨k, hk, hne, rfl⟩)
      · exact ⟨j, hj, by simpa using hvec_ne0, by simp⟩
      · by_cases hkj : k = j
        · exact absurd (hkj ▸ hp0) hne
        · exact ⟨k, hk, by simpa [hkj] using hne, by simp [hkj]⟩
  dsimp only [pivSpan]
  rw [hset_eq, Submodule.span_insert, sup_comm]
  have hstep : ∀ {a b : BitString n}, a + b ∈ pivSpan n mem →
      pivSpan n mem ⊔ Submodule.span Bool {a} ≤ pivSpan n mem ⊔ Submodule.span Bool {b} :=
    fun {a b} hab => sup_le le_sup_left (Submodule.span_le.mpr fun _ hv => by
      rw [Set.mem_singleton_iff.mp hv,
        show a = (a + b) + b by rw [add_assoc, BitString.add_self, add_zero]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hab)
        (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  exact le_antisymm (hstep hdiff)
    (hstep (add_comm (decodeBit n vec) (decodeBit n g) ▸ hdiff))

private theorem exec_pivotInnerBody (x : MCSP.Instance) {w g j : ℕ}
    (hw : x.arity + 6 ≤ w) {d0 y m : Data 20}
    (hIm : PivotInnerInv x d0 y g j m) (hj : j < x.arity) :
    (∃ m', ExecWithin w pivotInnerBody m m' 11 ∧ PivotInnerInv x d0 y g (j + 1) m') ∨
    (∃ m', ExecWithin w pivotInnerBody m m' 11 ∧ PivotInserted x d0 y g m' ∧
      ¬Cond.Holds (.lt rBase rN) m') := by
  set N := 2 ^ x.arity
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hn2 : x.arity ≤ N := Nat.lt_two_pow_self.le
  set vec := m.regs rStride
  have h2j_lt : 2 ^ j < N := Nat.pow_lt_pow_right (by omega) hj
  have h2j_add : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := (two_mul _).symm.trans (pow_succ' 2 j).symm
  have h2j1_le : 2 ^ (j + 1) ≤ N := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hand_le : vec &&& 2 ^ j ≤ vec := Nat.and_le_left
  have hrank_le : m.regs rStep ≤ x.arity :=
    hIm.rStep_eq ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  set pVal := m.mem (pivBase x.arity + j)
  have hpVal_lt : pVal < N := if hp0 : pVal = 0 then by omega else (hIm.piv_low j hj hp0).lt
  have hxor_lt : vec ^^^ pVal < N := Nat.xor_lt_two_pow hIm.vec_lt hpVal_lt
  have hbit1_of : vec &&& 2 ^ j ≠ 0 → (m.regs rStride).testBit j = true := fun hne => by
    cases h : vec.testBit j <;> simp [Nat.and_two_pow, h] at hne ⊢
  dsimp only [vec, pVal, N] at hand_le hxor_lt
  by_cases hbit : vec &&& 2 ^ j = 0
  · left
    have hbit0 : vec.testBit j = false := by
      cases h : vec.testBit j <;> simp [Nat.and_two_pow, h] at hbit ⊢
    wram_exec [pivotInnerBody, fwht_val_fits hw, hIm.base.zero, hIm.base.one, hIm.base.pivB,
      hIm.base.n, hIm.rBase_eq, hIm.rP_eq, hbit]
    exact
      { base := by repeat (first | exact hIm.base | apply MCSPBase.st _ (by decide))
        rS_eq := by wram_simp [hIm.rS_eq]
        rStep_eq := (by wram_simp : _ = m.regs rStep).trans hIm.rStep_eq
        fwht_eq := hIm.fwht_eq, piv_low := hIm.piv_low
        rBase_eq := by wram_simp, rP_eq := by wram_simp [h2j_add]
        vec_lt := by wram_simp [hIm.vec_lt]
        below_zero := fun k hk => by
          wram_simp
          exact if hkj : k = j then hkj ▸ hbit0 else hIm.below_zero k (by omega)
        diff_mem := by wram_simp [hIm.diff_mem], mem_eq := hIm.mem_eq }
  · have hbit1 := hbit1_of hbit
    by_cases hp0 : pVal = 0
    · right
      have hvec_ne0 : vec ≠ 0 := fun h0 => by
        rw [show m.regs rStride = 0 from h0, Nat.zero_testBit] at hbit1
        exact Bool.noConfusion hbit1
      have hfilt_ins : ((Finset.range x.arity).filter fun k =>
          Function.update m.mem (pivBase x.arity + j) vec (pivBase x.arity + k) ≠ 0) =
          insert j ((Finset.range x.arity).filter fun k => m.mem (pivBase x.arity + k) ≠ 0) := by
        ext k
        by_cases hkj : k = j <;> simp [hkj, hj, hvec_ne0]
      wram_exec [pivotInnerBody, fwht_val_fits hw, hIm.base.zero, hIm.base.one, hIm.base.pivB,
        hIm.base.n, hIm.rBase_eq, hIm.rP_eq, hbit, hp0]
      refine ⟨{
        base := by
          repeat (first | exact hIm.base | apply MCSPBase.wr | apply MCSPBase.st _ (by decide))
        rS_eq := by wram_simp [hIm.rS_eq]
        rStep_eq := by
          change _ = ({k ∈ Finset.range x.arity |
            Function.update m.mem (pivBase x.arity + j) vec (pivBase x.arity + k) ≠ 0}).card
          wram_simp [hIm.rStep_eq]
          rw [hfilt_ins]
          symm
          exact Finset.card_insert_of_notMem fun hm => (Finset.mem_filter.mp hm).2 hp0
        fwht_eq := fun u hu => by update_simp; exact hIm.fwht_eq u hu
        piv_low := fun k hk hne => by
          by_cases hkj : k = j
          · subst hkj; update_simp; exact ⟨hIm.vec_lt, hbit1, hIm.below_zero⟩
          · update_simp at hne ⊢; exact hIm.piv_low k hk hne
        span_eq := by
          simpa only [Data.set_mem, Data.write_mem, hIm.mem_eq] using
            pivSpan_insert_eq hj (hIm.mem_eq ▸ hp0) hvec_ne0 hIm.diff_mem },
        by simp only [Cond.holds_lt]; wram_simp [hIm.base.n]⟩
    · left
      have hpLow := hIm.piv_low j hj hp0
      wram_exec [pivotInnerBody, fwht_val_fits hw, hIm.base.zero, hIm.base.one, hIm.base.pivB,
        hIm.base.n, hIm.rBase_eq, hIm.rP_eq, hbit, hp0]
      exact
        { base := by repeat (first | exact hIm.base | apply MCSPBase.st _ (by decide))
          rS_eq := by wram_simp [hIm.rS_eq]
          rStep_eq := (by wram_simp : _ = m.regs rStep).trans hIm.rStep_eq
          fwht_eq := hIm.fwht_eq, piv_low := hIm.piv_low
          rBase_eq := by wram_simp, rP_eq := by wram_simp [h2j_add]
          vec_lt := by wram_simp [hxor_lt]
          below_zero := fun k hk => by
            wram_simp
            rw [Nat.testBit_xor]
            by_cases hkj : k = j
            · simp [hkj, hbit1, hpLow.bit_true]
            · simp [hIm.below_zero k (by omega), hpLow.below_false k (by omega)]
          diff_mem := by
            wram_simp
            rw [decodeBit_xor, add_right_comm (decodeBit x.arity vec)]
            exact Submodule.add_mem _ hIm.diff_mem
              (Submodule.subset_span ⟨j, hj, hIm.mem_eq ▸ hp0, by rw [← hIm.mem_eq]⟩)
          mem_eq := hIm.mem_eq }

private theorem exec_pivotOuterBody (x : MCSP.Instance) {w g : ℕ}
    (hw : x.arity + 6 ≤ w) {d0 y : Data 20}
    (hfw : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ))
    (hy : PivotOuterInv x d0 g y) (hg : g < 2 ^ x.arity) :
    ∃ z, ExecWithin w pivotOuterBody y z (13 * x.arity + 11) ∧
      PivotOuterInv x d0 (g + 1) z ∧ z.regs rS = g + 1 := by
  set N := 2 ^ x.arity
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hread_fw : y.mem (fwhtBase x.arity + g) = d0.mem (fwhtBase x.arity + g) := hy.fwht_eq g hg
  have hwht_iff : d0.mem (fwhtBase x.arity + g) = N ↔ wht x.function (decodeBit x.arity g) = 0 := by
    have h : (d0.mem (fwhtBase x.arity + g) : ℤ) =
        wht x.function (decodeBit x.arity g) + ((2 ^ x.arity : ℕ) : ℤ) := by simpa using hfw g hg
    constructor <;> intro heq <;> omega
  by_cases hwht0 : wht x.function (decodeBit x.arity g) = 0
  · have hfw_eq : d0.mem (fwhtBase x.arity + g) = N := hwht_iff.mpr hwht0
    have hspan_same : whtSpan x (g + 1) = whtSpan x g := whtSpan_succ_of_eq_zero x hwht0
    wram_exec [pivotOuterBody, fwht_val_fits hw, hy.base.fwhtB, hy.base.twoN, hy.base.one,
      hy.rS_eq, hread_fw, hfw_eq]
    exact ⟨{
      g_le := by omega, base := by repeat (first | exact hy.base | apply MCSPBase.st _ (by decide))
      rS_eq := by wram_simp
      rStep_eq := show _ = {j ∈ Finset.range x.arity |
        y.mem (pivBase x.arity + j) ≠ 0}.card by wram_simp [hy.rStep_eq]
      fwht_eq := hy.fwht_eq, piv_low := hy.piv_low
      span_eq := by simp only [Data.set_mem, hspan_same, hy.span_eq] }, by wram_simp⟩
  · have hfw_ne : d0.mem (fwhtBase x.arity + g) ≠ N := fun h => hwht0 (hwht_iff.mp h)
    unfold pivotOuterBody
    refine (WP.seq ?_).exists_execWithin
    wram_exec [fwht_val_fits hw, hy.base.fwhtB, hy.base.twoN, hy.rS_eq, hread_fw, hfw_ne]
    refine WP.name fun y2 hy2 => ?_
    have hIin0 : PivotInnerInv x d0 y g 0 y2 := by
      subst hy2
      exact
        { base := by repeat (first | exact hy.base | apply MCSPBase.st _ (by decide))
          rS_eq := by wram_simp [hy.rS_eq]
          rStep_eq := show _ = {j ∈ Finset.range x.arity | y.mem (pivBase x.arity + j) ≠ 0}.card by
            wram_simp [hy.rStep_eq]
          fwht_eq := hy.fwht_eq, piv_low := hy.piv_low
          rBase_eq := by wram_simp, rP_eq := by wram_simp [Nat.pow_zero]
          vec_lt := by wram_simp [N, hg], below_zero := fun _ hk => by omega
          diff_mem := by wram_simp; rw [BitString.add_self]; exact Submodule.zero_mem _
          mem_eq := rfl }
    have hin_loop : ∃ z2, ExecWithin w (.loop (.lt rBase rN) pivotInnerBody) y2 z2
        (x.arity * (11 + 2) + 2) ∧ PivotInserted x d0 y g z2 := by
      obtain ⟨z2, t, he, hpost⟩ := loop_count_or_break (index := rBase) (limit := rN)
        (N := x.arity) (Tstep := 11) (Tbreak := 11) (PivotInnerInv x d0 y g)
        (fun _ m => PivotInserted x d0 y g m) (fun _ _ h => h.rBase_eq) (fun _ _ h => h.base.n)
        (fun _ _ hj hIm => exec_pivotInnerBody x hw hIm hj) (Nat.zero_le _) hIin0
      rcases hpost with ⟨hIn, ht⟩ | ⟨j, _, hj, hIns, ht⟩
      · have hdec0 : decodeBit x.arity (z2.regs rStride) = 0 :=
          funext fun i => hIn.below_zero i.val i.isLt
        have hz2Diff : decodeBit x.arity g ∈ pivSpan x.arity y.mem := by
          simpa only [hdec0, zero_add] using hIn.diff_mem
        exact ⟨z2, he.mono (by omega),
          { base := hIn.base, rS_eq := hIn.rS_eq, rStep_eq := hIn.rStep_eq, fwht_eq := hIn.fwht_eq
            piv_low := hIn.piv_low
            span_eq := by
              rw [hIn.mem_eq]
              exact (sup_eq_left.mpr (Submodule.span_le.mpr
                (Set.singleton_subset_iff.mpr hz2Diff))).symm }⟩
      · have hbound : j * 13 + 15 ≤ x.arity * 13 + 2 := by
          have := Nat.mul_le_mul_right 13 hj
          omega
        exact ⟨z2, he.mono (by omega), hIns⟩
    wram_call hin_loop with z2 hIz2
    have hspan_z2 : pivSpan x.arity z2.mem = whtSpan x (g + 1) := by
      rw [whtSpan_succ_of_ne_zero x hg hwht0, ← hy.span_eq, hIz2.span_eq]
    wram_exec [fwht_val_fits hw, hIz2.rS_eq, hIz2.base.one]
    exact ⟨{
      g_le := by omega, base := hIz2.base.st (Or.inr (by decide)) _, rS_eq := by wram_simp
      rStep_eq := show _ = {j ∈ Finset.range x.arity | z2.mem (pivBase x.arity + j) ≠ 0}.card by
        wram_simp [hIz2.rStep_eq]
      fwht_eq := hIz2.fwht_eq, piv_low := hIz2.piv_low
      span_eq := by simp only [Data.set_mem, hspan_z2] }, by wram_simp⟩

private theorem exec_pivotCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hfw : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ))
    (hpiv0 : ∀ j < x.arity, d0.mem (pivBase x.arity + j) = 0) :
    ∃ y, ExecWithin w pivotCode d0 y ((13 * x.arity + 13) * 2 ^ x.arity + 12) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ LinearJuntaDimMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  unfold pivotCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec
  refine WP.name fun d1 hd1 => ?_
  have hd1_rS : d1.regs rS = 0 := hd1 ▸ (by wram_simp)
  have hd1_I : PivotOuterInv x d0 0 d1 := by
    subst hd1
    refine
      { g_le := Nat.zero_le N
        base := by repeat (first | exact hb | apply MCSPBase.st _ (by decide))
        rS_eq := by wram_simp, rStep_eq := ?_, fwht_eq := fun _ _ => rfl
        piv_low := fun j hj hne => absurd (hpiv0 j hj) hne, span_eq := ?_ }
    · have hempty : ((Finset.range x.arity).filter fun j =>
          ((d0.set rS 0).set rStep 0).mem (pivBase x.arity + j) ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => not_not.mpr (hpiv0 j (Finset.mem_range.mp hj))
      rw [hempty, Finset.card_empty]
      wram_simp
    · dsimp only [pivSpan, whtSpan]
      rw [Submodule.span_eq_bot.mpr (fun _ hv => by
            rcases hv with ⟨j, hj, hne, _⟩
            exact absurd (hpiv0 j hj) hne),
        Submodule.span_eq_bot.mpr (fun _ hv => by
            rcases hv with ⟨γ, hγ, _⟩
            omega)]
  have houter_loop : ∃ z, ExecWithin w (.loop (.lt rS rTwoN) pivotOuterBody) d1 z
      ((N - 0) * ((13 * x.arity + 11) + 2) + 2) ∧ PivotOuterInv x d0 N z ∧ z.regs rS = N := by
    rw [← hd1_rS]
    exact ExecWithin.loop_count (index := rS) (limit := rTwoN) (N := N)
      (T := 13 * x.arity + 11) (PivotOuterInv x d0) (fun _ hy => hy.base.twoN)
      (fun _ hy hg_lt => exec_pivotOuterBody x hw hfw hy hg_lt) (by omega)
      (by simpa only [hd1_rS] using hd1_I)
  wram_call houter_loop with z ⟨hzI, _⟩
  have hwhtSpan_all : whtSpan x N = Submodule.span Bool {γ | wht x.function γ ≠ 0} := by
    dsimp only [whtSpan]
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, _, hne, h⟩ => h ▸ hne, fun hne =>
      ⟨(BitString.equivFin x.arity γ : ℕ), (BitString.equivFin x.arity γ).isLt,
        (BitString.equivFin x.arity γ).isLt, by rwa [decodeBit_equivFin],
        (decodeBit_equivFin γ).symm⟩⟩
  have hrank_eq : z.regs rStep = x.arity - Module.finrank Bool (invarianceSubspace x.function) := by
    rw [linearJuntaDim_eq_finrank_wht, ← hwhtSpan_all, ← hzI.span_eq, hzI.rStep_eq]
    exact (finrank_span_pivots (fun j => z.mem (pivBase x.arity + j)) hzI.piv_low).symm
  have hcomm : (N - 0) * (13 * x.arity + 11 + 2) = (13 * x.arity + 13) * N := by
    rw [Nat.sub_zero]; ring
  wram_call (exec_thresholdDecisionCode (w := w) (rOut := outReg)
    hzI.base.zero hzI.base.one hzI.base.thr hrank_eq) with y ⟨hle, hiff⟩
  exact ⟨by omega, hle, hiff⟩

/-- Complete execution proof for `linearJuntaFWHTCode` (`≤ 44 * (n + 1) * 2 ^ n + 127`). -/
private theorem exec_mainCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    ∃ y, ExecWithin w mainCode (.init (encodeMCSPWords x)) y
        (44 * (x.arity + 1) * 2 ^ x.arity + 127) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ LinearJuntaDimMCSP) := by
  obtain ⟨y1, he1, hb1, hmem1⟩ :=
    exec_mcspSetupCode (w := w) (by decide : 8 < 20) (rTmp := rTmp1) (by decide) x (by omega)
  obtain ⟨y2, he2, hb2, hfw2, hpiv2⟩ := exec_initFwhtCode x hw hb1 hmem1
  obtain ⟨y3, he3, hb3, hfw3, hpiv3⟩ := exec_fwhtCode x hw hb2 hfw2 hpiv2
  obtain ⟨y4, he4, hle4, hiff4⟩ := exec_pivotCode x hw hb3 hfw3 hpiv3
  refine ⟨y4, (he1.seq (he2.seq (he3.seq he4))).mono ?_, hle4, hiff4⟩
  have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
  nlinarith

end FWHTReg

/-- Structured Word-RAM FWHT + `𝔽₂` pivot decider for `LinearJuntaDimMCSP`. -/
def linearJuntaFWHTCode : Code .standard 20 := FWHTReg.mainCode

/-- Structured execution bound for `linearJuntaFWHTCode` (`≤ 44 * (n + 1) * 2 ^ n + 127`). -/
theorem linearJuntaFWHTCode_exec (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    linearJuntaFWHTCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ LinearJuntaDimMCSP) (44 * (x.arity + 1) * 2 ^ x.arity + 127) :=
  FWHTReg.exec_mainCode x hw

end Cslib.MCSP
