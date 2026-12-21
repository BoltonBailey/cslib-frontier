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
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineCharacterization
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Tactic.UpdateSimp

/-!
# Linear-Time Word-RAM Coset-Doubling Decider for `AffineSubspaceMCSP`

Constructs and verifies `affineSubspaceCosetCode`, a 20-register Word-RAM program that decides
`AffineSubspaceMCSP` in `O(2 ^ n)` instructions (`36 * 2 ^ n + 64`) via incremental coset doubling
over `𝔽₂ⁿ`, placing `AffineSubspaceMCSP` in `WordRAM.UniformLinearTime`.

## Main definitions

* `Cslib.MCSP.affineSubspaceCosetCode`: structured 20-register Word-RAM coset-doubling decider.

## Main results

* `Cslib.MCSP.affineSubspaceCosetCode_exec`: structured execution bound (`≤ 36 * 2 ^ n + 63`) at
  word width `w ≥ n + 4`.

## Implementation notes

Phase 1 (`findFirstBody`) locates the first `true` index `v₀` (or rejects empty truth tables).
Phase 2 (`scanBody`) scans `i = v₀ + 1 .. 2 ^ n - 1`, maintaining a generated coset `v₀ + V` in
`coset[0..2^dim)` and a membership bitmap `mark[0..2^n)`. Whenever an unmarked `true` point `i` is
seen, `scanDoubleCode` doubles the coset along `δ = i ^^^ v₀` (or rejects immediately on a
3-point closure failure). The geometric series of doublings is amortized by the linear potential
`scanPot = 10 * (N - i) + 24 * (N - |V|)`. The scan and doubling loop invariants (`CosetInv`,
`DoubleInv`) are structured records with named fields, while the Phase 1 and doubling early-exit
loops instantiate `PermOBDDAndAffineSubspace.loop_count_or_break`.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace AffineReg

private abbrev rOut : Fin 20 := ⟨0, by omega⟩
private abbrev rZero : Fin 20 := ⟨1, by omega⟩
private abbrev rOne : Fin 20 := ⟨2, by omega⟩
private abbrev rThree : Fin 20 := ⟨3, by omega⟩
private abbrev rN : Fin 20 := ⟨4, by omega⟩
private abbrev rThr : Fin 20 := ⟨5, by omega⟩
private abbrev rTwoN : Fin 20 := ⟨6, by omega⟩
private abbrev rMarkBase : Fin 20 := ⟨7, by omega⟩
private abbrev rCosetBase : Fin 20 := ⟨8, by omega⟩
private abbrev rI : Fin 20 := ⟨9, by omega⟩
private abbrev rV0 : Fin 20 := ⟨10, by omega⟩
private abbrev rU : Fin 20 := ⟨11, by omega⟩
private abbrev rSize : Fin 20 := ⟨12, by omega⟩
private abbrev rDim : Fin 20 := ⟨13, by omega⟩
private abbrev rOk : Fin 20 := ⟨14, by omega⟩
private abbrev rDelta : Fin 20 := ⟨15, by omega⟩
private abbrev rDst : Fin 20 := ⟨16, by omega⟩
private abbrev rK : Fin 20 := ⟨17, by omega⟩
private abbrev rTmp1 : Fin 20 := ⟨18, by omega⟩
private abbrev rTmp2 : Fin 20 := ⟨19, by omega⟩

private def markBase (n : ℕ) : ℕ := 2 ^ n + 4
private def cosetBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4

attribute [local wram_arith] markBase cosetBase

private theorem affine_addr_fits {n w a : ℕ} (hw : n + 4 ≤ w) (ha : a ≤ 3 * 2 ^ n + 4) :
    Fits w a :=
  fits_of_le_mul_two_pow_add hw (by decide) ha

/-- Constant base registers (`1..8`) preserved across all phases of `affineSubspaceCosetCode`. -/
private abbrev AffineBase (x : MCSP.Instance) (d : Data 20) : Prop :=
  MCSPBase (by decide : 8 < 20) x d

private theorem AffineBase.markB {x : MCSP.Instance} {d : Data 20} (hb : AffineBase x d) :
    d.regs rMarkBase = markBase x.arity := hb.base1

private theorem AffineBase.cosetB {x : MCSP.Instance} {d : Data 20} (hb : AffineBase x d) :
    d.regs rCosetBase = cosetBase x.arity := hb.base2

/-! ### Structured Word-RAM coset-doubling programs -/

/-- Load parameters and array base pointers for coset-doubling (`12` instructions). -/
private def setupCode : Code .standard 20 := ram[
  ⟪mcspSetupCode (by decide : 8 < 20) rTmp1⟫;
  rI ← #0;
  rSize ← #0 ]

/-- Find the first `true` entry `v₀` of the truth table and initialize `{v₀}`. -/
private def findFirstBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rI;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rI ← rI + rOne
  ] else [
    rV0 ← rI;
    *rCosetBase ← rI;
    rTmp1 ← rMarkBase + rI;
    *rTmp1 ← rOne;
    rSize ← rOne;
    rDim ← rZero;
    rOk ← rOne;
    rDst ← rI + rOne;
    rI ← rTwoN
  ] ]

/-- Inner coset-doubling step verifying `table[coset[k] ^^^ δ] = 1` and appending to `coset`. -/
private def doubleStepBody : Code .standard 20 := ram[
  rTmp1 ← rCosetBase + rK;
  rTmp2 ← *rTmp1;
  rU ← rTmp2 ^^^ rDelta;
  rTmp1 ← rThree + rU;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rOk ← rZero;
    rK ← rSize
  ] else [
    rTmp1 ← rDst + rK;
    *rTmp1 ← rU;
    rTmp1 ← rMarkBase + rU;
    *rTmp1 ← rOne;
    rK ← rK + rOne
  ] ]

/-- Prefix of `scanDoubleCode` initializing `rDelta`, `rDst`, and `rK`. -/
private def scanDoublePre : Code .standard 20 := ram[
  rDelta ← rI ^^^ rV0;
  rDst ← rCosetBase + rSize;
  rK ← #0 ]

/-- Coset-doubling sub-block inside `scanBody` when `table[i] = 1` and `marked[i] = 0`. -/
private def scanDoubleCode : Code .standard 20 := ram[
  ⟪scanDoublePre⟫;
  while rK < rSize do [ ⟪doubleStepBody⟫ ];
  if rOk = rZero then [
    rI ← rTwoN
  ] else [
    rSize ← rSize + rSize;
    rDim ← rDim + rOne;
    rI ← rI + rOne
  ] ]

/-- Outer coset-doubling scan step at index `rI`. -/
private def scanBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rI;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rI ← rI + rOne
  ] else [
    rTmp1 ← rMarkBase + rI;
    rTmp2 ← *rTmp1;
    if rTmp2 = rOne then [
      rI ← rI + rOne
    ] else [
      ⟪scanDoubleCode⟫
    ]
  ] ]

/-- Complete `O(2 ^ n)` coset-doubling Word-RAM decider for `AffineSubspaceMCSP`. -/
private def mainCode : Code .standard 20 := ram[
  ⟪setupCode⟫;
  while rI < rTwoN do [ ⟪findFirstBody⟫ ];
  if rSize = rZero then [
    rOut ← rZero
  ] else [
    rI ← rDst;
    while rI < rTwoN do [ ⟪scanBody⟫ ];
    if rOk = rZero then [
      rOut ← rZero
    ] else [
      rTmp1 ← rN - rDim;
      ⟪thresholdDecisionCode rOut rZero rOne rThr rTmp1⟫
    ]
  ] ]

private theorem exec_setupCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 12 ∧
      AffineBase x y ∧ y.regs rI = 0 ∧ y.regs rSize = 0 ∧
      y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem := by
  unfold setupCode
  refine (WP.seq ?_).exists_execWithin
  wram_call (exec_mcspSetupCode (by decide : 8 < 20) (rTmp := rTmp1) (by decide) x hw)
    with y1 ⟨hb1, hmem1⟩
  wram_exec [fits_zero w]
  exact ⟨(hb1.st (Or.inr (by decide)) _).st (Or.inr (by decide)) _, by wram_simp, by wram_simp,
    hmem1⟩

/-! ### Loop invariants and coset-doubling execution proofs -/

/-- Ghost state for the coset-doubling invariant during Phase 2 (`scanBody`). -/
private structure CosetInv (x : MCSP.Instance) (v0 : ℕ)
    (V : Submodule Bool (BitString x.arity)) (d : Data 20) : Prop where
  base : AffineBase x d
  v0_lt : v0 < 2 ^ x.arity
  rV0_eq : d.regs rV0 = v0
  rDim_eq : d.regs rDim = Module.finrank Bool V
  rSize_eq : d.regs rSize = 2 ^ Module.finrank Bool V
  rI_le : d.regs rI ≤ 2 ^ x.arity
  rOk_le : d.regs rOk ≤ 1
  ok0_exit : d.regs rOk = 0 → d.regs rI = 2 ^ x.arity
  not_aff : d.regs rOk = 0 → x ∉ AffineSubspaceMCSP
  table_eq : ∀ j (hj : j < 2 ^ x.arity), d.mem (3 + j) = (x.table ⟨j, hj⟩).toNat
  ok_coset_lt : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    d.mem (cosetBase x.arity + k) < 2 ^ x.arity
  ok_coset_mem : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    decodeBit x.arity (d.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V
  ok_coset_inj : d.regs rOk = 1 → ∀ k₁ < 2 ^ Module.finrank Bool V,
    ∀ k₂ < 2 ^ Module.finrank Bool V,
      d.mem (cosetBase x.arity + k₁) = d.mem (cosetBase x.arity + k₂) → k₁ = k₂
  ok_coset_true : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    x.function (decodeBit x.arity (d.mem (cosetBase x.arity + k))) = true
  ok_mark : d.regs rOk = 1 → ∀ u < 2 ^ x.arity,
    d.mem (markBase x.arity + u) ≤ 1 ∧
      (d.mem (markBase x.arity + u) = 1 ↔ decodeBit x.arity u + decodeBit x.arity v0 ∈ V)
  ok_covered : d.regs rOk = 1 → ∀ j, j < d.regs rI → ∀ (hjN : j < 2 ^ x.arity),
    x.table ⟨j, hjN⟩ = true → decodeBit x.arity j + decodeBit x.arity v0 ∈ V

private theorem coset_surj_of_inv {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hok : d.regs rOk = 1) :
    ∀ u < 2 ^ x.arity, decodeBit x.arity u + decodeBit x.arity v0 ∈ V →
      ∃ k < 2 ^ Module.finrank Bool V, d.mem (cosetBase x.arity + k) = u := by
  let S := 2 ^ Module.finrank Bool V
  let f : Fin S → V := fun k =>
    ⟨decodeBit x.arity (d.mem (cosetBase x.arity + k.val)) + decodeBit x.arity v0,
      hInv.ok_coset_mem hok k.val k.isLt⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    have hdec : decodeBit x.arity (d.mem (cosetBase x.arity + k₁.val)) =
        decodeBit x.arity (d.mem (cosetBase x.arity + k₂.val)) := by
      have h1 := congrArg (· + decodeBit x.arity v0) hval
      simpa only [add_assoc, BitString.add_self, add_zero] using h1
    exact Fin.ext (hInv.ok_coset_inj hok k₁.val k₁.isLt k₂.val k₂.isLt
      (decodeBit_injective (hInv.ok_coset_lt hok k₁.val k₁.isLt)
        (hInv.ok_coset_lt hok k₂.val k₂.isLt) hdec))
  have hcard : Nat.card (Fin S) = Nat.card V := by
    rw [Nat.card_fin, BitString.natCard_submodule_bool V]
  have e : Fin S ≃ V := Nonempty.some (Finite.card_eq.mp hcard)
  have hbij : Function.Bijective (e.symm ∘ f) :=
    Finite.injective_iff_bijective.mp (e.symm.injective.comp hinj)
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨k, hk⟩ := hbij.2 (e.symm v)
    exact ⟨k, e.symm.injective hk⟩
  intro u hu hmem
  obtain ⟨k, hk⟩ := hsurj ⟨decodeBit x.arity u + decodeBit x.arity v0, hmem⟩
  have hval := congrArg Subtype.val hk
  dsimp only [f] at hval
  have hdec : decodeBit x.arity (d.mem (cosetBase x.arity + k.val)) = decodeBit x.arity u := by
    have h1 := congrArg (· + decodeBit x.arity v0) hval
    simpa only [add_assoc, BitString.add_self, add_zero] using h1
  exact ⟨k.val, k.isLt, decodeBit_injective (hInv.ok_coset_lt hok k.val k.isLt) hu hdec⟩

/-- Inner loop invariant for `doubleStepBody` doubling `coset[0..S)` along `curI ^^^ v0`. -/
private structure DoubleInv (x : MCSP.Instance) (v0 curI : ℕ)
    (V : Submodule Bool (BitString x.arity)) (d0 : Data 20) (k : ℕ) (d : Data 20) : Prop where
  base : AffineBase x d
  rI_eq : d.regs rI = curI
  rV0_eq : d.regs rV0 = v0
  rSize_eq : d.regs rSize = 2 ^ Module.finrank Bool V
  rDim_eq : d.regs rDim = Module.finrank Bool V
  rDelta_eq : d.regs rDelta = curI ^^^ v0
  rDst_eq : d.regs rDst = cosetBase x.arity + 2 ^ Module.finrank Bool V
  rOk_eq : d.regs rOk = 1
  rK_eq : d.regs rK = k
  old : ∀ j < 2 ^ Module.finrank Bool V,
    d.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j)
  new : ∀ j < k,
    d.mem (cosetBase x.arity + (2 ^ Module.finrank Bool V + j)) =
      d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0)
  new_true : ∀ j < k,
    x.function (decodeBit x.arity (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true
  mark : ∀ u < 2 ^ x.arity, d.mem (markBase x.arity + u) ≤ 1 ∧
    (d.mem (markBase x.arity + u) = 1 ↔
      decodeBit x.arity u + decodeBit x.arity v0 ∈ V ∨
        ∃ j < k, d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = u)
  table_eq : ∀ j (hj : j < 2 ^ x.arity), d.mem (3 + j) = (x.table ⟨j, hj⟩).toNat

/-- Early-break postcondition when `doubleStepBody` detects a 3-point affine-closure witness. -/
private def DoubleFail (x : MCSP.Instance) (v0 curI : ℕ)
    (V : Submodule Bool (BitString x.arity)) (y : Data 20) : Prop :=
  AffineBase x y ∧ y.regs rI = curI ∧ y.regs rV0 = v0 ∧
    y.regs rSize = 2 ^ Module.finrank Bool V ∧ y.regs rDim = Module.finrank Bool V ∧
    y.regs rOk = 0 ∧ x ∉ AffineSubspaceMCSP ∧
    ∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat

private theorem exec_doubleStepBody_fail (x : MCSP.Instance) {w v0 curI k : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hw : x.arity + 4 ≤ w)
    (hcurI_true : x.function (decodeBit x.arity curI) = true)
    (hv0_true : x.function (decodeBit x.arity v0) = true)
    (hk_lt : k < 2 ^ Module.finrank Bool V)
    {d0 d : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hIn : DoubleInv x v0 curI V d0 k d)
    {hu_lt : d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0) < 2 ^ x.arity}
    (hu_val : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = false) :
    ∃ y, ExecWithin w doubleStepBody d y 8 ∧ DoubleFail x v0 curI V y ∧
      ¬Cond.Holds (.lt rK rSize) y := by
  set S := 2 ^ Module.finrank Bool V
  have hS_le : S ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (finrank_le_arity_bool V)
  set u := d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0)
  have hu_tab0 : d.mem (3 + u) = 0 := by simpa [u, hu_val] using hIn.table_eq u hu_lt
  have hnot_aff : x ∉ AffineSubspaceMCSP := by
    have hu_eq : decodeBit x.arity (d0.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 +
        decodeBit x.arity curI = decodeBit x.arity u := by
      dsimp only [u]
      rw [decodeBit_xor, decodeBit_xor]
      abel
    exact not_mem_affineSubspaceMCSP_of_three_point_fail x (hInv.ok_coset_true hok0 k hk_lt)
      hv0_true hcurI_true (by rw [hu_eq, function_decodeBit x hu_lt]; exact hu_val)
  wram_exec [doubleStepBody, affine_addr_fits hw, hIn.base.cosetB, hIn.base.three, hIn.base.zero,
    hIn.rK_eq, hIn.rDelta_eq, hIn.rSize_eq, hIn.old k hk_lt, hu_tab0]
  exact ⟨⟨by repeat (first | exact hIn.base | apply MCSPBase.st _ (by decide)),
    by wram_simp [hIn.rI_eq], by wram_simp [hIn.rV0_eq], by wram_simp [hIn.rSize_eq, S],
    by wram_simp [hIn.rDim_eq], by wram_simp, hnot_aff, hIn.table_eq⟩,
    by simp only [Cond.holds_lt]; wram_simp [hIn.rSize_eq]⟩

private theorem exec_doubleStepBody_ok (x : MCSP.Instance) {w v0 curI k : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hw : x.arity + 4 ≤ w)
    (h2S_le : 2 * 2 ^ Module.finrank Bool V ≤ 2 ^ x.arity)
    (hk_lt : k < 2 ^ Module.finrank Bool V)
    {d0 d : Data 20} (hIn : DoubleInv x v0 curI V d0 k d)
    {hu_lt : d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0) < 2 ^ x.arity}
    (hu_true : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = true) :
    ∃ y, ExecWithin w doubleStepBody d y 12 ∧ DoubleInv x v0 curI V d0 (k + 1) y := by
  set S := 2 ^ Module.finrank Bool V
  set u := d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0)
  have hu_tab1 : d.mem (3 + u) = 1 := by simpa [u, hu_true] using hIn.table_eq u hu_lt
  wram_exec [doubleStepBody, affine_addr_fits hw, hIn.base.cosetB, hIn.base.three, hIn.base.zero,
    hIn.base.one, hIn.base.markB, hIn.rK_eq, hIn.rDelta_eq, hIn.rSize_eq, hIn.rDst_eq,
    hIn.old k hk_lt, hu_tab1]
  refine
    { base := by
        repeat (first | exact hIn.base | apply MCSPBase.wr | apply MCSPBase.st _ (by decide))
      rI_eq := by wram_simp [hIn.rI_eq]
      rV0_eq := by wram_simp [hIn.rV0_eq]
      rSize_eq := by wram_simp [hIn.rSize_eq, S]
      rDim_eq := by wram_simp [hIn.rDim_eq]
      rDelta_eq := by wram_simp [hIn.rDelta_eq]
      rDst_eq := by wram_simp [hIn.rDst_eq, S]
      rOk_eq := by wram_simp [hIn.rOk_eq]
      rK_eq := by wram_simp
      old := fun j hj => by update_simp; exact hIn.old j hj
      new := fun j hj => by
        by_cases hjk : j = k
        · subst hjk; update_simp
        · update_simp; exact hIn.new j (by omega)
      new_true := fun j hj => by
        by_cases hjk : j = k
        · subst hjk
          change x.function (decodeBit x.arity u) = true
          rw [function_decodeBit x hu_lt]
          exact hu_true
        · exact hIn.new_true j (by omega)
      mark := fun z hz => ?_
      table_eq := fun j hj => by update_simp; exact hIn.table_eq j hj }
  by_cases hzu : z = u
  · subst hzu
    update_simp
    exact ⟨le_rfl, ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩, fun _ => rfl⟩⟩
  · update_simp
    have hm := hIn.mark z hz
    refine ⟨hm.1, hm.2.trans
      ⟨fun h => h.elim Or.inl fun ⟨j, hj, hjeq⟩ => Or.inr ⟨j, by omega, hjeq⟩,
       fun h => h.elim Or.inl fun ⟨j, hj, hjeq⟩ => ?_⟩⟩
    by_cases hjk : j = k
    · subst hjk; exact False.elim (hzu hjeq.symm)
    · exact Or.inr ⟨j, by omega, hjeq⟩

/-- Algebraic postcondition after a full successful coset doubling from `V` to
`V ⊔ span {decodeBit curI + decodeBit v0}`. -/
private theorem doubleLoop_post (x : MCSP.Instance) {v0 curI : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hi_lt : curI < 2 ^ x.arity)
    (hnotV : decodeBit x.arity curI + decodeBit x.arity v0 ∉ V)
    {d0 y : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hyOld : ∀ j < 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j))
    (hyNew : ∀ j < 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + (2 ^ Module.finrank Bool V + j)) =
        d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))
    (hyNewT : ∀ j < 2 ^ Module.finrank Bool V,
      x.function (decodeBit x.arity (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true)
    (hyMark : ∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
      (y.mem (markBase x.arity + u) = 1 ↔
        decodeBit x.arity u + decodeBit x.arity v0 ∈ V ∨
          ∃ j < 2 ^ Module.finrank Bool V,
            d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = u)) :
    (∀ k < 2 * 2 ^ Module.finrank Bool V, y.mem (cosetBase x.arity + k) < 2 ^ x.arity) ∧
    (∀ k < 2 * 2 ^ Module.finrank Bool V,
      decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈
        V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}) ∧
    (∀ k₁ < 2 * 2 ^ Module.finrank Bool V, ∀ k₂ < 2 * 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + k₁) = y.mem (cosetBase x.arity + k₂) → k₁ = k₂) ∧
    (∀ k < 2 * 2 ^ Module.finrank Bool V,
      x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true) ∧
    (∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
      (y.mem (markBase x.arity + u) = 1 ↔
        decodeBit x.arity u + decodeBit x.arity v0 ∈
          V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0})) := by
  set S := 2 ^ Module.finrank Bool V
  set δ := decodeBit x.arity curI + decodeBit x.arity v0
  set V' := V ⊔ Submodule.span Bool {δ}
  have hdelta_dec : decodeBit x.arity (curI ^^^ v0) = δ := decodeBit_xor
  have hdelta_lt : curI ^^^ v0 < 2 ^ x.arity := Nat.xor_lt_two_pow hi_lt hInv.v0_lt
  have hy_new : ∀ k, S ≤ k → k < 2 * S →
      y.mem (cosetBase x.arity + k) = d0.mem (cosetBase x.arity + (k - S)) ^^^ (curI ^^^ v0) := by
    intro k hk1 hk2
    conv_lhs => rw [← Nat.add_sub_of_le hk1]
    exact hyNew (k - S) (by omega)
  have hcancel : ∀ a b : BitString x.arity, a + δ + b + δ = a + b := fun a b => by
    rw [add_right_comm a δ b, add_assoc, BitString.add_self, add_zero]
  have hcoset : ∀ k < 2 * S,
      y.mem (cosetBase x.arity + k) < 2 ^ x.arity ∧
      decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V' ∧
      x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true := by
    intro k hk
    by_cases hkS : k < S
    · rw [hyOld k hkS, mem_sup_span_singleton_bool]
      exact ⟨hInv.ok_coset_lt hok0 k hkS, Or.inl (hInv.ok_coset_mem hok0 k hkS),
        hInv.ok_coset_true hok0 k hkS⟩
    · rw [hy_new k (by omega) hk]
      refine ⟨Nat.xor_lt_two_pow (hInv.ok_coset_lt hok0 (k - S) (by omega)) hdelta_lt, ?_,
        hyNewT (k - S) (by omega)⟩
      rw [mem_sup_span_singleton_bool, decodeBit_xor, hdelta_dec, hcancel]
      exact Or.inr (hInv.ok_coset_mem hok0 (k - S) (by omega))
  -- Verify injectivity across old/new halves and equivalence of the updated mark bitmap.
  refine ⟨fun k hk => (hcoset k hk).1, fun k hk => (hcoset k hk).2.1, ?_,
    fun k hk => (hcoset k hk).2.2, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this k₂ hk₂ k₁ hk₁ heq.symm (by omega)).symm
    by_cases h1 : k₁ < S <;> by_cases h2 : k₂ < S
    · rw [hyOld k₁ h1, hyOld k₂ h2] at heq
      exact hInv.ok_coset_inj hok0 k₁ h1 k₂ h2 heq
    · rw [hyOld k₁ h1, hy_new k₂ (by omega) hk₂] at heq
      have hδ_eq : δ =
          (decodeBit x.arity (d0.mem (cosetBase x.arity + k₁)) + decodeBit x.arity v0) +
          (decodeBit x.arity (d0.mem (cosetBase x.arity + (k₂ - S))) + decodeBit x.arity v0) := by
        rw [heq, decodeBit_xor, hdelta_dec, add_right_comm _ δ, add_comm _ δ, add_assoc,
          BitString.add_self, add_zero]
      exact False.elim (hnotV (show δ ∈ V from hδ_eq ▸
        V.add_mem (hInv.ok_coset_mem hok0 k₁ h1) (hInv.ok_coset_mem hok0 (k₂ - S) (by omega))))
    · omega
    · rw [hy_new k₁ (by omega) hk₁, hy_new k₂ (by omega) hk₂] at heq
      have hxor : d0.mem (cosetBase x.arity + (k₁ - S)) =
          d0.mem (cosetBase x.arity + (k₂ - S)) := by
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
          congrArg (· ^^^ (curI ^^^ v0)) heq
      have := hInv.ok_coset_inj hok0 (k₁ - S) (by omega) (k₂ - S) (by omega) hxor
      omega
  · intro u hu
    refine ⟨(hyMark u hu).1, (hyMark u hu).2.trans ?_⟩
    rw [mem_sup_span_singleton_bool]
    refine or_congr_right ⟨fun ⟨j, hj, hju⟩ => ?_, fun hvd => ?_⟩
    · rw [← hju, decodeBit_xor, hdelta_dec, hcancel]
      exact hInv.ok_coset_mem hok0 j hj
    · obtain ⟨j, hj, hjeq⟩ := coset_surj_of_inv hInv hok0 (u ^^^ (curI ^^^ v0))
        (Nat.xor_lt_two_pow hu hdelta_lt) (by rwa [decodeBit_xor, hdelta_dec, add_right_comm])
      exact ⟨j, hj, by rw [hjeq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩

private theorem exec_doubleLoop (x : MCSP.Instance) {w v0 curI : ℕ}
    {V : Submodule Bool (BitString x.arity)}
    (hw : x.arity + 4 ≤ w) (hi_lt : curI < 2 ^ x.arity)
    (hi_true : x.table ⟨curI, hi_lt⟩ = true)
    (hnotV : decodeBit x.arity curI + decodeBit x.arity v0 ∉ V)
    {d0 : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hd0_rI : d0.regs rI = curI)
    (hd0_rDelta : d0.regs rDelta = curI ^^^ v0)
    (hd0_rDst : d0.regs rDst = cosetBase x.arity + 2 ^ Module.finrank Bool V)
    (hd0_rK : d0.regs rK = 0) :
    ∃ y t, ExecWithin w (.loop (.lt rK rSize) doubleStepBody) d0 y t ∧
      AffineBase x y ∧ y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = 2 ^ Module.finrank Bool V ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rOk ≤ 1 ∧
      (∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ∧
      (y.regs rOk = 0 → t ≤ 14 * 2 ^ Module.finrank Bool V ∧ x ∉ AffineSubspaceMCSP) ∧
      (y.regs rOk = 1 → t ≤ 14 * 2 ^ Module.finrank Bool V + 2 ∧
        (∀ k < 2 * 2 ^ Module.finrank Bool V, y.mem (cosetBase x.arity + k) < 2 ^ x.arity) ∧
        (∀ k < 2 * 2 ^ Module.finrank Bool V,
          decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈
            V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}) ∧
        (∀ k₁ < 2 * 2 ^ Module.finrank Bool V, ∀ k₂ < 2 * 2 ^ Module.finrank Bool V,
          y.mem (cosetBase x.arity + k₁) = y.mem (cosetBase x.arity + k₂) → k₁ = k₂) ∧
        (∀ k < 2 * 2 ^ Module.finrank Bool V,
          x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true) ∧
        (∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
          (y.mem (markBase x.arity + u) = 1 ↔
            decodeBit x.arity u + decodeBit x.arity v0 ∈
              V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}))) := by
  set S := 2 ^ Module.finrank Bool V
  set δ := decodeBit x.arity curI + decodeBit x.arity v0
  set V' := V ⊔ Submodule.span Bool {δ}
  have h2S_le : 2 * S ≤ 2 ^ x.arity := two_mul_two_pow_finrank_le_of_notMem V hnotV
  have hv0_true : x.function (decodeBit x.arity v0) = true := by
    obtain ⟨k0, hk0, hmem0⟩ := coset_surj_of_inv hInv hok0 v0 hInv.v0_lt
      (BitString.add_self _ ▸ V.zero_mem)
    rw [← hmem0]
    exact hInv.ok_coset_true hok0 k0 hk0
  have hcurI_true : x.function (decodeBit x.arity curI) = true := by
    rw [function_decodeBit x hi_lt]
    exact hi_true
  -- Run the doubling loop via the shared early-break counting-loop combinator.
  have hIn0 : DoubleInv x v0 curI V d0 0 d0 :=
    { base := hInv.base, rI_eq := hd0_rI, rV0_eq := hInv.rV0_eq, rSize_eq := hInv.rSize_eq
      rDim_eq := hInv.rDim_eq, rDelta_eq := hd0_rDelta, rDst_eq := hd0_rDst, rOk_eq := hok0
      rK_eq := hd0_rK, old := fun _ _ => rfl, new := fun _ h => by omega
      new_true := fun _ h => by omega
      mark := fun u hu => by
        have hm := hInv.ok_mark hok0 u hu
        exact ⟨hm.1, hm.2.trans (by simp only [Nat.not_lt_zero, false_and, exists_false, or_false])⟩
      table_eq := hInv.table_eq }
  obtain ⟨y, t, he, hpost⟩ := loop_count_or_break (index := rK) (limit := rSize) (N := S)
    (Tstep := 12) (Tbreak := 8) (DoubleInv x v0 curI V d0) (fun _ y => DoubleFail x v0 curI V y)
    (fun _ _ h => h.rK_eq) (fun _ _ h => h.rSize_eq) (fun k d hk_lt hIn => by
      have hu_lt := Nat.xor_lt_two_pow (hInv.ok_coset_lt hok0 k hk_lt)
        (Nat.xor_lt_two_pow hi_lt hInv.v0_lt)
      by_cases hu_val : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = false
      · exact Or.inr (exec_doubleStepBody_fail x hw hcurI_true hv0_true hk_lt hInv hok0 hIn hu_val)
      · have hu_true : x.table ⟨_, hu_lt⟩ = true := by cases h : x.table ⟨_, hu_lt⟩ <;> simp_all
        exact Or.inl (exec_doubleStepBody_ok x hw h2S_le hk_lt hIn hu_true)) (Nat.zero_le S) hIn0
  rcases hpost with ⟨hS, ht⟩ | ⟨k, _, hk_lt, ⟨hb, hI, hV0, hSz, hDim, hOk, hNA, hTab⟩, ht⟩
  · have hok1 := hS.rOk_eq
    refine ⟨y, t, he, hS.base, hS.rI_eq, hS.rV0_eq, hS.rSize_eq, hS.rDim_eq, by omega, hS.table_eq,
      fun h0 => absurd h0 (by omega), fun _ => ⟨by omega,
        doubleLoop_post x hi_lt hnotV hInv hok0 hS.old hS.new hS.new_true hS.mark⟩⟩
  · have hbound : k * 14 + 12 ≤ 14 * S := by
      have hmul : (k + 1) * 14 ≤ S * 14 := Nat.mul_le_mul_right 14 hk_lt
      omega
    exact ⟨y, t, he, hb, hI, hV0, hSz, hDim, by omega, hTab, fun _ => ⟨by omega, hNA⟩,
      fun h1 => absurd h1 (by omega)⟩

/-! ### Amortized linear-potential scan (`scanDoubleCode`, `scanBody`) -/

private noncomputable def scanPot (n : ℕ) (V : Submodule Bool (BitString n)) (d : Data 20) : ℕ :=
  if d.regs rOk = 0 then 0 else 10 * (2 ^ n - d.regs rI) + 24 * (2 ^ n - 2 ^ Module.finrank Bool V)

private theorem CosetInv.set_scratch {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20} (hInv : CosetInv x v0 V d)
    {r : Fin 20} (hr : 15 ≤ r.val) (v : ℕ) : CosetInv x v0 V (d.set r v) := by
  have heq : ∀ s : Fin 20, s.val ≤ 14 → (d.set r v).regs s = d.regs s := fun s hs => by
    have hne : s ≠ r := fun h => by subst h; omega
    wram_simp [hne]
  exact
    { base := hInv.base.st (Or.inr (by omega)) v
      v0_lt := hInv.v0_lt
      rV0_eq := (heq rV0 (by decide)).trans hInv.rV0_eq
      rDim_eq := (heq rDim (by decide)).trans hInv.rDim_eq
      rSize_eq := (heq rSize (by decide)).trans hInv.rSize_eq
      rI_le := (heq rI (by decide)).symm ▸ hInv.rI_le
      rOk_le := (heq rOk (by decide)).symm ▸ hInv.rOk_le
      ok0_exit := fun h0 =>
        (heq rI (by decide)).trans (hInv.ok0_exit ((heq rOk (by decide)).symm.trans h0))
      not_aff := fun h0 => hInv.not_aff ((heq rOk (by decide)).symm.trans h0)
      table_eq := hInv.table_eq
      ok_coset_lt := fun h1 => hInv.ok_coset_lt ((heq rOk (by decide)).symm.trans h1)
      ok_coset_mem := fun h1 => hInv.ok_coset_mem ((heq rOk (by decide)).symm.trans h1)
      ok_coset_inj := fun h1 => hInv.ok_coset_inj ((heq rOk (by decide)).symm.trans h1)
      ok_coset_true := fun h1 => hInv.ok_coset_true ((heq rOk (by decide)).symm.trans h1)
      ok_mark := fun h1 => hInv.ok_mark ((heq rOk (by decide)).symm.trans h1)
      ok_covered := fun h1 j hj =>
        hInv.ok_covered ((heq rOk (by decide)).symm.trans h1) j ((heq rI (by decide)) ▸ hj) }

private theorem CosetInv.advance_i {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20} (hInv : CosetInv x v0 V d)
    (hok : d.regs rOk = 1) (hi_lt : d.regs rI < 2 ^ x.arity)
    (hcov : x.table ⟨d.regs rI, hi_lt⟩ = true →
      decodeBit x.arity (d.regs rI) + decodeBit x.arity v0 ∈ V) :
    CosetInv x v0 V (d.set rI (d.regs rI + 1)) :=
  { base := hInv.base.st (Or.inr (by decide)) _, v0_lt := hInv.v0_lt
    rV0_eq := by wram_simp [hInv.rV0_eq], rDim_eq := by wram_simp [hInv.rDim_eq]
    rSize_eq := by wram_simp [hInv.rSize_eq], rI_le := by wram_simp; omega
    rOk_le := by wram_simp [hok], ok0_exit := fun h0 => by wram_simp [hok] at h0
    not_aff := fun h0 => by wram_simp [hok] at h0, table_eq := hInv.table_eq
    ok_coset_lt := fun _ => hInv.ok_coset_lt hok, ok_coset_mem := fun _ => hInv.ok_coset_mem hok
    ok_coset_inj := fun _ => hInv.ok_coset_inj hok, ok_coset_true := fun _ => hInv.ok_coset_true hok
    ok_mark := fun _ => hInv.ok_mark hok
    ok_covered := fun _ j hj hjN hjt => by
      wram_simp at hj
      by_cases hji : j = d.regs rI
      · subst hji; exact hcov hjt
      · exact hInv.ok_covered hok j (by omega) hjN hjt }

/-- Execution of `scanDoubleCode` (Case C of `scanBody`): doubles `V` via `exec_doubleLoop`. -/
private theorem exec_scanDoubleCode (x : MCSP.Instance) {w v0 : ℕ}
    (hw : x.arity + 4 ≤ w) {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hok : d.regs rOk = 1)
    (hi_lt : d.regs rI < 2 ^ x.arity) (hval1 : x.table ⟨d.regs rI, hi_lt⟩ = true)
    (hmemV : decodeBit x.arity (d.regs rI) + decodeBit x.arity v0 ∉ V) :
    ∃ V' y t, ExecWithin w scanDoubleCode d y t ∧ CosetInv x v0 V' y ∧
      t + 10 + scanPot x.arity V' y ≤ scanPot x.arity V d := by
  set N := 2 ^ x.arity
  set curI := d.regs rI
  set S := 2 ^ Module.finrank Bool V
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hS_pos : 1 ≤ S := Nat.one_le_two_pow
  have h2S_le : 2 * S ≤ N := two_mul_two_pow_finrank_le_of_notMem V hmemV
  have hxor_lt : curI ^^^ v0 < N := Nat.xor_lt_two_pow hi_lt hInv.v0_lt
  have hpot_d : scanPot x.arity V d = 10 * (N - curI) + 24 * (N - S) := by
    simp only [scanPot, show d.regs rOk ≠ 0 by omega, ↓reduceIte, N, S, curI]
  let y6 := ((d.set rDelta (curI ^^^ v0)).set rDst (cosetBase x.arity + S)).set rK 0
  have he_pre : ExecWithin w scanDoublePre d y6 3 := by
    wram_exec [scanDoublePre, affine_addr_fits hw, hInv.rV0_eq, hInv.base.cosetB, hInv.rSize_eq]
  have hInv6 : CosetInv x v0 V y6 :=
    ((hInv.set_scratch (by decide) _).set_scratch (by decide) _).set_scratch (by decide) _
  obtain ⟨y7, t7, he7, hy7b, hy7I, hy7V0, hy7Sz, hy7Dim, hy7Ok, hy7Tab, hfail, hsucc⟩ :=
    exec_doubleLoop x hw hi_lt hval1 hmemV hInv6 (by wram_simp [y6, hok])
      (by wram_simp [y6, curI]) (by wram_simp [y6]) (by wram_simp [y6, S]) (by wram_simp [y6])
  by_cases hok7 : y7.regs rOk = 0
  · obtain ⟨ht7, hnot_aff⟩ := hfail hok7
    have he_post : ExecWithin w (.branch (.eq rOk rZero) (.op (.copy rI rTwoN))
        (ram[ rSize ← rSize + rSize; rDim ← rDim + rOne; rI ← rI + rOne ]))
        y7 (y7.set rI N) 3 := by
      wram_exec [hok7, hy7b.zero, hy7b.twoN]
    refine ⟨V, y7.set rI N, 3 + (t7 + 3), he_pre.seq (he7.seq he_post),
      { base := hy7b.st (Or.inr (by decide)) _, v0_lt := hInv.v0_lt
        rV0_eq := by wram_simp [hy7V0], rDim_eq := by wram_simp [hy7Dim]
        rSize_eq := by wram_simp [hy7Sz, S], rI_le := by wram_simp [N, le_rfl]
        rOk_le := by wram_simp [hok7], ok0_exit := fun _ => by wram_simp [N]
        not_aff := fun _ => hnot_aff, table_eq := hy7Tab
        ok_coset_lt := fun h1 => by wram_simp [hok7] at h1
        ok_coset_mem := fun h1 => by wram_simp [hok7] at h1
        ok_coset_inj := fun h1 => by wram_simp [hok7] at h1
        ok_coset_true := fun h1 => by wram_simp [hok7] at h1
        ok_mark := fun h1 => by wram_simp [hok7] at h1
        ok_covered := fun h1 => by wram_simp [hok7] at h1 }, ?_⟩
    rw [hpot_d]
    simp only [scanPot]
    wram_simp [hok7]
    omega
  · have hok7' : y7.regs rOk = 1 := by omega
    obtain ⟨ht7, hclt, hcmem, hcinj, hctrue, hmk⟩ := hsucc hok7'
    let V' := V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}
    have hdim' : Module.finrank Bool V' = Module.finrank Bool V + 1 :=
      finrank_sup_span_singleton_of_notMem V hmemV
    have h2S_eq : 2 ^ Module.finrank Bool V' = 2 * S := by rw [hdim', pow_succ, mul_comm]
    have hdim_le : Module.finrank Bool V + 1 ≤ N :=
      (hdim' ▸ finrank_le_arity_bool V').trans Nat.lt_two_pow_self.le
    let y10 := ((y7.set rSize (S + S)).set rDim (Module.finrank Bool V + 1)).set rI (curI + 1)
    have he_post : ExecWithin w (.branch (.eq rOk rZero) (.op (.copy rI rTwoN))
        (ram[ rSize ← rSize + rSize; rDim ← rDim + rOne; rI ← rI + rOne ]))
        y7 y10 5 := by
      wram_exec [affine_addr_fits hw, hok7', hy7b.zero, hy7b.one, hy7Sz, hy7Dim, hy7I]
    refine ⟨V', y10, 3 + (t7 + 5), he_pre.seq (he7.seq he_post),
      { base := ((hy7b.st (Or.inr (by decide)) _).st (Or.inr (by decide)) _).st
          (Or.inr (by decide)) _, v0_lt := hInv.v0_lt
        rV0_eq := by wram_simp [y10, hy7V0], rDim_eq := by wram_simp [y10, hdim']
        rSize_eq := by wram_simp [y10]; omega
        rI_le := by wram_simp [y10]; omega
        rOk_le := by wram_simp [y10, hok7']
        ok0_exit := fun h0 => by wram_simp [y10, hok7'] at h0
        not_aff := fun h0 => by wram_simp [y10, hok7'] at h0
        table_eq := hy7Tab
        ok_coset_lt := fun _ k hk => hclt k (h2S_eq ▸ hk)
        ok_coset_mem := fun _ k hk => hcmem k (h2S_eq ▸ hk)
        ok_coset_inj := fun _ k₁ hk₁ k₂ hk₂ => hcinj k₁ (h2S_eq ▸ hk₁) k₂ (h2S_eq ▸ hk₂)
        ok_coset_true := fun _ k hk => hctrue k (h2S_eq ▸ hk)
        ok_mark := fun _ => hmk
        ok_covered := fun _ j hj hjN hjt => by
          wram_simp [y10] at hj
          rw [mem_sup_span_singleton_bool]
          exact if hji : j = curI then Or.inr (hji ▸ BitString.add_self _ ▸ V.zero_mem)
            else Or.inl (hInv.ok_covered hok j (by omega) hjN hjt) }, ?_⟩
    rw [hpot_d]
    simp only [scanPot, h2S_eq, N, S, y10]
    wram_simp [hok7']
    omega

/-- Execution of `scanBody` preserving `CosetInv` and paying via the linear potential
`10 * (N - i) + 24 * (N - size)`. -/
private theorem exec_scanBody (x : MCSP.Instance) {w v0 : ℕ}
    (hw : x.arity + 4 ≤ w) {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hcond : Cond.Holds (.lt rI rTwoN) d) (hok : d.regs rOk = 1) :
    ∃ V' y t, ExecWithin w scanBody d y t ∧ CosetInv x v0 V' y ∧
      t + 2 + scanPot x.arity V' y ≤ scanPot x.arity V d := by
  set N := 2 ^ x.arity
  set curI := d.regs rI
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hi_lt : curI < N := by
    simp only [Cond.holds_lt, hInv.base.twoN] at hcond
    exact hcond
  have htab : d.mem (3 + curI) = (x.table ⟨curI, hi_lt⟩).toNat := hInv.table_eq curI hi_lt
  have hf_3i : Fits w (3 + curI) := affine_addr_fits hw (by omega)
  have hf_i1 : Fits w (curI + 1) := affine_addr_fits hw (by omega)
  have hf_mi : Fits w (markBase x.arity + curI) := affine_addr_fits hw (by wram_omega)
  have hpot_d : scanPot x.arity V d = 10 * (N - curI) + 24 * (N - 2 ^ Module.finrank Bool V) := by
    simp only [scanPot, show d.regs rOk ≠ 0 by omega, ↓reduceIte, N, curI]
  have hpot_inc : ∀ z : Data 20, z.regs rOk = 1 → z.regs rI = curI + 1 →
      scanPot x.arity V z = 10 * (N - (curI + 1)) + 24 * (N - 2 ^ Module.finrank Bool V) :=
    fun z h1 h2 => by simp only [scanPot, h1, h2, Nat.one_ne_zero, ↓reduceIte, N]
  let y1 := (d.set rTmp1 (3 + curI)).set rTmp2 (d.mem (3 + curI))
  have hInv1 : CosetInv x v0 V y1 :=
    (hInv.set_scratch (by decide) _).set_scratch (by decide) _
  by_cases hval : x.table ⟨curI, hi_lt⟩ = false
  · have htab0 : d.mem (3 + curI) = 0 := by simpa [hval] using htab
    have hI1 : y1.regs rI = curI := by wram_simp [y1, curI]
    refine ⟨V, y1.set rI (curI + 1), 4, ?_, ?_, ?_⟩
    · wram_exec [scanBody, hInv.base.three, hInv.base.zero, hInv.base.one, htab0]
    · simpa only [hI1] using hInv1.advance_i (by wram_simp [y1, hok]) (hI1.symm ▸ hi_lt)
        fun ht => Bool.noConfusion
          ((congrArg x.table (Fin.ext hI1 :
            (⟨y1.regs rI, hI1.symm ▸ hi_lt⟩ : Fin (2 ^ x.arity)) =
              (⟨curI, hi_lt⟩ : Fin (2 ^ x.arity))) ▸ ht).symm.trans hval)
    · rw [hpot_d, hpot_inc _ (by wram_simp [y1, hok]) (by wram_simp)]
      omega
  · have hval1 : x.table ⟨curI, hi_lt⟩ = true := by cases h : x.table ⟨curI, hi_lt⟩ <;> simp_all
    have htab1 : d.mem (3 + curI) = 1 := by simpa [hval1] using htab
    let y3 := (y1.set rTmp1 (markBase x.arity + curI)).set rTmp2 (d.mem (markBase x.arity + curI))
    have hInv3 : CosetInv x v0 V y3 :=
      (hInv1.set_scratch (by decide) _).set_scratch (by decide) _
    have hI3 : y3.regs rI = curI := by wram_simp [y3, y1, curI]
    by_cases hmemV : decodeBit x.arity curI + decodeBit x.arity v0 ∈ V
    · have hmk1 : d.mem (markBase x.arity + curI) = 1 := (hInv.ok_mark hok curI hi_lt).2.mpr hmemV
      refine ⟨V, y3.set rI (curI + 1), 8, ?_, ?_, ?_⟩
      · wram_exec [scanBody, hInv.base.three, hInv.base.zero, hInv.base.one, hInv.base.markB,
          htab1, hmk1]
      · simpa only [hI3] using hInv3.advance_i (by wram_simp [y3, y1, hok]) (hI3.symm ▸ hi_lt)
          (fun _ => by simpa only [hI3] using hmemV)
      · rw [hpot_d, hpot_inc _ (by wram_simp [y3, y1, hok]) (by wram_simp)]
        omega
    · have hmk0 : d.mem (markBase x.arity + curI) = 0 := by
        have hm := hInv.ok_mark hok curI hi_lt
        have hne1 : d.mem (markBase x.arity + curI) ≠ 1 := fun h => hmemV (hm.2.mp h)
        omega
      have hpot3 : scanPot x.arity V y3 = scanPot x.arity V d := by
        simp only [scanPot]
        wram_simp [y3, y1, curI]
      obtain ⟨V', y, t, heC, hInv', hpay⟩ :=
        exec_scanDoubleCode x hw hInv3 (by wram_simp [y3, y1, hok])
          (hI3.symm ▸ hi_lt) (by simpa only [hI3] using hval1) (by simpa only [hI3] using hmemV)
      have hstepC : ∃ y', ExecWithin w scanBody d y' (t + 8) ∧ y' = y := by
        unfold scanBody
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hInv.base.three, hInv.base.zero, hInv.base.one, hInv.base.markB, htab1, hmk0]
        wram_call heC
        exact ⟨by omega, trivial⟩
      obtain ⟨_, he_body, hy'⟩ := hstepC
      rw [hy'] at he_body
      exact ⟨V', y, t + 8, he_body, hInv', by linarith [hpot3]⟩

/-! ### Phase 1 (`findFirstBody`) and complete `mainCode` verification -/

private theorem exists_first_true_index (x : MCSP.Instance) :
    ∃ i0 ≤ 2 ^ x.arity,
      (∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false) ∧
      (∀ hi0 : i0 < 2 ^ x.arity, x.table ⟨i0, hi0⟩ = true) := by
  let S := Finset.univ.filter fun j : Fin (2 ^ x.arity) => x.table j = true
  by_cases hne : S.Nonempty
  · refine ⟨(S.min' hne).val, (S.min' hne).isLt.le, ?_,
      fun _ => (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
    intro j hj hjN
    exact Bool.eq_false_iff.mpr fun htr =>
      Nat.not_le.mpr hj
        (Finset.min'_le S ⟨j, hjN⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩))
  · exact ⟨2 ^ x.arity, le_rfl, fun j _ hjN => Bool.eq_false_iff.mpr fun htr =>
      hne ⟨⟨j, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩⟩, fun h => by omega⟩

private theorem cosetInv_singleton (x : MCSP.Instance) {i0 : ℕ}
    (hi0_lt : i0 < 2 ^ x.arity) (htr : x.table ⟨i0, hi0_lt⟩ = true)
    (hi0_before : ∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false)
    {y : Data 20} (hyb : AffineBase x y) (h2 : y.regs rSize = 1) (h3 : y.regs rV0 = i0)
    (h4 : y.regs rDim = 0) (h5 : y.regs rOk = 1)
    (h7 : y.mem = Function.update
      (Function.update (Data.init (encodeMCSPWords x) : Data 20).mem
        (cosetBase x.arity) i0) (markBase x.arity + i0) 1) :
    CosetInv x i0 ⊥ (y.set rI (i0 + 1)) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hcos0 : ∀ k < 2 ^ Module.finrank Bool (⊥ : Submodule Bool (BitString x.arity)),
      (y.set rI (i0 + 1)).mem (cosetBase x.arity + k) = i0 := fun k hk => by
    simp only [finrank_bot, pow_zero] at hk
    obtain rfl : k = 0 := by omega
    update_simp [h7]
  exact
    { base := hyb.st (Or.inr (by decide)) _, v0_lt := hi0_lt
      rV0_eq := by wram_simp [h3], rDim_eq := by wram_simp [h4, finrank_bot]
      rSize_eq := by wram_simp [h2, finrank_bot, pow_zero]
      rI_le := by wram_simp; omega
      rOk_le := by wram_simp [h5], ok0_exit := fun h0 => by wram_simp [h5] at h0
      not_aff := fun h0 => by wram_simp [h5] at h0
      table_eq := fun j hj => by update_simp [h7]; exact init_mem_table x hj
      ok_coset_lt := fun _ k hk => (hcos0 k hk).symm ▸ hi0_lt
      ok_coset_mem := fun _ k hk => by
        rw [hcos0 k hk, BitString.add_self]; exact Submodule.zero_mem _
      ok_coset_inj := fun _ k₁ hk₁ k₂ hk₂ _ => by
        simp only [finrank_bot, pow_zero] at hk₁ hk₂; omega
      ok_coset_true := fun _ k hk => by rw [hcos0 k hk, function_decodeBit x hi0_lt]; exact htr
      ok_mark := fun _ u hu => by
        by_cases hui : u = i0
        · subst hui
          update_simp [h7]
          exact ⟨le_rfl, ⟨fun _ => BitString.add_self _ ▸ Submodule.zero_mem _, fun _ => rfl⟩⟩
        · update_simp [h7]
          rw [init_mem_of_ge x (by wram_omega)]
          refine ⟨Nat.zero_le 1, ⟨fun h => by omega, fun hmem => ?_⟩⟩
          rw [Submodule.mem_bot] at hmem
          have hdec : decodeBit x.arity u = decodeBit x.arity i0 := by
            simpa only [add_assoc, BitString.add_self, add_zero, zero_add] using
              congrArg (· + decodeBit x.arity i0) hmem
          exact False.elim (hui (decodeBit_injective hu hi0_lt hdec))
      ok_covered := fun _ j hj hjN hjt => by
        wram_simp at hj
        by_cases hji : j = i0
        · exact hji ▸ BitString.add_self _ ▸ Submodule.zero_mem _
        · rw [hi0_before j (by omega) hjN] at hjt
          exact Bool.noConfusion hjt }

private theorem exec_findFirstLoop (x : MCSP.Instance) {w i0 : ℕ} (hw : x.arity + 4 ≤ w)
    (hi0_le : i0 ≤ 2 ^ x.arity)
    (hi0_before : ∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false)
    (hi0_at : ∀ hi0 : i0 < 2 ^ x.arity, x.table ⟨i0, hi0⟩ = true)
    {d1 : Data 20} (hb1 : AffineBase x d1) (hd1I : d1.regs rI = 0) (hd1Sz : d1.regs rSize = 0)
    (hd1Mem : d1.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    ∃ d2, ExecWithin w (.loop (.lt rI rTwoN) findFirstBody) d1 d2 (6 * i0 + 17) ∧
      ((AffineBase x d2 ∧ d2.regs rSize = 0 ∧ i0 = 2 ^ x.arity) ∨
       (AffineBase x d2 ∧ i0 < 2 ^ x.arity ∧ d2.regs rSize = 1 ∧ d2.regs rOk = 1 ∧
         d2.regs rDst = i0 + 1 ∧ CosetInv x i0 ⊥ (d2.set rI (i0 + 1)))) := by
  let Inv (i : ℕ) (d : Data 20) : Prop :=
    i ≤ i0 ∧ AffineBase x d ∧ d.regs rI = i ∧ d.regs rSize = 0 ∧
      d.mem = (Data.init (encodeMCSPWords x) : Data 20).mem
  let Found (k : ℕ) (y : Data 20) : Prop :=
    k = i0 ∧ i0 < 2 ^ x.arity ∧ AffineBase x y ∧ y.regs rSize = 1 ∧ y.regs rOk = 1 ∧
      y.regs rDst = i0 + 1 ∧ CosetInv x i0 ⊥ (y.set rI (i0 + 1))
  obtain ⟨d2, t, he, hpost⟩ := loop_count_or_break (w := w) (body := findFirstBody)
    (index := rI) (limit := rTwoN) (N := 2 ^ x.arity) (Tstep := 4) (Tbreak := 13) Inv Found
    (fun _ _ h => h.2.2.1) (fun _ _ h => h.2.1.twoN)
    (fun i d hi_lt ⟨hi_le, hb, hdI, hdSz, hdMem⟩ => by
      have htab : d.mem (3 + i) = (x.table ⟨i, hi_lt⟩).toNat := hdMem ▸ init_mem_table x hi_lt
      by_cases hi_eq : i = i0
      · subst hi_eq
        have htr := hi0_at hi_lt
        have htab1 : d.mem (3 + i) = 1 := by rw [htab, htr]; rfl
        right
        wram_exec [findFirstBody, affine_addr_fits hw, hb.three, hb.zero, hb.one, hb.cosetB,
          hb.markB, hb.twoN, hdI, htab1]
        refine ⟨⟨rfl, hi_lt,
          by repeat (first | exact hb | apply MCSPBase.wr | apply MCSPBase.st _ (by decide)),
          by wram_simp, by wram_simp, by wram_simp,
          cosetInv_singleton x hi_lt htr hi0_before
            (by repeat (first | exact hb | apply MCSPBase.wr | apply MCSPBase.st _ (by decide)))
            (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
            (by simp only [Data.set_mem, Data.write_mem, hdMem])⟩,
          by simp only [Cond.holds_lt]; wram_simp [hb.twoN]⟩
      · have htab0 : d.mem (3 + i) = 0 := by rw [htab, hi0_before i (by omega) hi_lt]; rfl
        left
        wram_exec [findFirstBody, affine_addr_fits hw, hb.three, hb.zero, hb.one, hdI, htab0]
        exact ⟨by omega, by repeat (first | exact hb | apply MCSPBase.st _ (by decide)),
          by wram_simp, by wram_simp [hdSz], by simp only [Data.set_mem, hdMem]⟩)
    (Nat.zero_le _) ⟨Nat.zero_le i0, hb1, hd1I, hd1Sz, hd1Mem⟩
  rcases hpost with ⟨⟨hge, hb, _, hSz, _⟩, ht⟩ |
    ⟨k, _, _, ⟨rfl, hi0_lt, hb, hSz, hOk, hDst, hCos⟩, ht⟩
  · exact ⟨d2, he.mono (by omega), Or.inl ⟨hb, hSz, by omega⟩⟩
  · exact ⟨d2, he.mono (by omega), Or.inr ⟨hb, hi0_lt, hSz, hOk, hDst, hCos⟩⟩

/-- Complete execution proof for `affineSubspaceCosetCode` (`≤ 36 * 2 ^ n + 63`). -/
private theorem exec_mainCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w mainCode (.init (encodeMCSPWords x)) y (36 * 2 ^ x.arity + 63) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ AffineSubspaceMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  obtain ⟨d1, he_setup, hb1, hd1I, hd1Sz, hd1Mem⟩ := exec_setupCode x hw
  obtain ⟨i0, hi0_le, hi0_before, hi0_at⟩ := exists_first_true_index x
  obtain ⟨d2, he_find, hfind⟩ :=
    exec_findFirstLoop x hw hi0_le hi0_before hi0_at hb1 hd1I hd1Sz hd1Mem
  rcases hfind with ⟨hb2, hd2Sz, hi0_eq⟩ | ⟨hb2, hi0_lt, hd2Sz, hd2Ok, hd2Dst, hInv3⟩
  · -- Empty truth table: reject immediately.
    have hnot_aff : x ∉ AffineSubspaceMCSP :=
      not_mem_affineSubspaceMCSP_of_empty x fun j hj => hi0_before j (by omega) hj
    have hc_sz : Cond.Holds (.eq rSize rZero) d2 := by simp only [Cond.holds_eq, hd2Sz, hb2.zero]
    exact ⟨d2.set rOut 0, (he_setup.seq (he_find.seq (ExecWithin.branch_pos hc_sz
        (by wram_exec [hb2.zero] : ExecWithin (B := .standard) w (.op (.copy rOut rZero)) d2
          (d2.set rOut 0) 1)))).mono (by omega), by wram_simp, by wram_simp [hnot_aff]⟩
  · -- Phase 2: scan the remaining truth table via `scanBody`, then check codimension.
    let d3 := d2.set rI (i0 + 1)
    have hscan_loop : ∃ (st' : Submodule Bool (BitString x.arity) × ℕ) (d4 : Data 20),
        ExecWithin w (.loop (.lt rI rTwoN) scanBody) d3 d4 (scanPot x.arity ⊥ d3 + 2) ∧
        (CosetInv x i0 st'.1 d4 ∧ scanPot x.arity st'.1 d4 = st'.2) ∧
        ¬Cond.Holds (.lt rI rTwoN) d4 := by
      apply ExecWithin.loop_potential_state (s := (⊥, scanPot x.arity ⊥ d3)) (x := d3)
        (fun st d => CosetInv x i0 st.1 d ∧ scanPot x.arity st.1 d = st.2) Prod.snd
      · intro ⟨V, p⟩ d ⟨hInv, hp⟩ hcond
        dsimp only at hp; subst hp
        by_cases hok : d.regs rOk = 1
        · obtain ⟨V', y, t, he, hInv', hpay⟩ := exec_scanBody x hw hInv hcond hok
          exact ⟨(V', scanPot x.arity V' y), y, t, he, ⟨hInv', rfl⟩, hpay⟩
        · have hok_le := hInv.rOk_le
          have hI_eq : d.regs rI = N := hInv.ok0_exit (by omega)
          simp only [Cond.holds_lt, hI_eq, hInv.base.twoN] at hcond
          exact False.elim (Nat.lt_irrefl N hcond)
      · exact ⟨hInv3, rfl⟩
    obtain ⟨⟨Vfin, _⟩, d4, he_scan, ⟨hInv4, _⟩, hexit_scan⟩ := hscan_loop
    have hpot3 : scanPot x.arity ⊥ d3 = 10 * (N - (i0 + 1)) + 24 * (N - 1) := by
      simp only [scanPot, d3, finrank_bot, pow_zero, N]
      wram_simp [hd2Ok]
    have hn_leN : x.arity ≤ N := Nat.lt_two_pow_self.le
    have hok4_le := hInv4.rOk_le
    have hcar : d4.regs rOk = 1 → (x ∈ AffineSubspaceMCSP ↔
        x.arity - Module.finrank Bool Vfin ≤ x.threshold) := fun hok4' => by
      have hd4I_eq : d4.regs rI = N := by
        have := hInv4.rI_le
        simp only [Cond.holds_lt, hInv4.base.twoN] at hexit_scan
        omega
      refine affineSubspace_carrier_iff x (decodeBit x.arity i0) Vfin fun a => ?_
      set u := (BitString.equivFin x.arity a : ℕ)
      have hu_lt : u < N := (BitString.equivFin x.arity a).isLt
      rw [← decodeBit_equivFin a, function_decodeBit x hu_lt]
      refine ⟨fun ht => hInv4.ok_covered hok4' u (by omega) hu_lt ht, fun hmem => ?_⟩
      obtain ⟨k, hk, hkeq⟩ := coset_surj_of_inv hInv4 hok4' u hu_lt hmem
      have htrue := hInv4.ok_coset_true hok4' k hk
      rwa [hkeq, function_decodeBit x hu_lt] at htrue
    have hbranch : ∃ y, ExecWithin w (ram[
        rI ← rDst;
        while rI < rTwoN do [ ⟪scanBody⟫ ];
        if rOk = rZero then [ rOut ← rZero ] else [
          rTmp1 ← rN - rDim;
          ⟪thresholdDecisionCode rOut rZero rOne rThr rTmp1⟫
        ] ]) d2 y (1 + (scanPot x.arity ⊥ d3 + 2) + 8) ∧
        y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ AffineSubspaceMCSP) := by
      refine (WP.seq ?_).exists_execWithin
      wram_exec [hd2Dst]
      wram_call he_scan
      wram_exec [affine_addr_fits hw, hInv4.base.zero, hInv4.base.n, hInv4.rDim_eq]
      · exact ⟨by wram_simp, by wram_simp [hInv4.not_aff ‹_›]⟩
      · wram_call (exec_thresholdDecisionCode (w := w) (rOut := outReg)
          (thr := x.threshold) (val := x.arity - Module.finrank Bool Vfin)
          (by wram_simp [hInv4.base.zero]) (by wram_simp [hInv4.base.one])
          (by wram_simp [hInv4.base.thr]) (by wram_simp)) with y ⟨hle, hiff⟩
        exact ⟨by omega, hle, hiff.trans (hcar (by omega)).symm⟩
    obtain ⟨y, he_br, hy_le, hy_iff⟩ := hbranch
    have hc_sz : ¬Cond.Holds (.eq rSize rZero) d2 := by
      rw [Cond.holds_eq, hd2Sz, hb2.zero]
      exact one_ne_zero
    exact ⟨y, (he_setup.seq (he_find.seq
      (ExecWithin.branch_neg (pos := .op (.copy rOut rZero)) hc_sz he_br))).mono (by omega),
      hy_le, hy_iff⟩

end AffineReg

/-- Structured Word-RAM coset-doubling decider for `AffineSubspaceMCSP`. -/
def affineSubspaceCosetCode : Code .standard 20 := AffineReg.mainCode

/-- Structured execution bound for `affineSubspaceCosetCode` (`≤ 36 * 2 ^ n + 63`). -/
theorem affineSubspaceCosetCode_exec (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    affineSubspaceCosetCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ AffineSubspaceMCSP) (36 * 2 ^ x.arity + 63) :=
  AffineReg.exec_mainCode x hw

end Cslib.MCSP
