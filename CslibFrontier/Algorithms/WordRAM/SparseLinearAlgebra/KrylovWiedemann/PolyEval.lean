/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Subroutines
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.BerlekampMassey

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.Ring

/-!
# Polynomial Subroutines, Bank Embeddings, and Reversed Horner Evaluation

Internal Word-RAM polynomial machinery shared by `ProjectedStep` and `AdaptiveSolver`:

* `revCopyCode`: reverses a degree-`d` polynomial array in place into a destination buffer.
* `polyMulCode`: multiplies a monic degree-`dF` polynomial `F` by `revPoly r C` in `O(r dF)` steps.
* `embed11` and `call*`: compact `Fin k → Fin 32` callee-bank embeddings at register offset `11`
  preserving caller registers `0..10`.
* `hornerRevCode`: evaluates `(aeval A (revPoly K C)) *ᵥ v₀` in `K` sparse matrix-vector products
  with an output buffer and a temporary buffer of `n` cells each.
* `scaleByNegInvCode`: scales an in-memory solution candidate by `(-c0)⁻¹ mod p`.

Imported privately by `ProjectedStep` and `AdaptiveSolver` so none of these internal declarations
enter `KrylovWiedemann`'s public API.

## Implementation notes

* All `Code` definitions and register embeddings (`embedPM`, `embed11`) are marked `@[expose]` so
  `decide +kernel` in `ProjectedStep` and `AdaptiveSolver` can verify `¬ReadsWidth` and
  `IsRandFree`.
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

open Cslib.WordRAM Matrix Polynomial
open Cslib.LinearRecurringSeq (revPoly revPoly_coeff revPoly_monic revPoly_succ)
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra

/-! ## 1. Reversed polynomial copy (`revCopyCode`) -/

/-- Word-RAM subroutine copying `src[0..d]` in reverse order into `dst[0..d]`. -/
@[expose]
def revCopyCode : Code .standard 7 :=
  let rD : Fin 7 := 0
  let rSrc : Fin 7 := 1
  let rDst : Fin 7 := 2
  let rJ : Fin 7 := 3
  let rLim : Fin 7 := 4
  let rAddr : Fin 7 := 5
  let rOne : Fin 7 := 6
  ram[
    rOne ← #1; rJ ← #0; rLim ← rD + rOne;
    while rJ < rLim do [
      rAddr ← rD - rJ; rAddr ← rSrc + rAddr; rAddr ← *rAddr;
      *rDst ← rAddr; rDst ← rDst + rOne; rJ ← rJ + rOne
    ]
  ]

/-- Execution specification for `revCopyCode`: writes the coefficients of `revPoly d f` to
`[dstBase, dstBase + d]`. -/
theorem revCopyCode_exec {w p d srcBase dstBase : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)}
    (hs : Fits w (srcBase + d + 1)) (hd : Fits w (dstBase + d + 1))
    (hdisj : dstBase + d + 1 ≤ srcBase ∨ srcBase + d + 1 ≤ dstBase)
    {x : Data 7} (hf : HoldsPoly srcBase d p x.mem f)
    (r0 : x.regs 0 = d) (r1 : x.regs 1 = srcBase) (r2 : x.regs 2 = dstBase) :
    ∃ y, ExecWithin w revCopyCode x y (8 * d + 13) ∧
      (∀ j ≤ d, y.mem (dstBase + j) = ((revPoly d f).coeff j).val) ∧
      Modifies (Block.mk dstBase (d + 1)).footprint x.mem y.mem := by
  have hf1 : Fits w 1 := hs.of_le (by omega)
  wram_exec * [revCopyCode]
  let P (j : ℕ) (z : Data 7) : Prop :=
    z.regs 2 = dstBase + j ∧
    (∀ k < j, z.mem (dstBase + k) = (f.coeff (d - k)).val) ∧
    Modifies (Block.mk dstBase (d + 1)).footprint x.mem z.mem
  wram_loop_count P limit (d + 1) cost 6 [r2]
  · exact Modifies.refl _ _
  · intro j hj_lt r m hj ⟨hz2, hcop, hzm⟩
    have hs_val : m (srcBase + (d - j)) = (f.coeff (d - j)).val := by
      rw [hzm _ (Block.notMem_footprint (by omega))]
      exact hf.coeff_mem (d - j) (by omega)
    wram_exec * [hj, hz2, hs_val]
    wram_simp * [hj, hz2]
    have hw : Modifies (Block.mk dstBase (d + 1)).footprint m
        (Function.update m (dstBase + j) (f.coeff (d - j)).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨by omega, fun k hk => ?_, Modifies.trans_self hzm hw⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hkj : k = j
    · subst hkj
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hcop k (by omega)
  · rintro r m - ⟨-, hcop, hym⟩
    refine ⟨by omega, fun j hj => ?_, hym⟩
    rw [hcop j (by omega), revPoly_coeff]
    simp [hj]

/-! ## 2. Monic polynomial multiplication `F ← F * revPoly r C` -/

/-- Inner coefficient-accumulation loop of `polyMulCode`. -/
@[expose]
def polyMulInnerBody : Code .standard 15 :=
  let rP : Fin 15 := 0
  let rOne : Fin 15 := 6
  let rCVal : Fin 15 := 8
  let rFPtr : Fin 15 := 9
  let rTPtr : Fin 15 := 10
  let rT1 : Fin 15 := 12
  let rT2 : Fin 15 := 13
  ram[
    rT1 ← *rFPtr; rT1 ← rT1 * rCVal; rT2 ← *rTPtr; rT2 ← rT2 + rT1; rT2 ← rT2 % rP; *rTPtr ← rT2;
    rFPtr ← rFPtr + rOne; rTPtr ← rTPtr + rOne
  ]

/-- Outer per-coefficient loop of `polyMulCode`. -/
@[expose]
def polyMulOuterBody : Code .standard 15 :=
  let rR : Fin 15 := 2
  let rFBase : Fin 15 := 3
  let rCBase : Fin 15 := 4
  let rTBase : Fin 15 := 5
  let rOne : Fin 15 := 6
  let rJ : Fin 15 := 7
  let rCVal : Fin 15 := 8
  let rFPtr : Fin 15 := 9
  let rTPtr : Fin 15 := 10
  let rFEnd : Fin 15 := 11
  let rAddr : Fin 15 := 14
  ram[
    rAddr ← rR - rJ; rAddr ← rCBase + rAddr; rCVal ← *rAddr; rFPtr ← rFBase; rTPtr ← rTBase + rJ;
    while rFPtr < rFEnd do [ ⟪polyMulInnerBody⟫ ];
    rJ ← rJ + rOne
  ]

/-- Register embedding of small subroutines (`k ≤ 6`) at offset `9` inside `polyMulCode`. -/
@[expose]
def embedPM {k : ℕ} (hk : k ≤ 6) : Fin k → Fin 15 := fun i => ⟨9 + i.val, by omega⟩

private theorem cPM {k : ℕ} {hk : k ≤ 6} {x : Data 15} {j : Fin k} {v : ℕ} (i : Fin 15)
    (h : x.regs i = v) (hij : embedPM hk j = i := by decide) :
    (x.comap (embedPM hk)).regs j = v := by
  simpa only [Data.comap, Function.comp_apply, hij] using h

private theorem callPM {k w t : ℕ} (hk : k ≤ 6) {c : Code .standard k} {x : Data 15}
    {Q : Data k → Prop} (h : ∃ y, ExecWithin w c (x.comap (embedPM hk)) y t ∧ Q y) :
    ∃ y, ExecWithin w (c.rename (embedPM hk)) x y t ∧ Q (y.comap (embedPM hk)) ∧
      (∀ i : Fin 15, i.val < 9 → y.regs i = x.regs i) := by
  have hinj : (embedPM hk).Injective := fun i j hij =>
    Fin.ext (by have := congr_arg Fin.val hij; dsimp [embedPM] at this; omega)
  obtain ⟨y, he, hQ, hfr⟩ := ExecWithin.rename_post hinj h
  exact ⟨y, he, hQ, fun i hi => hfr i fun j hj => by
    have := congr_arg Fin.val hj
    dsimp [embedPM] at this
    omega⟩

/-- Word-RAM subroutine multiplying `F` in place by `revPoly r C` modulo `p` using scratch buffer
`tBase`. -/
@[expose]
def polyMulCode : Code .standard 15 :=
  let rDF : Fin 15 := 1
  let rR : Fin 15 := 2
  let rFBase : Fin 15 := 3
  let rTBase : Fin 15 := 5
  let rOne : Fin 15 := 6
  let rJ : Fin 15 := 7
  let rS0 : Fin 15 := 9
  let rS1 : Fin 15 := 10
  let rS2 : Fin 15 := 11
  ram[
    rOne ← #1; rS0 ← rR; rS1 ← rTBase; ⟪vecZeroCode.rename (embedPM (by decide))⟫;
    rS0 ← rDF + rOne; rS1 ← rFBase; rS2 ← rTBase + rR; ⟪vecCopyCode.rename (embedPM (by decide))⟫;
    rJ ← #0; rS2 ← rFBase + rDF; rS2 ← rS2 + rOne;
    while rJ < rR do [ ⟪polyMulOuterBody⟫ ];
    rS0 ← rDF + rR; rS0 ← rS0 + rOne; rS1 ← rTBase; rS2 ← rFBase;
    ⟪vecCopyCode.rename (embedPM (by decide))⟫
  ]

private theorem polyMulOuterBody_exec {w p dF r j fBase cBase tBase : ℕ} [Fact p.Prime]
    {F C G : Polynomial (ZMod p)} (hj_lt : j < r) (hmod : Fits w (p * p + p + 4))
    (hf_fit : Fits w (fBase + dF + r + 1)) (hc_fit : Fits w (cBase + r + 1))
    (ht_fit : Fits w (tBase + dF + r + 1))
    (hdisj_ft : tBase + dF + r + 1 ≤ fBase ∨ fBase + dF + r + 1 ≤ tBase)
    (hdisj_ct : tBase + dF + r + 1 ≤ cBase ∨ cBase + r + 1 ≤ tBase)
    {z : Data 15} (hF : HoldsPoly fBase dF p z.mem F) (hC : HoldsPoly cBase r p z.mem C)
    (hG : ∀ k ≤ dF + r, z.mem (tBase + k) = (G.coeff k).val)
    (hz0 : z.regs 0 = p) (hz1 : z.regs 1 = dF) (hz2 : z.regs 2 = r)
    (hz3 : z.regs 3 = fBase) (hz4 : z.regs 4 = cBase) (hz5 : z.regs 5 = tBase)
    (hz6 : z.regs 6 = 1) (hz7 : z.regs 7 = j) (hz11 : z.regs 11 = fBase + dF + 1) :
    ∃ z', ExecWithin w polyMulOuterBody z z' (10 * (dF + 1) + 8) ∧
      z'.regs 0 = p ∧ z'.regs 1 = dF ∧ z'.regs 2 = r ∧ z'.regs 3 = fBase ∧
      z'.regs 4 = cBase ∧ z'.regs 5 = tBase ∧ z'.regs 6 = 1 ∧ z'.regs 7 = j + 1 ∧
      z'.regs 11 = fBase + dF + 1 ∧
      (∀ k ≤ dF + r, z'.mem (tBase + k) =
        ((G + Polynomial.C (C.coeff (r - j)) * X ^ j * F).coeff k).val) ∧
      Modifies (Block.mk tBase (dF + r + 1)).footprint z.mem z'.mem := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hc_val : z.mem (cBase + (r - j)) = (C.coeff (r - j)).val := hC.coeff_mem (r - j) (by omega)
  wram_exec [polyMulOuterBody, hz2, hz3, hz4, hz5, hz7, hc_val]
  let Pin (pos : ℕ) (u : Data 15) : Prop :=
    fBase ≤ pos ∧ u.regs 10 = tBase + j + (pos - fBase) ∧
    (∀ k ≤ dF + r, u.mem (tBase + k) =
      (G.coeff k +
        if j ≤ k ∧ k - j < pos - fBase then C.coeff (r - j) * F.coeff (k - j) else 0).val) ∧
    Modifies (Block.mk tBase (dF + r + 1)).footprint z.mem u.mem
  wram_loop_count Pin limit (fBase + dF + 1) cost 8 [hz11]
  · exact ⟨le_rfl, fun k hk => by simpa using hG k hk, Modifies.refl _ _⟩
  · intro pos hult vr m hpos ⟨hlo, hu10, hupoly, hum⟩
    set i := pos - fBase
    have hi_le : i ≤ dF := by omega
    have hf_not : pos ∉ (Block.mk tBase (dF + r + 1)).footprint :=
      Block.notMem_footprint (by omega)
    have hpos_eq : pos = fBase + i := by omega
    have hf_val : m pos = (F.coeff i).val := by
      rw [hum _ hf_not, hpos_eq, hF.coeff_mem i hi_le]
    have ht_val : m (tBase + j + i) = (G.coeff (j + i)).val := by
      have h1 := hupoly (j + i) (by omega)
      have hnot : ¬ (j ≤ j + i ∧ j + i - j < i) := by omega
      rw [Nat.add_assoc]
      simpa only [hnot, ↓reduceIte, add_zero] using h1
    have hfi_lt : (F.coeff i).val < p := ZMod.val_lt _
    have hcj_lt : (C.coeff (r - j)).val < p := ZMod.val_lt _
    have hti_lt : (G.coeff (j + i)).val < p := ZMod.val_lt _
    wram_exec [polyMulInnerBody, hz0, hz6, hpos, hu10, hf_val, ht_val]
    wram_simp [hpos]
    refine ⟨by omega, by omega, fun k hk => ?_,
      Modifies.trans_self hum (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hkji : k = j + i
    · subst hkji
      have haddr : tBase + (j + i) = tBase + j + i := by omega
      rw [haddr, Function.update_self, Nat.mul_comm (F.coeff i).val (C.coeff (r - j)).val,
        zmod_val_add_mul]
      simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and,
        show i < pos + 1 - fBase by omega, ↓reduceIte]
    · rw [Function.update_of_ne (by omega)]
      simpa only [show (j ≤ k ∧ k - j < pos + 1 - fBase) ↔ (j ≤ k ∧ k - j < i) by omega]
        using hupoly k hk
  · rintro vr m - ⟨-, -, hupoly, hum⟩
    wram_exec [hz6, hz7]
    wram_simp [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz11]
    refine ⟨fun k hk => ?_, hum⟩
    have hu_k := hupoly k hk
    have hlen : fBase + dF + 1 - fBase = dF + 1 := by omega
    rw [hlen] at hu_k
    rw [hu_k]
    congr 1
    simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    congr 1
    by_cases hjk : j ≤ k
    · by_cases hkd : k - j < dF + 1
      · simp [hjk, hkd]
      · simp only [hjk, hkd, and_false, ↓reduceIte]
        have hF0 : F.coeff (k - j) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.natDegree_le; omega)
        rw [hF0, mul_zero]
    · simp [hjk]

/-- Execution specification for `polyMulCode`: updates `fBase` to hold `F * revPoly r C`. -/
theorem polyMulCode_exec {w p dF r fBase cBase tBase : ℕ} [Fact p.Prime]
    {F C : Polynomial (ZMod p)} (hmod : Fits w (p * p + p + 4))
    (hf_fit : Fits w (fBase + dF + r + 1)) (hc_fit : Fits w (cBase + r + 1))
    (ht_fit : Fits w (tBase + dF + r + 1))
    (hdisj_ft : tBase + dF + r + 1 ≤ fBase ∨ fBase + dF + r + 1 ≤ tBase)
    (hdisj_ct : tBase + dF + r + 1 ≤ cBase ∨ cBase + r + 1 ≤ tBase)
    (hdisj_fc : fBase + dF + r + 1 ≤ cBase ∨ cBase + r + 1 ≤ fBase)
    {x : Data 15} (hF : HoldsPoly fBase dF p x.mem F) (hC : HoldsPoly cBase r p x.mem C)
    (hC0 : C.coeff 0 = 1) (hp : x.regs 0 = p) (hdF : x.regs 1 = dF) (hr : x.regs 2 = r)
    (hf_reg : x.regs 3 = fBase) (hc_reg : x.regs 4 = cBase) (ht_reg : x.regs 5 = tBase) :
    ∃ y, ExecWithin w polyMulCode x y
        (10 * r * (dF + 1) + 12 * (dF + 1) + 20 * r + 28) ∧
      HoldsPoly fBase (dF + r) p y.mem (F * revPoly r C) ∧
      Modifies ((Block.mk fBase (dF + r + 1)).footprint ∪
        (Block.mk tBase (dF + r + 1)).footprint) x.mem y.mem := by
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  have hfit_tr : Fits w (tBase + r) := ht_fit.of_le (by omega)
  have hdeg_prod : (F * revPoly r C).natDegree ≤ dF + r :=
    Polynomial.natDegree_mul_le.trans <| by
      rw [(revPoly_monic (L := r) hC0).2]
      exact Nat.add_le_add_right hF.natDegree_le r
  let targetPoly (j : ℕ) : Polynomial (ZMod p) :=
    F * X ^ r + ∑ k ∈ Finset.range j, Polynomial.C (C.coeff (r - k)) * X ^ k * F
  have htarget_full : targetPoly r = F * revPoly r C := by
    dsimp only [targetPoly, revPoly]
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm (F * _)]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        ring
    · rw [Nat.sub_self, hC0, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  have htarget_succ : ∀ j, targetPoly (j + 1) =
      targetPoly j + Polynomial.C (C.coeff (r - j)) * X ^ j * F := fun j => by
    dsimp only [targetPoly]
    rw [Finset.sum_range_succ, add_assoc]
  -- Phase 1: initialize `tBase` to `F * X ^ r`.
  wram_exec * [polyMulCode]
  wram_call (callPM (by decide : 5 ≤ 6) (vecZeroCode_exec hfit_1 hfit_tr _
    (cPM 9 (by wram_simp)) (cPM 10 (by wram_simp)))) with z1 ⟨⟨hzero, hz1m⟩, hfr1⟩
  wram_simp at hzero hz1m
  wram_exec *
  wram_call (callPM (by decide : 6 ≤ 6) (vecCopyCode_exec (len := dF + 1)
    (srcBase := fBase) (dstBase := tBase + r) hfit_1 (hf_fit.of_le (by omega))
    (ht_fit.of_le (by omega)) (by omega) _
    (cPM 9 (by wram_simp)) (cPM 10 (by wram_simp)) (cPM 11 (by wram_simp))))
    with z2 ⟨⟨hcop, hz2m⟩, hfr2⟩
  wram_simp at hcop hz2m
  have hz12m : Modifies (Block.mk tBase (dF + r + 1)).footprint x.mem z2.mem :=
    Modifies.trans_self (Modifies.mono (Block.footprint_subset le_rfl (by omega)) hz1m)
      (Modifies.mono (Block.footprint_subset (by omega) (by omega)) hz2m)
  -- Phase 2: accumulate the remaining `r` shifted terms `C_{r - j} * X ^ j * F` into `tBase`.
  wram_exec *
  let P3 (j : ℕ) (z : Data 15) : Prop :=
    (∀ k ≤ dF + r, z.mem (tBase + k) = ((targetPoly j).coeff k).val) ∧
    Modifies (Block.mk tBase (dF + r + 1)).footprint x.mem z.mem
  wram_loop_count P3 limit r cost (10 * (dF + 1) + 8)
  · refine ⟨fun k hk => ?_, hz12m⟩
    dsimp only [targetPoly]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Polynomial.coeff_mul_X_pow']
    by_cases hkr : r ≤ k
    · simp only [hkr, ↓reduceIte]
      have hc := hcop (k - r) (by omega)
      have haddr : tBase + r + (k - r) = tBase + k := by omega
      rw [haddr] at hc
      rw [hc, hz1m _ (Block.notMem_footprint (by omega)), hF.coeff_mem (k - r) (by omega)]
    · simp only [hkr, ↓reduceIte, ZMod.val_zero]
      rw [hz2m _ (Block.notMem_footprint (by omega)), hzero k (by omega)]
  · intro j hj_lt v m hj ⟨hpoly, hzm⟩
    have hFz := holdsPoly_frame hF (hdisj_ft.elim (fun h => Block.disj_left (by omega))
      (fun h => Block.disj_right (by omega))) hzm
    have hCz := holdsPoly_frame hC (hdisj_ct.elim (fun h => Block.disj_left (by omega))
      (fun h => Block.disj_right (by omega))) hzm
    wram_call (polyMulOuterBody_exec (dF := dF) hj_lt)
      [hmod, hf_fit, hc_fit, ht_fit, hdisj_ft, hdisj_ct, hFz, hCz, hpoly,
        hp, hdF, hr, hf_reg, hc_reg, ht_reg, hj]
      with z' ⟨-, -, -, -, -, -, -, hr7, -, hpoly', hzm'⟩
    · wram_simp at hzm'
      exact ⟨le_rfl, hr7, fun k hk => by rw [hpoly' k hk, ← htarget_succ],
        Modifies.trans_self hzm hzm'⟩
    · simpa only [Data.havoc_mem] using hpoly
  -- Phase 3: copy the completed product from `tBase` back to `fBase`.
  · rintro v m - ⟨hpoly3, hz3m⟩
    wram_exec *
    wram_call (callPM (by decide : 6 ≤ 6) (vecCopyCode_exec (len := dF + r + 1)
      (srcBase := tBase) (dstBase := fBase) hfit_1 (ht_fit.of_le (by omega))
      (hf_fit.of_le (by omega)) (by omega) _
      (cPM 9 (by wram_simp)) (cPM 10 (by wram_simp)) (cPM 11 (by wram_simp))))
      with z4 ⟨⟨hdone, hz4m⟩, -⟩
    wram_simp at hdone hz4m
    refine ⟨?_, ⟨hdeg_prod, fun k hk => by
        rw [hdone k (by omega), hpoly3 k hk, htarget_full]⟩,
      Modifies.trans_self (Modifies.mono Finset.subset_union_right hz3m)
        (Modifies.mono Finset.subset_union_left hz4m)⟩
    have h1' : r * (10 * (dF + 1) + 8 + 2) = 10 * r * (dF + 1) + 10 * r := by ring
    omega

/-! ## 3. Callee bank embeddings (`Fin k → Fin 32` at offset `11`) and call wrappers -/

/-- Register embedding shifting callee bank `Fin k` (`k ≤ 21`) to registers `11 .. 11 + k - 1` in
`Fin 32`, preserving caller registers `0..10`. -/
@[expose]
def embed11 {k : ℕ} (hk : k ≤ 21) : Fin k → Fin 32 :=
  fun i => ⟨11 + i.val, by omega⟩

private theorem embed11_injective {k : ℕ} (hk : k ≤ 21) : (embed11 hk).Injective := by
  intro i j h
  have hv : 11 + i.val = 11 + j.val := by simpa [embed11] using congr_arg Fin.val h
  exact Fin.ext (by omega)

private theorem embed11_ne_low {k : ℕ} (hk : k ≤ 21) {i : Fin 32} (hi : i.val < 11) (j : Fin k) :
    embed11 hk j ≠ i := by
  intro h
  have hv : 11 + j.val = i.val := by simpa [embed11] using congr_arg Fin.val h
  omega

/-- Transfers a register equation on `x : Data 32` across `comap (embed11 hk)`. -/
theorem c11 {k : ℕ} {hk : k ≤ 21} {x : Data 32} {j : Fin k} {v : ℕ} (i : Fin 32)
    (h : x.regs i = v) (hij : embed11 hk j = i := by decide) :
    (x.comap (embed11 hk)).regs j = v := by
  simpa only [Data.comap, Function.comp_apply, hij] using h

/-- Lifts a subroutine execution spec from `Data k` to `Data 32` via `embed11`, preserving caller
registers `0..10`. -/
theorem call11 {k w t : ℕ} (hk : k ≤ 21) {c : Code .standard k} {x : Data 32}
    {Q : Data k → Prop} (h : ∃ y, ExecWithin w c (x.comap (embed11 hk)) y t ∧ Q y) :
    ∃ y, ExecWithin w (c.rename (embed11 hk)) x y t ∧ Q (y.comap (embed11 hk)) ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, hQ, hfr⟩ := ExecWithin.rename_post (embed11_injective hk) h
  exact ⟨y, he, hQ, fun i hi => hfr i (embed11_ne_low hk hi)⟩

/-- Bank-11 call wrapper for `spmvCode`. -/
theorem callSpmv {w inBase outBase : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {v : Fin S.dim → ZMod S.modulus} (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hin : Fits w (inBase + S.dim)) (hout : Fits w (outBase + S.dim))
    (hcsr_d : CSR.dbase S.dim S.rows ≤ outBase)
    (hio : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    {x : Data 32} (hcsr : HoldsCSR S x.mem) (hv : HoldsVec inBase S.dim S.modulus x.mem v)
    (r11 : x.regs 11 = S.dim) (r12 : x.regs 12 = S.modulus)
    (r13 : x.regs 13 = inBase) (r14 : x.regs 14 = outBase) :
    ∃ y, ExecWithin w (spmvCode.rename (embed11 (by decide))) x y
        (13 * CSR.m S.dim S.rows + 10 * S.dim + 9) ∧
      HoldsVec outBase S.dim S.modulus y.mem (S.toMatrix *ᵥ v) ∧
      Modifies (Block.mk outBase S.dim).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hv', hm', -, -, -, -⟩, hfr⟩ := call11 (by decide : 14 ≤ 21)
    (spmvCode_exec S hmod hin hout hcsr_d hio (x.comap _) r11 r12 r13 r14 hcsr hv)
  exact ⟨y, he, hv', hm', hfr⟩

/-- Bank-11 call wrapper for `vecCopyCode`. -/
theorem callVecCopy {w len srcBase dstBase : ℕ}
    (hf1 : Fits w 1) (hs : Fits w (srcBase + len)) (hd : Fits w (dstBase + len))
    (hdisj : dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    {x : Data 32} (r11 : x.regs 11 = len) (r12 : x.regs 12 = srcBase) (r13 : x.regs 13 = dstBase) :
    ∃ y, ExecWithin w (vecCopyCode.rename (embed11 (by decide))) x y (6 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = x.mem (srcBase + i)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hc, hm⟩, hfr⟩ := call11 (by decide : 6 ≤ 21)
    (vecCopyCode_exec hf1 hs hd hdisj (x.comap _) r11 r12 r13)
  exact ⟨y, he, hc, hm, hfr⟩

/-- Bank-11 call wrapper for `findNonzeroCode`. -/
theorem callFindNonzero {w n aBase : ℕ} (hf1 : Fits w 1) (ha : Fits w (aBase + n))
    {x : Data 32} (r11 : x.regs 11 = n) (r12 : x.regs 12 = aBase) :
    ∃ y, ExecWithin w (findNonzeroCode.rename (embed11 (by decide))) x y (7 * n + 6) ∧
      y.regs 13 ≤ n ∧ (∀ j < y.regs 13, x.mem (aBase + j) = 0) ∧
      (y.regs 13 < n → x.mem (aBase + y.regs 13) ≠ 0) ∧
      y.mem = x.mem ∧ (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hl, hz, hnz, hm⟩, hfr⟩ := call11 (by decide : 8 ≤ 21)
    (findNonzeroCode_exec hf1 ha (x.comap _) r11 r12)
  exact ⟨y, he, hl, hz, hnz, hm, hfr⟩

/-- Bank-11 call wrapper for `dotProdCode`. -/
theorem callDotProd {w n p uBase vBase : ℕ} [Fact p.Prime] {u v : Fin n → ZMod p}
    (hmod : Fits w (p * p + p + 4)) (hu_fit : Fits w (uBase + n)) (hv_fit : Fits w (vBase + n))
    {x : Data 32} (hu : HoldsVec uBase n p x.mem u) (hv : HoldsVec vBase n p x.mem v)
    (r11 : x.regs 11 = n) (r12 : x.regs 12 = p)
    (r13 : x.regs 13 = uBase) (r14 : x.regs 14 = vBase) :
    ∃ y, ExecWithin w (dotProdCode.rename (embed11 (by decide))) x y (9 * n + 5) ∧
      y.regs 15 = (u ⬝ᵥ v).val ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hd, hm⟩, hfr⟩ := call11 (by decide : 9 ≤ 21)
    (dotProdCode_exec hmod hu_fit hv_fit (x.comap _) r11 r12 r13 r14 hu hv)
  exact ⟨y, he, hd, hm, hfr⟩

/-- Bank-11 call wrapper for `vecZeroCode`. -/
theorem callVecZero {w len dstBase : ℕ} (hf1 : Fits w 1) (hd : Fits w (dstBase + len))
    {x : Data 32} (r11 : x.regs 11 = len) (r12 : x.regs 12 = dstBase) :
    ∃ y, ExecWithin w (vecZeroCode.rename (embed11 (by decide))) x y (4 * len + 5) ∧
      (∀ i < len, y.mem (dstBase + i) = 0) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hz, hm⟩, hfr⟩ := call11 (by decide : 5 ≤ 21)
    (vecZeroCode_exec hf1 hd (x.comap _) r11 r12)
  exact ⟨y, he, hz, hm, hfr⟩

/-- Bank-11 call wrapper for `vecEqCode`. -/
theorem callVecEq {w n aBase bBase : ℕ} (hf1 : Fits w 1)
    (ha : Fits w (aBase + n)) (hb : Fits w (bBase + n)) {x : Data 32}
    (r11 : x.regs 11 = n) (r12 : x.regs 12 = aBase) (r13 : x.regs 13 = bBase) :
    ∃ y, ExecWithin w (vecEqCode.rename (embed11 (by decide))) x y (9 * n + 5) ∧
      (y.regs 14 = 1 ↔ ∀ i < n, x.mem (aBase + i) = x.mem (bBase + i)) ∧
      y.regs 14 ≤ 1 ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hiff, hle, hm⟩, hfr⟩ := call11 (by decide : 9 ≤ 21)
    (vecEqCode_exec hf1 ha hb (x.comap _) r11 r12 r13)
  exact ⟨y, he, hiff, hle, hm, hfr⟩

/-- Bank-11 call wrapper for `modInvCode`. -/
private theorem callModInv {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) {x : Data 32}
    (r11 : x.regs 11 = a.val) (r12 : x.regs 12 = p) :
    ∃ y, ExecWithin w (modInvCode.rename (embed11 (by decide))) x y (9 * Nat.log 2 p + 16) ∧
      y.regs 13 = a⁻¹.val ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hi, -, hm⟩, hfr⟩ := call11 (by decide : 7 ≤ 21)
    (modInvCode_exec ha hmod (x.comap _) r11 r12)
  exact ⟨y, he, hi, hm, hfr⟩

/-- Bank-11 call wrapper for `vecScaleCode`. -/
private theorem callVecScale {w len p dstBase : ℕ} [Fact p.Prime] {c : ZMod p}
    {v : Fin len → ZMod p} (hmod : Fits w (p * p + p + 4)) (hd : Fits w (dstBase + len))
    {x : Data 32} (hv : HoldsVec dstBase len p x.mem v) (r11 : x.regs 11 = len)
    (r12 : x.regs 12 = p) (r13 : x.regs 13 = c.val) (r14 : x.regs 14 = dstBase) :
    ∃ y, ExecWithin w (vecScaleCode.rename (embed11 (by decide))) x y (7 * len + 4) ∧
      HoldsVec dstBase len p y.mem (c • v) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hv', hm⟩, hfr⟩ := call11 (by decide : 8 ≤ 21)
    (vecScaleCode_exec hmod hd (x.comap _) r11 r12 r13 r14 hv)
  exact ⟨y, he, hv', hm, hfr⟩

/-- Bank-11 call wrapper for `berlekampMasseyCode`. -/
theorem callBM {w M p seqBase cBase bBase tBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)} (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M)
    (hmod : Fits w (p * p + p + 4)) (ht_fit : Fits w (tBase + M + 2))
    (hseq_c : seqBase + 2 * M ≤ cBase) (hc_b : cBase + M + 1 ≤ bBase)
    (hb_t : bBase + M + 1 ≤ tBase)
    {x : Data 32} (hseq : HoldsSeq seqBase (2 * M) p x.mem s)
    (r11 : x.regs 11 = M) (r12 : x.regs 12 = p) (r13 : x.regs 13 = seqBase)
    (r14 : x.regs 14 = cBase) (r15 : x.regs 15 = bBase) (r16 : x.regs 16 = tBase) :
    ∃ y, ExecWithin w (berlekampMasseyCode.rename (embed11 (by decide))) x y
        ((31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24) ∧
      y.regs 17 = h.natDegree ∧ HoldsPoly cBase h.natDegree p y.mem (revPoly h.natDegree h) ∧
      Modifies (Block.mk cBase (tBase + M + 1 - cBase)).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hL, hC, hm⟩, hfr⟩ := call11 (by decide : 21 ≤ 21)
    (berlekampMasseyCode_exec hmon hmin hdegM hmod (ht_fit.of_le (by omega))
      (ht_fit.of_le (by omega)) (ht_fit.of_le (by omega)) ht_fit
      (Or.inl hc_b) (Or.inl (by omega)) (Or.inl hb_t)
      (Or.inl hseq_c) (Or.inl (by omega)) (Or.inl (by omega)) (x := x.comap _)
      hseq r11 r12 r13 r14 r15 r16)
  exact ⟨y, he, hL, hC,
    Modifies.mono (Finset.union_subset (Block.footprint_subset le_rfl (by omega))
      (Finset.union_subset (Block.footprint_subset (by omega) (by omega))
        (Block.footprint_subset (by omega) (by omega)))) hm, hfr⟩

/-! ## 4. Reversed Horner evaluator (`hornerRevCode`) and scaling (`scaleByNegInvCode`) -/

/-- Loop body of `hornerRevCode`: computes `out ← A *ᵥ out + C[j] • in`. -/
@[expose]
def hornerRevBody : Code .standard 32 :=
  let rMod : Fin 32 := 2
  let rN : Fin 32 := 3
  let rIn : Fin 32 := 4
  let rOut : Fin 32 := 5
  let rTmp : Fin 32 := 6
  let rC : Fin 32 := 7
  let rJ : Fin 32 := 9
  let rOne : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  let rS4 : Fin 32 := 15
  let rS5 : Fin 32 := 16
  ram[
    rS0 ← rN; rS1 ← rMod; rS2 ← rOut; rS3 ← rTmp;
    ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rN; rS1 ← rMod; rS2 ← rC + rJ; rS2 ← *rS2; rS3 ← rTmp; rS4 ← rIn; rS5 ← rOut;
    ⟪vecAxpyCode.rename (embed11 (by decide))⟫;
    rJ ← rJ + rOne
  ]

/-- Reversed Horner evaluator computing `(aeval A (revPoly K C)) *ᵥ v₀` in
`O(K (n + m + 1) + n + 1)` instructions, including the initial copy when `K = 0`. -/
@[expose]
def hornerRevCode : Code .standard 32 :=
  let rN : Fin 32 := 3
  let rIn : Fin 32 := 4
  let rOut : Fin 32 := 5
  let rK : Fin 32 := 8
  let rJ : Fin 32 := 9
  let rOne : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  ram[
    rS0 ← rN; rS1 ← rIn; rS2 ← rOut;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫;
    rOne ← #1; rJ ← #1; rK ← rK + rOne;
    while rJ < rK do [ ⟪hornerRevBody⟫ ]
  ]

/-- Execution specification for `hornerRevCode`. -/
theorem hornerRevCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase tmpBase cBase K : ℕ} {v₀ : Fin S.dim → ZMod S.modulus}
    {C : Polynomial (ZMod S.modulus)} (hC0 : C.coeff 0 = 1)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (htmp_fit : Fits w (tmpBase + S.dim)) (hc_fit : Fits w (cBase + K + 1))
    (hdisj_out_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_tmp_csr : CSR.dbase S.dim S.rows ≤ tmpBase)
    (hdisj_in_out : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    (hdisj_in_tmp : tmpBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ tmpBase)
    (hdisj_out_tmp : outBase + S.dim ≤ tmpBase ∨ tmpBase + S.dim ≤ outBase)
    (hdisj_c_out : outBase + S.dim ≤ cBase ∨ cBase + K + 1 ≤ outBase)
    (hdisj_c_tmp : tmpBase + S.dim ≤ cBase ∨ cBase + K + 1 ≤ tmpBase)
    {x : Data 32} (hcsr : HoldsCSR S x.mem) (hv₀ : HoldsVec inBase S.dim S.modulus x.mem v₀)
    (hC : ∀ j ≤ K, x.mem (cBase + j) = (C.coeff j).val)
    (hp : x.regs 2 = S.modulus) (hn : x.regs 3 = S.dim) (hin : x.regs 4 = inBase)
    (hout : x.regs 5 = outBase) (htmp : x.regs 6 = tmpBase) (hc : x.regs 7 = cBase)
    (hK : x.regs 8 = K) :
    ∃ y, ExecWithin w hornerRevCode x y
        (K * (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) + 6 * S.dim + 12) ∧
      HoldsVec outBase S.dim S.modulus y.mem
        ((Polynomial.aeval S.toMatrix (revPoly K C)).mulVec v₀) ∧
      Modifies ((Block.mk outBase S.dim).footprint ∪
        (Block.mk tmpBase S.dim).footprint) x.mem y.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = S.modulus ∧
      y.regs 3 = S.dim ∧ y.regs 4 = inBase := by
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  have hK_fit : Fits w (K + 1) := hc_fit.of_le (by omega)
  let F : Finset ℕ := (Block.mk outBase S.dim).footprint ∪ (Block.mk tmpBase S.dim).footprint
  have hF_csr : ∀ a ∈ F, CSR.dbase S.dim S.rows ≤ a := fun a ha =>
    (Finset.mem_union.mp ha).elim (Block.le_of_mem_footprint hdisj_out_csr a)
      (Block.le_of_mem_footprint hdisj_tmp_csr a)
  have hF_in : ∀ a ∈ F, a < inBase ∨ inBase + S.dim ≤ a := fun a ha =>
    (Finset.mem_union.mp ha).elim (hdisj_in_out.elim Block.disj_left Block.disj_right a)
      (hdisj_in_tmp.elim Block.disj_left Block.disj_right a)
  have hF_c : ∀ a ∈ F, a < cBase ∨ cBase + (K + 1) ≤ a := fun a ha =>
    (Finset.mem_union.mp ha).elim
      (hdisj_c_out.elim (fun h => Block.disj_left h a) (fun h => Block.disj_right (by omega) a))
      (hdisj_c_tmp.elim (fun h => Block.disj_left h a) (fun h => Block.disj_right (by omega) a))
  -- Phase 1: initialize `out ← v₀ = (revPoly 0 C)(A) *ᵥ v₀`.
  wram_exec * [hornerRevCode]
  wram_call (callVecCopy hfit_1 hin_fit hout_fit hdisj_in_out
    (by wram_simp) (by wram_simp) (by wram_simp)) with z0 ⟨hcop, hmod0, hfr0⟩
  wram_simp at hcop hmod0
  -- Phase 2: iterate `K` Horner steps `out ← A *ᵥ out + C[j] • v₀`.
  wram_exec *
  let P (j : ℕ) (z : Data 32) : Prop :=
    1 ≤ j ∧ HoldsVec outBase S.dim S.modulus z.mem
      ((Polynomial.aeval S.toMatrix (revPoly (j - 1) C)).mulVec v₀) ∧
    Modifies F x.mem z.mem
  wram_loop_count P limit (K + 1) cost (13 * CSR.m S.dim S.rows + 21 * S.dim + 25)
  · refine ⟨fun i => ?_, Modifies.mono Finset.subset_union_left hmod0⟩
    rw [hcop i.val i.isLt, hv₀ i]
    simp [hC0]
  · intro j hj_lt r m hj ⟨hj_lo, hv_out, hzm⟩
    have hj_le_K : j ≤ K := by omega
    have hcsr_z : HoldsCSR S m := holdsCSR_frame hcsr hF_csr hzm
    have hvin_z : HoldsVec inBase S.dim S.modulus m v₀ := holdsVec_frame hv₀ hF_in hzm
    wram_exec * [hornerRevBody]
    wram_call (callSpmv S hmod hout_fit htmp_fit hdisj_tmp_csr hdisj_out_tmp.symm
      (by wram_simp; exact hcsr_z) (by wram_simp; exact hv_out)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hv_tmp, hmod1, hfr1⟩
    wram_simp at hv_tmp hmod1
    have hcj_val : z1.mem (cBase + j) = (C.coeff j).val := by
      rw [hmod1 _ (Block.notMem_footprint (by omega)),
        hzm _ (fun hm => by have := hF_c _ hm; omega), hC j hj_le_K]
    have hvin_z1 := holdsVec_frame hvin_z (hdisj_in_tmp.elim Block.disj_left Block.disj_right) hmod1
    wram_exec * [hj, hcj_val]
    let tmpV : ℕ → ZMod S.modulus := fun i =>
      if hi : i < S.dim then
        (S.toMatrix *ᵥ ((Polynomial.aeval S.toMatrix (revPoly (j - 1) C)).mulVec v₀)) ⟨i, hi⟩
      else 0
    let inV : ℕ → ZMod S.modulus := fun i => if hi : i < S.dim then v₀ ⟨i, hi⟩ else 0
    wram_call (call11 (by decide : 10 ≤ 21) (vecAxpyCode_exec (c := C.coeff j)
      (srcVals := tmpV) (bVals := inV) hmod htmp_fit hin_fit hout_fit (Or.inr hdisj_out_tmp)
      hdisj_in_out _ (c11 11 (by regs_frame)) (c11 12 (by regs_frame)) (c11 13 (by regs_frame))
      (c11 14 (by regs_frame)) (c11 15 (by regs_frame)) (c11 16 (by regs_frame))
      (fun i hi => by simpa [Data.comap, tmpV, hi] using hv_tmp ⟨i, hi⟩)
      (fun i hi => by simpa [Data.comap, inV, hi] using hvin_z1 ⟨i, hi⟩)))
      with z2 ⟨⟨haxpy, hmod2⟩, hfr2⟩
    wram_simp at haxpy hmod2
    wram_exec * [hj]
    refine ⟨by wram_simp [hj], fun i => ?_,
      Modifies.trans_self (Modifies.trans_self hzm
        (Modifies.mono Finset.subset_union_right hmod1))
        (Modifies.mono Finset.subset_union_left hmod2)⟩
    rw [Data.set_mem, haxpy i.val i.isLt]
    dsimp only [tmpV, inV]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    have hj' : j = (j - 1) + 1 := by omega
    conv_rhs => rw [hj', revPoly_succ C (j - 1), ← hj']
    congr 1
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_mulVec, ← mulVec_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    rfl
  · rintro r m - ⟨hv_out, hzm⟩
    refine ⟨?_, hv_out, hzm, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame⟩
    have hstep : 13 * CSR.m S.dim S.rows + 21 * S.dim + 25 + 2 =
        13 * CSR.m S.dim S.rows + 21 * S.dim + 27 := by omega
    rw [hstep]
    omega

/-- Word-RAM subroutine scaling the solution candidate at `dbase + 2 * n` in place by
`(-c0)⁻¹ mod p`, where `r11` initially holds `c0.val`. -/
@[expose]
def scaleByNegInvCode : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rX : Fin 32 := 6
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS3 : Fin 32 := 14
  ram[
    rS0 ← rP - rS0; rS1 ← rP; ⟪modInvCode.rename (embed11 (by decide))⟫;
    rS0 ← rN; rS1 ← rP; rS3 ← rX; ⟪vecScaleCode.rename (embed11 (by decide))⟫
  ]

/-- Execution specification for `scaleByNegInvCode`: multiplies the vector at `dbase + 2 * n`
by `(-c0)⁻¹` in `7 * n + 9 * log p + 25` instructions. -/
theorem scaleByNegInvCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {c0 : ZMod S.modulus} {zVec : Fin S.dim → ZMod S.modulus} (hc0 : c0 ≠ 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) {x : Data 32}
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem zVec)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h11 : x.regs 11 = c0.val) :
    ∃ z, ExecWithin w scaleByNegInvCode x z
        (7 * S.dim + 9 * Nat.log 2 S.modulus + 25) ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus z.mem ((-c0)⁻¹ • zVec) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim).footprint x.mem z.mem ∧
      ∀ i : Fin 32, i.val < 11 → z.regs i = x.regs i := by
  set dbase := CSR.dbase S.dim S.rows
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  obtain ⟨hneg_val, hfit_neg, hneg_ne⟩ := zmod_neg_fits hc0 hmod
  wram_exec * [scaleByNegInvCode, hneg_val]
  wram_call (callModInv hneg_ne hmod (by wram_simp) (by wram_simp))
    with z2 ⟨hz2_inv, hz2_mem, hfr2⟩
  wram_simp at hz2_mem
  wram_exec *
  wram_call (callVecScale (c := (-c0)⁻¹) hmod hx_f (hz2_mem.symm ▸ hx) (by wram_simp)
    (by wram_simp) (by wram_simp [hz2_inv]) (by wram_simp)) with z3 ⟨hz3_x, hmod3, hfr3⟩
  wram_simp at hz3_x hmod3
  exact ⟨by omega, hz3_x, hz2_mem ▸ hmod3, fun i hi => by
    have hfr3i := hfr3 i hi
    have hfr2i := hfr2 i hi
    have h11' : i ≠ 11 := fun heq => by subst heq; omega
    have h12' : i ≠ 12 := fun heq => by subst heq; omega
    have h14' : i ≠ 14 := fun heq => by subst heq; omega
    wram_simp [hfr3i, hfr2i, h11', h12', h14']⟩

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal
