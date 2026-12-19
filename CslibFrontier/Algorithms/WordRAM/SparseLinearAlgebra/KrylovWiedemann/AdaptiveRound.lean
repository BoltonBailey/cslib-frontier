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
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Algebra
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Interface
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Subroutines
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.BerlekampMassey
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.PolyEval

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.Ring

/-!
# Single Round of the Coordinate-Adaptive Krylov Solver

Internal round implementation and execution certificate for
`Cslib.Algorithms.WordRAM.SparseLinearAlgebra`:

Given a monic divisor `f ∣ minpolyVec A b` with nonzero residual coordinate
`((aeval A f) *ᵥ b) i₀ ≠ 0`, `adaptiveRoundBody` executes four sequential phases:
1. `adaptiveRoundSeq`: generates `2 * (n - deg f)` scalar Krylov iterates at coordinate `i₀`.
2. `adaptiveRoundOnlyBM`: runs `berlekampMasseyCode` to synthesize a nonconstant monic factor `h`.
3. `adaptiveRoundHorner`: evaluates `y ← (aeval A h) *ᵥ y = (aeval A (f * h)) *ᵥ b`.
4. `adaptiveRoundUpdate`: updates `F ← F * h` via `polyMulCode` and scans `y` for the next
   nonzero coordinate via `findNonzeroCode`.

Imported privately by `AdaptiveSolver` so none of these internal declarations enter
`KrylovWiedemann`'s public API.

## Implementation notes

* `AdaptiveState` is a `Prop`-valued `structure` bundling the register frame and nonzero-scan
  invariants maintained between rounds.
* All `Code` definitions are marked `@[expose]` so `decide +kernel` in `AdaptiveSolver` can
  verify `¬ReadsWidth` and `IsRandFree`.
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

open Cslib.WordRAM Matrix Polynomial
open Cslib.LinearRecurringSeq (revPoly revPoly_revPoly)
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra

/-! ## Round code components -/

/-- Loop body generating coordinate `i₀` of `A^k *ᵥ y` via ping-pong sparse matrix-vector products.
-/
@[expose]
def adaptiveSeqBody : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rI0 : Fin 32 := 4
  let rSeq : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rK : Fin 32 := 8
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  ram[
    rS0 ← rX + rI0; rS0 ← *rS0; rS1 ← rSeq + rK; *rS1 ← rS0; rS0 ← rN; rS1 ← rP; rS2 ← rX; rS3 ← rV;
    ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rX; rX ← rV; rV ← rS0; rS0 ← #1; rK ← rK + rS0
  ]

/-- Phase 1 of an adaptive round: copies `y` into the ping-pong buffer and records `2 * (n - deg f)`
scalar iterates at coordinate `i₀`. -/
@[expose]
def adaptiveRoundSeq : Code .standard 32 :=
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5
  let rX : Fin 32 := 6
  let rSeq : Fin 32 := 8
  let rI0 : Fin 32 := 9
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  ram[
    rS0 ← rN; rS1 ← rY; rS2 ← rX; ⟪vecCopyCode.rename (embed11 (by decide))⟫;
    rStatus ← rDbase; rDbase ← rI0; rY ← rSeq; rSeq ← #0; rI0 ← rN - rDeg; rI0 ← rI0 + rI0;
    while rSeq < rI0 do [ ⟪adaptiveSeqBody⟫ ]
  ]

/-- Phase 2 of an adaptive round: synthesizes `revPoly h.natDegree h` via `berlekampMasseyCode`. -/
@[expose]
def adaptiveRoundOnlyBM : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rSeq : Fin 32 := 8
  let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  let rS4 : Fin 32 := 15
  let rS5 : Fin 32 := 16
  let rS6 : Fin 32 := 17
  ram[
    rDbase ← rStatus; rY ← rDbase + rN; rX ← rY + rN; rV ← rX + rN;
    rSeq ← rV + rN; rF ← rSeq + rN; rF ← rF + rN; rS0 ← rN - rDeg; rS1 ← rP; rS2 ← rSeq;
    rS3 ← rF + rN; rS6 ← #1; rS3 ← rS3 + rS6; rS4 ← rS3 + rN; rS4 ← rS4 + rS6;
    rS5 ← rS4 + rN; rS5 ← rS5 + rS6;
    ⟪berlekampMasseyCode.rename (embed11 (by decide))⟫
  ]

/-- Phase 3 of an adaptive round: applies `hornerRevCode` to update `y ← (aeval A h) *ᵥ y`. -/
@[expose]
def adaptiveRoundHorner : Code .standard 32 :=
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rSeq : Fin 32 := 8
  let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS6 : Fin 32 := 17
  ram[
    rStatus ← rS6; rDbase ← rY; rY ← rX; rX ← rV;
    rV ← rF + rN; rS0 ← #1; rV ← rV + rS0; rSeq ← rStatus;
    ⟪hornerRevCode⟫;
    rDbase ← rDbase - rN; rY ← rDbase + rN; rX ← rY + rN; rV ← rX + rN;
    rSeq ← rV + rN; rF ← rSeq + rN; rF ← rF + rN;
    rS0 ← rN; rS1 ← rX; rS2 ← rY; ⟪vecCopyCode.rename (embed11 (by decide))⟫
  ]

/-- Phase 4 of an adaptive round: multiplies `F ← F * h` via `polyMulCode`, updates `rDeg`, and
scans `y` for the next nonzero coordinate. -/
@[expose]
def adaptiveRoundUpdate : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rY : Fin 32 := 5
  let rI0 : Fin 32 := 9
  let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  let rS4 : Fin 32 := 15
  let rS5 : Fin 32 := 16
  let rS6 : Fin 32 := 17
  ram[
    rS0 ← rP; rS1 ← rDeg; rS2 ← rStatus; rS3 ← rF; rS4 ← rF + rN; rS6 ← #1; rS4 ← rS4 + rS6;
    rS5 ← rS4 + rN; rS5 ← rS5 + rS6; rS5 ← rS5 + rN; rS5 ← rS5 + rS6;
    ⟪polyMulCode.rename (embed11 (by decide))⟫;
    rDeg ← rDeg + rStatus; rS0 ← rN; rS1 ← rY; ⟪findNonzeroCode.rename (embed11 (by decide))⟫;
    rI0 ← rS2
  ]

/-- Complete body of one coordinate-adaptive Krylov factor-extraction round. -/
@[expose]
def adaptiveRoundBody : Code .standard 32 :=
  Code.seq adaptiveRoundSeq
    (Code.seq adaptiveRoundOnlyBM (Code.seq adaptiveRoundHorner adaptiveRoundUpdate))

/-! ## Loop-carried state and execution proofs -/

/-- Register-frame and nonzero-coordinate-scan invariant maintained between rounds of
`adaptiveKrylovCore`. -/
structure AdaptiveState (S : SparseModPSystem) (d : ℕ) (z : Data 32) : Prop where
  /-- Register `1` (`rDeg`) holds the accumulated factor degree `d`. -/
  regDeg : z.regs 1 = d
  /-- Register `2` holds `S.modulus`. -/
  regMod : z.regs 2 = S.modulus
  /-- Register `3` holds `S.dim`. -/
  regN : z.regs 3 = S.dim
  /-- Register `4` holds `CSR.dbase S.dim S.rows`. -/
  regDbase : z.regs 4 = CSR.dbase S.dim S.rows
  /-- Register `5` holds the residual buffer base `dbase + n`. -/
  regY : z.regs 5 = CSR.dbase S.dim S.rows + S.dim
  /-- Register `6` holds the candidate/work buffer base `dbase + 2 * n`. -/
  regX : z.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim
  /-- Register `7` holds the auxiliary vector buffer base `dbase + 3 * n`. -/
  regV : z.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim
  /-- Register `8` holds the sequence buffer base `dbase + 4 * n`. -/
  regSeq : z.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim
  /-- Register `10` holds the polynomial buffer base `dbase + 6 * n`. -/
  regF : z.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim
  /-- Register `9` holds the scanned index `i₀ ≤ n`. -/
  regI0_le : z.regs 9 ≤ S.dim
  /-- Every residual entry before `i₀` is zero. -/
  zero_before : ∀ j < z.regs 9, z.mem (CSR.dbase S.dim S.rows + S.dim + j) = 0
  /-- Whenever `i₀ < n`, residual entry `i₀` is nonzero. -/
  nonzero_at : z.regs 9 < S.dim → z.mem (CSR.dbase S.dim S.rows + S.dim + z.regs 9) ≠ 0

private theorem adaptive_round_time_arith {n m dF r lg : ℕ} (hr : 1 ≤ r) (hdr : dF + r ≤ n) :
    2 * (n - dF) * (13 * m + 10 * n + 24) + 6 * n + 15 +
      (((31 * r + 24) * (n - dF) + r * (9 * lg + 71) + 42) +
        ((r * (13 * m + 21 * n + 27) + 12 * n + 35) +
          (10 * r * (dF + 1) + 12 * (dF + 1) + 20 * r + 7 * n + 50))) ≤
      r * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 282) := by
  set M := n - dF
  have h1' : 2 * M * (13 * m + 10 * n + 24) ≤ 2 * n * (13 * m + 10 * n + 24) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2' : 31 * r * M + 10 * r * (dF + 1) ≤ 31 * r * n + 10 * r := by
    have hMdf : M + dF = n := by omega
    have h10 : 10 * r * (M + dF + 1) = 10 * r * n + 10 * r := by
      rw [hMdf]
      ring
    have h21 : 21 * r * M ≤ 21 * r * n := Nat.mul_le_mul_left _ (by omega)
    have hsp : 31 * r * M + 10 * r * (dF + 1) = 21 * r * M + 10 * r * (M + dF + 1) := by ring
    have h31 : 31 * r * n = 21 * r * n + 10 * r * n := by ring
    omega
  have h3' : 24 * M + 12 * (dF + 1) ≤ 24 * n + 12 := by omega
  have h4' : 2 * n * (13 * m + 10 * n + 24) ≤ r * (2 * n * (13 * m + 10 * n + 24)) :=
    Nat.le_mul_of_pos_left _ hr
  have h5' : 49 * n + 154 ≤ r * (49 * n + 154) := Nat.le_mul_of_pos_left _ hr
  have hbm_sp : (31 * r + 24) * M = 31 * r * M + 24 * M := by ring
  have hrhs : r * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 282) =
      r * (2 * n * (13 * m + 10 * n + 24)) + r * (13 * m + 21 * n + 27) +
      31 * r * n + 10 * r + r * (49 * n + 154) + r * (9 * lg + 71) + 20 * r := by ring
  omega

private theorem adaptiveSeqLoop_exec {w M : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {yVec : Fin S.dim → ZMod S.modulus} {i₀ : Fin S.dim} (hM_le : M ≤ S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hx0 : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem yVec)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = i₀.val)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = 0) (h9 : x.regs 9 = 2 * M) :
    ∃ y, ExecWithin w (.loop (.lt 8 9) adaptiveSeqBody) x y
        (2 * M * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) + 2) ∧
      HoldsSeq (CSR.dbase S.dim S.rows + 4 * S.dim) (2 * M) S.modulus y.mem
        (fun k => ((S.toMatrix ^ k) *ᵥ yVec) i₀) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (4 * S.dim)).footprint x.mem y.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = S.modulus ∧
      y.regs 3 = S.dim ∧ y.regs 5 = CSR.dbase S.dim S.rows + 4 * S.dim := by
  set dbase := CSR.dbase S.dim S.rows
  let F := (Block.mk (dbase + 2 * S.dim) (4 * S.dim)).footprint
  have hv_f : Fits w (dbase + 2 * S.dim + S.dim + S.dim) := hspace.of_le (by omega)
  let P (k : ℕ) (z : Data 32) : Prop :=
    ((z.regs 6 = dbase + 2 * S.dim ∧ z.regs 7 = dbase + 2 * S.dim + S.dim) ∨
     (z.regs 6 = dbase + 2 * S.dim + S.dim ∧ z.regs 7 = dbase + 2 * S.dim)) ∧
    HoldsVec (z.regs 6) S.dim S.modulus z.mem ((S.toMatrix ^ k) *ᵥ yVec) ∧
    HoldsSeq (dbase + 4 * S.dim) k S.modulus z.mem
      (fun j => ((S.toMatrix ^ j) *ᵥ yVec) i₀) ∧
    Modifies F x.mem z.mem
  wram_loop_count P limit (2 * M) cost (13 * CSR.m S.dim S.rows + 10 * S.dim + 22) [h8, h9]
  · refine ⟨Or.inl ⟨h6, by rw [h7]; omega⟩, ?_, fun _ h => absurd h (Nat.not_lt_zero _),
      Modifies.refl _ _⟩
    rw [h6]
    simpa using hx0
  · intro k hk_lt r m hk ⟨hxv, hv_cur, hseq_cur, hzm⟩
    obtain ⟨hf6, hf7, hxv_d, hv_ge, hv_sub, hxv_swap⟩ :=
      pingPong_bounds (bF := dbase + 2 * S.dim) (lF := 4 * S.dim) hxv hv_f le_rfl (by omega)
    have hxi0_val : m (r 6 + i₀.val) = (((S.toMatrix ^ k) *ᵥ yVec) i₀).val := hv_cur i₀
    have hw_sq : Modifies (Block.mk (dbase + 4 * S.dim + k) 1).footprint m
        (Function.update m (dbase + 4 * S.dim + k) (((S.toMatrix ^ k) *ᵥ yVec) i₀).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    have hcsr_w := holdsCSR_frame (holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hzm)
      (Block.le_of_mem_footprint (by omega)) hw_sq
    have hv_w := holdsVec_frame hv_cur
      (Block.disj_right (by rcases hxv with ⟨a', -⟩ | ⟨a', -⟩ <;> omega)) hw_sq
    wram_exec * [adaptiveSeqBody, hk, hxi0_val]
    wram_call (callSpmv S hmod hf6 hf7 (by omega) hxv_d
      (by wram_simp; exact hcsr_w) (by wram_simp; exact hv_w)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hv_next, hmod1, hfr1⟩
    wram_simp at hv_next hmod1
    wram_exec * [hk]
    rw [mulVec_mulVec, ← pow_succ'] at hv_next
    wram_simp * [hk]
    refine ⟨hxv_swap, hv_next, fun j hj => ?_,
      Modifies.trans_self
        (Modifies.trans_self hzm (Modifies.of_block_subset (by omega) (by omega) hw_sq))
        (Modifies.mono hv_sub hmod1)⟩
    rw [hmod1 _ (Block.notMem_footprint (by rcases hxv with ⟨-, b⟩ | ⟨-, b⟩ <;> omega))]
    by_cases hjk : j = k
    · subst hjk
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hseq_cur j (by omega)
  · rintro r m - ⟨-, -, hyseq, hym⟩
    have h24 : 13 * CSR.m S.dim S.rows + 10 * S.dim + 22 + 2 =
        13 * CSR.m S.dim S.rows + 10 * S.dim + 24 := by omega
    exact ⟨by simp only [h24]; exact le_rfl, hyseq, hym,
      by wram_simp [h2], by wram_simp [h3], by wram_simp [h5]⟩

private theorem adaptiveRoundSeq_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f : Polynomial (ZMod S.modulus)} {i₀ : Fin S.dim} (hd_lt_n : f.natDegree < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs))
    (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h4 : x.regs 4 = CSR.dbase S.dim S.rows) (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h9 : x.regs 9 = i₀.val) :
    ∃ z, ExecWithin w adaptiveRoundSeq x z
        (2 * (S.dim - f.natDegree) * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) + 6 * S.dim + 15) ∧
      HoldsSeq (CSR.dbase S.dim S.rows + 4 * S.dim) (2 * (S.dim - f.natDegree)) S.modulus z.mem
        (fun k => ((S.toMatrix ^ k) *ᵥ ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs)) i₀) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (4 * S.dim)).footprint x.mem z.mem ∧
      z.regs 0 = CSR.dbase S.dim S.rows ∧ z.regs 1 = f.natDegree ∧ z.regs 2 = S.modulus ∧
      z.regs 3 = S.dim := by
  set dbase := CSR.dbase S.dim S.rows
  set M := S.dim - f.natDegree
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  set yVec := (Polynomial.aeval S.toMatrix f).mulVec S.toRhs
  wram_exec * [adaptiveRoundSeq]
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + S.dim) (dstBase := dbase + 2 * S.dim)
    hfit_1 (hspace.of_le (by omega)) (hspace.of_le (by omega)) (Or.inr (by omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with z1 ⟨hcop1, hmod1, hfr1⟩
  wram_simp at hcop1 hmod1
  have h2M_eq : M + M = 2 * M := by omega
  wram_exec * [h2M_eq]
  wram_call (adaptiveSeqLoop_exec S (M := M) (i₀ := i₀) (yVec := yVec) (by omega) hmod hspace
    (holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hmod1)
    (fun i => by wram_simp; exact (hcop1 i.val i.isLt).trans (hy i))
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by wram_simp) (by wram_simp; dsimp only [M]; omega))
    with z2 ⟨hseq2, hmod2, h2_0, h2_1, h2_2, h2_3, -⟩
  wram_simp at h2_0 h2_1 hmod2
  exact ⟨by omega, hseq2, Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hmod1)
    (Modifies.of_block_subset le_rfl (by omega) hmod2), h2_0, by regs_frame, h2_2, h2_3⟩

private theorem adaptiveRoundOnlyBM_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f h : Polynomial (ZMod S.modulus)} {sSeq : ℕ → ZMod S.modulus}
    (hd_lt_n : f.natDegree < S.dim)
    (hh_mon : h.Monic) (hh_deg_le : h.natDegree ≤ S.dim - f.natDegree)
    (hspec : ∀ g : Polynomial (ZMod S.modulus),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g sSeq = 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hseq : HoldsSeq (CSR.dbase S.dim S.rows + 4 * S.dim) (2 * (S.dim - f.natDegree))
      S.modulus x.mem sSeq)
    (h0 : x.regs 0 = CSR.dbase S.dim S.rows) (h1 : x.regs 1 = f.natDegree)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) :
    ∃ z, ExecWithin w adaptiveRoundOnlyBM x z
        ((31 * h.natDegree + 24) * (S.dim - f.natDegree) +
          h.natDegree * (9 * Nat.log 2 S.modulus + 71) + 42) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 7 * S.dim + 1) (3 * S.dim + 3)).footprint
        x.mem z.mem ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim + 1) h.natDegree S.modulus z.mem
        (revPoly h.natDegree h) ∧
      z.regs 1 = f.natDegree ∧ z.regs 2 = S.modulus ∧ z.regs 3 = S.dim ∧
      z.regs 5 = CSR.dbase S.dim S.rows + S.dim ∧
      z.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim ∧
      z.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim ∧
      z.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim ∧
      z.regs 17 = h.natDegree := by
  set dbase := CSR.dbase S.dim S.rows
  set M := S.dim - f.natDegree
  obtain ⟨hf_1n, hf_2n, hf_3n, hf_4n, hf_5n, hf_6n, hf_7n, hf_7n1, hf_8n1, hf_8n2, hf_9n2, hf_9n3,
    h2n_eq, h3n_eq, h4n_eq, h6n_eq, h7n1_eq, h8n2_eq, h9n3_eq⟩ :=
    layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  wram_exec * [adaptiveRoundOnlyBM, h2n_eq, h3n_eq, h4n_eq, h6n_eq, h7n1_eq, h8n2_eq, h9n3_eq]
  wram_call (callBM (seqBase := dbase + 4 * S.dim) (cBase := dbase + 7 * S.dim + 1)
    (bBase := dbase + 8 * S.dim + 2) (tBase := dbase + 9 * S.dim + 3) hh_mon hspec hh_deg_le hmod
    (hspace.of_le (by omega)) (by omega) (by omega) (by omega) (by simpa using hseq)
    (by wram_simp; rfl) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with z3 ⟨h3_r, h3_C, hmod3, hfr3⟩
  wram_simp at h3_C hmod3
  exact ⟨by omega, Modifies.of_block_subset le_rfl (by omega) hmod3, h3_C,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, h3_r⟩

private theorem adaptiveRoundHorner_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f h : Polynomial (ZMod S.modulus)} (hh_mon : h.Monic) (hh_deg_le : h.natDegree ≤ S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs))
    (hC : HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim + 1) h.natDegree S.modulus x.mem
      (revPoly h.natDegree h))
    (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim)
    (h17 : x.regs 17 = h.natDegree) :
    ∃ z, ExecWithin w adaptiveRoundHorner x z
        (h.natDegree * (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) + 12 * S.dim + 35) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + S.dim) (3 * S.dim)).footprint x.mem z.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) ∧
      z.regs 0 = h.natDegree ∧ z.regs 1 = f.natDegree ∧ z.regs 2 = S.modulus ∧
      z.regs 3 = S.dim ∧ z.regs 4 = CSR.dbase S.dim S.rows ∧
      z.regs 5 = CSR.dbase S.dim S.rows + S.dim ∧
      z.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim ∧
      z.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim ∧
      z.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim ∧
      z.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim := by
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  obtain ⟨hf_1n, hf_2n, hf_3n, hf_4n, hf_5n, hf_6n, hf_7n, hf_7n1, -, -, -, -,
    h2n_eq, h3n_eq, h4n_eq, h6n_eq, h7n1_eq, -, -⟩ :=
    layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  wram_exec * [adaptiveRoundHorner, h7n1_eq]
  wram_call (hornerRevCode_exec S (inBase := dbase + S.dim) (outBase := dbase + 2 * S.dim)
    (tmpBase := dbase + 3 * S.dim) (cBase := dbase + 7 * S.dim + 1) (K := h.natDegree)
    (by simp [hh_mon.leadingCoeff])
    hmod (hspace.of_le (by omega)) (hspace.of_le (by omega)) (hspace.of_le (by omega))
    (hspace.of_le (by omega)) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) hcsr hy (fun j hj => hC.coeff_mem j hj)
    (by regs_frame) (by regs_frame) (by wram_simp [h5]) (by wram_simp [h6]) (by wram_simp [h7])
    (by wram_simp) (by wram_simp [h17])) with z4 ⟨hz4_x, hmod4, h4_0, h4_1, h4_2, h4_3, h4_4⟩
  wram_simp at h4_0 h4_1 h4_4 hmod4
  rw [revPoly_revPoly le_rfl, mulVec_mulVec, ← map_mul, mul_comm h f] at hz4_x
  have hsub_db : dbase + S.dim - S.dim = dbase := Nat.add_sub_cancel _ _
  wram_exec * [hsub_db, h2n_eq, h3n_eq, h4n_eq, h6n_eq]
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + 2 * S.dim) (dstBase := dbase + S.dim)
    hfit_1 (hspace.of_le (by omega)) (hspace.of_le (by omega)) (Or.inl (by omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with z5 ⟨hcop5, hmod5, hfr5⟩
  wram_simp at hcop5 hmod5
  exact ⟨by omega,
    Modifies.trans_self (Modifies.mono (Finset.union_subset
        (Block.footprint_subset (by omega) (by omega))
        (Block.footprint_subset (by omega) (by omega))) hmod4)
      (Modifies.of_block_subset le_rfl (by omega) hmod5),
    fun i => by rw [hcop5 i.val i.isLt, hz4_x i],
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩

private theorem adaptiveRoundUpdate_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f h : Polynomial (ZMod S.modulus)} (hf_mon : f.Monic) (hh_mon : h.Monic)
    (hfh_le : f.natDegree + h.natDegree ≤ S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) {x : Data 32}
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs))
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus x.mem f)
    (hC : HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim + 1) h.natDegree S.modulus x.mem
      (revPoly h.natDegree h))
    (h0 : x.regs 0 = h.natDegree) (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus)
    (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim) :
    ∃ z, ExecWithin w adaptiveRoundUpdate x z
        (10 * h.natDegree * (f.natDegree + 1) + 12 * (f.natDegree + 1) +
          20 * h.natDegree + 7 * S.dim + 50) ∧
      Modifies ((Block.mk (CSR.dbase S.dim S.rows + 6 * S.dim)
          (f.natDegree + h.natDegree + 1)).footprint ∪
        (Block.mk (CSR.dbase S.dim S.rows + 9 * S.dim + 3)
          (f.natDegree + h.natDegree + 1)).footprint) x.mem z.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) (f * h).natDegree S.modulus z.mem (f * h) ∧
      AdaptiveState S (f * h).natDegree z := by
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  have hfh_deg : (f * h).natDegree = f.natDegree + h.natDegree :=
    Polynomial.natDegree_mul hf_mon.ne_zero hh_mon.ne_zero
  obtain ⟨-, -, -, -, -, -, hf_7n, hf_7n1, hf_8n1, hf_8n2, hf_9n2, hf_9n3,
    -, -, -, -, h7n1_eq, h8n2_eq, h9n3_eq⟩ := layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  wram_exec * [adaptiveRoundUpdate, h7n1_eq, h8n2_eq, h9n3_eq]
  wram_call (call11 (by decide : 15 ≤ 21) (polyMulCode_exec (dF := f.natDegree)
    (r := h.natDegree) (fBase := dbase + 6 * S.dim) (cBase := dbase + 7 * S.dim + 1)
    (tBase := dbase + 9 * S.dim + 3) hmod (hspace.of_le (by omega)) (hspace.of_le (by omega))
    (hspace.of_le (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
    hF hC (by simp [hh_mon.leadingCoeff]) (c11 11 (by wram_simp)) (c11 12 (by wram_simp))
    (c11 13 (by wram_simp)) (c11 14 (by wram_simp)) (c11 15 (by wram_simp))
    (c11 16 (by wram_simp))))
    with z6 ⟨⟨h6_F, hmod6⟩, hfr6⟩
  wram_simp at h6_F hmod6
  rw [revPoly_revPoly le_rfl, ← hfh_deg] at h6_F
  wram_exec *
  wram_call (callFindNonzero (n := S.dim) (aBase := dbase + S.dim) hfit_1
    (hspace.of_le (by omega)) (by wram_simp) (by wram_simp))
    with z7 ⟨h7_le, h7_z, h7_nz, h7_mem, hfr7⟩
  wram_simp at h7_z h7_nz h7_mem
  wram_exec *
  have hz7_y : HoldsVec (dbase + S.dim) S.dim S.modulus z7.mem
      ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) :=
    h7_mem.symm ▸ holdsVec_frame hy (fun a ha => by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
      rcases ha with h1' | h2' <;> omega) hmod6
  refine ⟨by wram_simp [h7_mem, hmod6], by wram_simp [hz7_y], by wram_simp [h7_mem, h6_F],
    ⟨by wram_simp * [hfh_deg], by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by wram_simp [h7_le], ?_, ?_⟩⟩
  · wram_simp [h7_mem]
    exact h7_z
  · wram_simp [h7_mem]
    exact h7_nz

private theorem exists_adaptive_factor {p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (b : Fin n → ZMod p)
    {f : Polynomial (ZMod p)} {i₀ : Fin n}
    (hf_mon : f.Monic) (hf_dvd : f ∣ minpolyVec A b)
    (hi₀_nz : ((Polynomial.aeval A f).mulVec b) i₀ ≠ 0) :
    ∃ h : Polynomial (ZMod p), h.Monic ∧ 1 ≤ h.natDegree ∧ h.natDegree ≤ n - f.natDegree ∧
      (f * h) ∣ minpolyVec A b ∧
      ∀ g : Polynomial (ZMod p),
        h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g
          (fun k => ((A ^ k) *ᵥ ((Polynomial.aeval A f).mulVec b)) i₀) = 0 := by
  set yVec := (Polynomial.aeval A f).mulVec b
  let sSeq : ℕ → ZMod p := fun k => ((A ^ k) *ᵥ yVec) i₀
  have hprod_mv : f * minpolyVec A yVec = minpolyVec A b :=
    minpolyVec_mulVec_aeval A b hf_mon hf_dvd
  have hdeg_mv : f.natDegree + (minpolyVec A yVec).natDegree = (minpolyVec A b).natDegree := by
    rw [← hprod_mv, Polynomial.natDegree_mul hf_mon.ne_zero (minpolyVec_monic _ _).ne_zero]
  have hann_y : Polynomial.aeval Cslib.LinearRecurringSeq.shift (minpolyVec A yVec) sSeq = 0 :=
    funext fun t => by
      rw [Cslib.LinearRecurringSeq.aeval_shift_apply]
      have hs_eq : ∀ k, sSeq k = (Pi.single i₀ (1 : ZMod p)) ⬝ᵥ ((A ^ k) *ᵥ yVec) :=
        fun k => by simp [sSeq, dotProduct, Pi.single_apply]
      simp_rw [hs_eq]
      rw [annihilatesSeq_of_mul_vec, aeval_minpolyVec_mulVec, mulVec_zero, dotProduct_zero]
      rfl
  have hmon_s : (Cslib.LinearRecurringSeq.minpoly sSeq).Monic :=
    Cslib.LinearRecurringSeq.monic_minpoly
      (Cslib.LinearRecurringSeq.minpoly_ne_zero (minpolyVec_monic A yVec).ne_zero hann_y)
  refine ⟨Cslib.LinearRecurringSeq.minpoly sSeq, hmon_s, ?_, ?_, ?_,
    fun _ => Cslib.LinearRecurringSeq.minpoly_dvd_iff⟩
  · by_contra hlt
    have h0 : (Cslib.LinearRecurringSeq.minpoly sSeq).natDegree = 0 := by omega
    have hh1 : Cslib.LinearRecurringSeq.minpoly sSeq = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hmon_s h0
    have hs0 := congr_fun (Cslib.LinearRecurringSeq.minpoly_eq_one_iff.mp hh1) 0
    exact hi₀_nz (by simpa [sSeq] using hs0)
  · have h1' := Polynomial.natDegree_le_of_dvd
      (Cslib.LinearRecurringSeq.minpoly_dvd_iff.mpr hann_y) (minpolyVec_monic _ _).ne_zero
    have h2' := natDegree_minpolyVec_le A b
    omega
  · rw [← hprod_mv]
    exact mul_dvd_mul_left f (Cslib.LinearRecurringSeq.minpoly_dvd_iff.mpr hann_y)

/-- Execution specification for one complete round `adaptiveRoundBody`: finds a nonconstant monic
factor `h` such that `(f * h) ∣ minpolyVec S.toMatrix S.toRhs`, updates `y` and `F` accordingly,
and restores `AdaptiveState S (f * h).natDegree`. -/
theorem adaptiveRound_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f : Polynomial (ZMod S.modulus)} {i₀ : Fin S.dim}
    (hf_mon : f.Monic) (hf_dvd : f ∣ minpolyVec S.toMatrix S.toRhs)
    (hi₀_nz : ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs) i₀ ≠ 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs))
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus x.mem f)
    (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h4 : x.regs 4 = CSR.dbase S.dim S.rows) (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h9 : x.regs 9 = i₀.val) :
    ∃ (h : Polynomial (ZMod S.modulus)) (z : Data 32),
      h.Monic ∧ 1 ≤ h.natDegree ∧ (f * h) ∣ minpolyVec S.toMatrix S.toRhs ∧
      ExecWithin w adaptiveRoundBody x z
        (h.natDegree * (2 * S.dim * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) +
          13 * CSR.m S.dim S.rows + 101 * S.dim + 9 * Nat.log 2 S.modulus + 282)) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + S.dim) (9 * S.dim + 4)).footprint x.mem z.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) (f * h).natDegree S.modulus z.mem (f * h) ∧
      AdaptiveState S (f * h).natDegree z := by
  set dbase := CSR.dbase S.dim S.rows
  let Fmod := (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint
  obtain ⟨h, hh_mon, hh_deg_pos, hh_deg_le_M, hfh_dvd, hspec⟩ :=
    exists_adaptive_factor S.toMatrix S.toRhs hf_mon hf_dvd hi₀_nz
  have hd_lt_n : f.natDegree < S.dim :=
    Nat.lt_of_sub_pos (lt_of_lt_of_le (Nat.zero_lt_of_lt hh_deg_pos) hh_deg_le_M)
  have hh_deg_le_n : h.natDegree ≤ S.dim := hh_deg_le_M.trans (Nat.sub_le _ _)
  have hfh_le_n : f.natDegree + h.natDegree ≤ S.dim :=
    Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hd_lt_n.le hh_deg_le_M
  obtain ⟨⟨ha1, ha2, ha3, ha4, ha5⟩, ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, ⟨hc1, hc2, hc3, hc4⟩⟩ :
      (dbase + 2 * S.dim + 4 * S.dim ≤ dbase + 2 * S.dim + (8 * S.dim + 4) ∧
        dbase + 2 * S.dim ≤ dbase + 7 * S.dim + 1 ∧
        dbase + 7 * S.dim + 1 + (3 * S.dim + 3) ≤ dbase + 2 * S.dim + (8 * S.dim + 4) ∧
        dbase + 2 * S.dim + 4 * S.dim ≤ dbase + 6 * S.dim ∧
        dbase + 6 * S.dim + (f.natDegree + 1) ≤ dbase + 7 * S.dim + 1) ∧
      (dbase + S.dim + S.dim ≤ dbase + 2 * S.dim ∧ dbase + S.dim + 3 * S.dim ≤ dbase + 6 * S.dim ∧
        dbase + S.dim + 3 * S.dim ≤ dbase + 7 * S.dim + 1 ∧ dbase + S.dim ≤ dbase + 2 * S.dim ∧
        dbase + 2 * S.dim + (8 * S.dim + 4) ≤ dbase + S.dim + (9 * S.dim + 4) ∧
        dbase + S.dim + 3 * S.dim ≤ dbase + S.dim + (9 * S.dim + 4)) ∧
      (dbase + S.dim ≤ dbase + 6 * S.dim ∧
        dbase + 6 * S.dim + (f.natDegree + h.natDegree + 1) ≤ dbase + S.dim + (9 * S.dim + 4) ∧
        dbase + S.dim ≤ dbase + 9 * S.dim + 3 ∧
        dbase + 9 * S.dim + 3 + (f.natDegree + h.natDegree + 1) ≤
          dbase + S.dim + (9 * S.dim + 4)) := by omega
  obtain ⟨z2, he1, hseq2, hmod12, h2_0, h2_1, h2_2, h2_3⟩ :=
    adaptiveRoundSeq_exec S hd_lt_n hmod hspace hcsr hy h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨z3, he2, hmod23, hC3, h3_1, h3_2, h3_3, h3_5, h3_6, h3_7, h3_10, h3_17⟩ :=
    adaptiveRoundOnlyBM_exec S hd_lt_n hh_mon hh_deg_le_M hspec hmod hspace
      hseq2 h2_0 h2_1 h2_2 h2_3
  have hmod13 : Modifies (Block.mk (dbase + 2 * S.dim) (8 * S.dim + 4)).footprint x.mem z3.mem :=
    Modifies.trans_self (Modifies.of_block_subset le_rfl ha1 hmod12)
      (Modifies.of_block_subset ha2 ha3 hmod23)
  have hF3 := holdsPoly_frame (holdsPoly_frame hF (Block.disj_left ha4) hmod12)
    (Block.disj_right ha5) hmod23
  have hcsr3 := holdsCSR_frame hcsr (Block.le_of_mem_footprint (Nat.le_add_right dbase _)) hmod13
  have hy3 := holdsVec_frame hy (Block.disj_right hb1) hmod13
  obtain ⟨z5, he3, hmod35, hy5, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_10⟩ :=
    adaptiveRoundHorner_exec S hh_mon hh_deg_le_n hmod hspace
      hcsr3 hy3 hC3 h3_1 h3_2 h3_3 h3_5 h3_6 h3_7 h3_10 h3_17
  have hF5 := holdsPoly_frame hF3 (Block.disj_left hb2) hmod35
  have hC5 := holdsPoly_frame hC3 (Block.disj_left hb3) hmod35
  obtain ⟨z7, he4, hmod57, hy7, hF7, hrest⟩ :=
    adaptiveRoundUpdate_exec S hf_mon hh_mon hfh_le_n hmod hspace
      hy5 hF5 hC5 h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 h5_8 h5_10
  have hmod_all : Modifies Fmod x.mem z7.mem :=
    Modifies.trans_self
      (Modifies.trans_self (Modifies.of_block_subset hb4 hb5 hmod13)
        (Modifies.of_block_subset le_rfl hb6 hmod35))
      (Modifies.of_union_block_subset hc1 hc2 hc3 hc4 hmod57)
  refine ⟨h, z7, hh_mon, hh_deg_pos, hfh_dvd, ?_, hmod_all, hy7, hF7, hrest⟩
  exact (he1.seq (he2.seq (he3.seq he4))).mono (adaptive_round_time_arith (n := S.dim)
    (m := CSR.m S.dim S.rows) (dF := f.natDegree) (r := h.natDegree)
    (lg := Nat.log 2 S.modulus) hh_deg_pos hfh_le_n)

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal
