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
public import CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Subroutines

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Ring

/-!
# Word-RAM Degree-Adaptive Berlekamp–Massey Synthesis

Internal Word-RAM Berlekamp–Massey realization for `Cslib.Algorithms.WordRAM.SparseLinearAlgebra`,
built directly on the canonical Berlekamp–Massey specification
(`CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey`):

1. **Scalar Krylov projection recurrence (`aeval_shift_proj_minpolyVec`,
   `eq_minpolyVec_of_isKrylovSeparating`):** links `minpolyVec A b` to the projected scalar
   recurrence `k ↦ u ⬝ᵥ ((A ^ k) *ᵥ b)`.
2. **Word-RAM realization (`berlekampMasseyCode`):** compiles
   `berlekampMasseyCode : Code .standard 21` and certifies its degree-adaptive instruction bound
   `O((d + 1) M + d log p)` via the potential `bmStepCost` and loop invariant `BMStateInv` tied to
   `Cslib.LinearRecurringSeq.bmRun`.

Imported privately by `PolyEval`, `ProjectedStep`, and `AdaptiveRound` so none of these internal
declarations enter `KrylovWiedemann`'s public API.

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.berlekampMasseyCode`: Word-RAM
  Berlekamp–Massey subroutine over `ZMod p`.

## Implementation notes

* `BMStateInv` is a `Prop`-valued `structure` with named fields, tracking registers and memory
  directly against `Cslib.LinearRecurringSeq.bmRun` and its connection-polynomial view
  (`BMState.connPoly`, `BMState.prevPoly`, `Cslib.LinearRecurringSeq.revPoly`).
* All `Code` definitions are marked `@[expose]` so kernel reduction (`decide +kernel`) in
  `ProjectedStep` and `AdaptiveRound` can verify `¬ReadsWidth` and `IsRandFree`.

## References

* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969]
* [E. R. Berlekamp, *Algebraic Coding Theory*][Berlekamp1968]
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

open Cslib.WordRAM Matrix Polynomial
open Cslib.LinearRecurringSeq
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra

/-! ## Scalar Krylov projection recurrence lemmas -/

/-- `minpolyVec A b` annihilates the projected scalar sequence `k ↦ u ⬝ᵥ ((A ^ k) *ᵥ b)`. -/
theorem aeval_shift_proj_minpolyVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b u : Fin n → K) :
    Polynomial.aeval Cslib.LinearRecurringSeq.shift (minpolyVec A b)
      (fun k => u ⬝ᵥ ((A ^ k) *ᵥ b)) = 0 := funext fun _ => by
  rw [Cslib.LinearRecurringSeq.aeval_shift_apply, annihilatesSeq_of_mul_vec,
    aeval_minpolyVec_mulVec, mulVec_zero, dotProduct_zero]
  rfl

/-- If `u` is Krylov-separating for `(A, b)`, the minimal polynomial of the projected scalar
sequence equals `minpolyVec A b`. -/
theorem eq_minpolyVec_of_isKrylovSeparating {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b u : Fin n → K} {h : K[X]}
    (hmon : h.Monic)
    (hmin : ∀ g : K[X], h ∣ g ↔
      Polynomial.aeval Cslib.LinearRecurringSeq.shift g (fun k => u ⬝ᵥ ((A ^ k) *ᵥ b)) = 0)
    (hsep : IsKrylovSeparating A b u) :
    h = minpolyVec A b :=
  Polynomial.eq_of_monic_of_associated hmon (minpolyVec_monic A b)
    (associated_of_dvd_dvd
      ((hmin _).mpr (aeval_shift_proj_minpolyVec A b u))
      ((aeval_mulVec_eq_zero_iff A b h).mp
        (hsep h fun k _ => by
          have hk := congr_fun ((hmin h).mp dvd_rfl) k
          simpa [Cslib.LinearRecurringSeq.aeval_shift_apply] using hk)))

/-! ## Degree-adaptive Berlekamp–Massey on Word-RAM -/

/-- Register embedding of `modInvCode` (`Fin 7`) inside `berlekampMasseyCode` (`Fin 21`). -/
@[expose]
def bmInvEmbed : Fin 7 → Fin 21 := ![18, 1, 9, 15, 16, 17, 19]

private theorem bmInvEmbed_injective : bmInvEmbed.Injective := by decide

/-- Inner discrepancy-accumulation loop of `berlekampMasseyCode`. -/
@[expose]
def bmDiscLoop : Code .standard 21 :=
  let rP : Fin 21 := 1
  let rOne : Fin 21 := 12
  let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19
  let rCEnd : Fin 21 := 20
  ram[
    while rPtr1 < rCEnd do [
      rPtr2 ← rPtr2 - rOne; rTmp1 ← *rPtr1; rTmp2 ← *rPtr2; rTmp1 ← rTmp1 * rTmp2;
      rDelta ← rDelta + rTmp1; rDelta ← rDelta % rP; rPtr1 ← rPtr1 + rOne
    ]
  ]

/-- Polynomial shifted-AXPY `C ← C + negCoef * X ^ shift * B` using scratch register `rScr`. -/
@[expose]
def bmAxpyCode (rScr : Fin 21) : Code .standard 21 :=
  let rP : Fin 21 := 1
  let rCBase : Fin 21 := 3
  let rBBase : Fin 21 := 4
  let rDegB : Fin 21 := 7
  let rShift : Fin 21 := 8
  let rOne : Fin 21 := 12
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rEnd : Fin 21 := 17
  let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19
  ram[
    rPtr1 ← rBBase; rEnd ← rBBase + rDegB; rEnd ← rEnd + rOne; rPtr2 ← rCBase + rShift;
    while rPtr1 < rEnd do [
      rTmp2 ← *rPtr1; rTmp2 ← rTmp2 * rTmp1; rScr ← *rPtr2; rScr ← rScr + rTmp2;
      rScr ← rScr % rP; *rPtr2 ← rScr; rPtr1 ← rPtr1 + rOne; rPtr2 ← rPtr2 + rOne
    ]
  ]

/-- Non-jump branch (`N < 2 * L`) of `bmOuterBody`. -/
@[expose]
def bmUpdateNonJump : Code .standard 21 :=
  let rShift : Fin 21 := 8
  let rOne : Fin 21 := 12
  ram[ ⟪bmAxpyCode 14⟫; rShift ← rShift + rOne ]

/-- Jump branch (`2 * L ≤ N`) of `bmOuterBody`: copies `C` to `T`, updates `C`, swaps `B`/`T`,
and inverts `Δ` modulo `p`. -/
@[expose]
def bmUpdateJump : Code .standard 21 :=
  let rCBase : Fin 21 := 3
  let rBBase : Fin 21 := 4
  let rTBase : Fin 21 := 5
  let rL : Fin 21 := 6
  let rDegB : Fin 21 := 7
  let rShift : Fin 21 := 8
  let rN : Fin 21 := 10
  let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13
  let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19
  let rCEnd : Fin 21 := 20
  ram[
    rPtr1 ← rCBase; rPtr2 ← rTBase;
    while rPtr1 < rCEnd do [
      rTmp2 ← *rPtr1; *rPtr2 ← rTmp2; rPtr1 ← rPtr1 + rOne; rPtr2 ← rPtr2 + rOne
    ];
    ⟪bmAxpyCode 13⟫; rZero ← #0;
    rTmp2 ← rBBase; rBBase ← rTBase; rTBase ← rTmp2;
    rDegB ← rL; rTmp2 ← rN + rOne; rL ← rTmp2 - rL; rCEnd ← rCBase + rL; rCEnd ← rCEnd + rOne;
    rShift ← #1; rTmp1 ← rDelta; ⟪modInvCode.rename bmInvEmbed⟫
  ]

/-- Single iteration of the outer Berlekamp–Massey loop over `N = 0, …, 2 * M - 1`. -/
@[expose]
def bmOuterBody : Code .standard 21 :=
  let rP : Fin 21 := 1
  let rSeqBase : Fin 21 := 2
  let rCBase : Fin 21 := 3
  let rL : Fin 21 := 6
  let rShift : Fin 21 := 8
  let rInvB : Fin 21 := 9
  let rN : Fin 21 := 10
  let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13
  let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rEnd : Fin 21 := 17
  let rTmp1 : Fin 21 := 18
  ram[
    rPtr2 ← rSeqBase + rN; rDelta ← *rPtr2; rPtr1 ← rCBase + rOne;
    ⟪bmDiscLoop⟫;
    if rDelta = rZero then [
      rShift ← rShift + rOne
    ] else [
      rTmp1 ← rDelta * rInvB; rTmp1 ← rTmp1 % rP; rTmp1 ← rP - rTmp1; rEnd ← rL + rL;
      if rN < rEnd then [
        ⟪bmUpdateNonJump⟫
      ] else [
        ⟪bmUpdateJump⟫
      ]
    ];
    rN ← rN + rOne
  ]

/-- Degree-adaptive Word-RAM Berlekamp–Massey subroutine synthesizing the reversed minimal
polynomial `revPoly d h` from `2 * M` scalar sequence entries in `O((d + 1) M + d log p)` steps. -/
@[expose]
def berlekampMasseyCode : Code .standard 21 :=
  let rM : Fin 21 := 0
  let rCBase : Fin 21 := 3
  let rBBase : Fin 21 := 4
  let rL : Fin 21 := 6
  let rDegB : Fin 21 := 7
  let rShift : Fin 21 := 8
  let rInvB : Fin 21 := 9
  let rN : Fin 21 := 10
  let rTwoM : Fin 21 := 11
  let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13
  let rPtr1 : Fin 21 := 15
  let rEnd : Fin 21 := 17
  let rCEnd : Fin 21 := 20
  ram[
    rOne ← #1; rZero ← #0; rTwoM ← rM + rM; rPtr1 ← rCBase; rEnd ← rCBase + rM; rEnd ← rEnd + rOne;
    while rPtr1 < rEnd do [
      *rPtr1 ← rZero; rPtr1 ← rPtr1 + rOne
    ];
    *rCBase ← rOne; *rBBase ← rOne; rL ← #0; rDegB ← #0; rShift ← #1; rInvB ← #1; rN ← #0;
    rCEnd ← rCBase + rOne;
    while rN < rTwoM do [ ⟪bmOuterBody⟫ ]
  ]

private theorem sum_half_range (d : ℕ) :
    (∑ k ∈ Finset.range (2 * d), k / 2) = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : 2 * d / 2 = d := by omega
    have h2' : (2 * d + 1) / 2 = d := by omega
    rw [h1, h2']
    cases d with
    | zero => simp
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      ring

private abbrev bmSeq (M : ℕ) {K : Type*} (s : ℕ → K) : List K :=
  (List.range (2 * M)).map s

private theorem minpoly_eq_of_iff {K : Type*} [Field K] {s : ℕ → K} {h : K[X]}
    (hmon : h.Monic)
    (hmin : ∀ g : K[X], h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0) :
    minpoly s = h ∧ minpoly s ≠ 0 ∧ linearComplexity s = h.natDegree := by
  have hmp : minpoly s = h :=
    minpoly_eq_of_dvd hmon ((hmin h).1 dvd_rfl) ((hmin _).2 (aeval_minpoly s))
  exact ⟨hmp, hmp ▸ hmon.ne_zero, by rw [linearComplexity, hmp]⟩

private theorem bmRun_bmSeq_succ_jump {p M N : ℕ} [Fact p.Prime] {s : ℕ → ZMod p}
    (hN : N < 2 * M)
    (hΔ : connDisc s (bmRun (bmSeq M s) N).connPoly (bmRun (bmSeq M s) N).len N ≠ 0)
    (hj : 2 * (bmRun (bmSeq M s) N).len ≤ N) :
    ∃ q, bmRun (bmSeq M s) (N + 1) =
      ⟨q, N + 1 - (bmRun (bmSeq M s) N).len, (bmRun (bmSeq M s) N).conn,
        (bmRun (bmSeq M s) N).len,
        connDisc s (bmRun (bmSeq M s) N).connPoly (bmRun (bmSeq M s) N).len N, 1⟩ := by
  rw [bmRun_succ, bmStep]
  dsimp only
  rw [← connDisc_bmRun_eq_dotCoeffs,
    connDisc_congr fun j hj' => seqOfList_map_range s (by omega), ite_eq_right hΔ,
    ite_eq_left hj, max_eq_right (by omega : (bmRun (bmSeq M s) N).len ≤
      N + 1 - (bmRun (bmSeq M s) N).len)]
  exact ⟨_, rfl⟩

private noncomputable def bmStepCost {p : ℕ} [Fact p.Prime] (M : ℕ) (s : ℕ → ZMod p) (N : ℕ) : ℕ :=
  let st := bmRun (bmSeq M s) N
  if connDisc s st.connPoly st.len N = 0 then 9 * st.len + 10
  else if 2 * st.len ≤ N then
    9 * st.len + 6 * (st.len + 1) + 10 * (st.prevLen + 1) + (9 * Nat.log 2 p + 56)
  else 9 * st.len + 10 * (st.prevLen + 1) + 22

private theorem bmStepCost_sum_le {p M : ℕ} [Fact p.Prime] {s : ℕ → ZMod p}
    {h : Polynomial (ZMod p)} (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M) :
    (∑ N ∈ Finset.range (2 * M), bmStepCost M s N) + 4 * M + 24 ≤
      (31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24 := by
  obtain ⟨hmp, hs0, hlc⟩ := minpoly_eq_of_iff hmon hmin
  set d := h.natDegree
  have hrec := bmRun_map_range_eq_revPoly_minpoly hs0 (n := 2 * M) (by omega)
  -- Phase 1: decompose each step's cost into base scan, non-jump AXPY, and telescoping jump terms.
  let baseCost (N : ℕ) := 9 * (bmRun (bmSeq M s) N).len + 10
  let nonJumpExtra (N : ℕ) :=
    if N < 2 * d then 10 * ((bmRun (bmSeq M s) N).prevLen + 1) + 12 else 0
  let jumpExtra (N : ℕ) :=
    3 * ((bmRun (bmSeq M s) (N + 1)).len ^ 2 - (bmRun (bmSeq M s) N).len ^ 2) +
    ((bmRun (bmSeq M s) (N + 1)).len - (bmRun (bmSeq M s) N).len) * (9 * Nat.log 2 p + 37)
  have hpoint : ∀ N < 2 * M, bmStepCost M s N ≤ baseCost N + nonJumpExtra N + jumpExtra N :=
      fun N hN_lt => by
    dsimp only [bmStepCost, baseCost, nonJumpExtra, jumpExtra]
    by_cases hΔ : connDisc s (bmRun (bmSeq M s) N).connPoly (bmRun (bmSeq M s) N).len N = 0
    · simp only [hΔ, ↓reduceIte]
      omega
    · have hNlt : N < 2 * d := by
        by_contra hge
        exact hΔ (bmRun_map_range_connDisc_eq_zero hs0 hN_lt.le (by omega))
      simp only [hΔ, ↓reduceIte, hNlt]
      by_cases hjump : 2 * (bmRun (bmSeq M s) N).len ≤ N
      · simp only [hjump, ↓reduceIte]
        obtain ⟨_, hstep_eq⟩ := bmRun_bmSeq_succ_jump hN_lt hΔ hjump
        have hLnext : (bmRun (bmSeq M s) (N + 1)).len = N + 1 - (bmRun (bmSeq M s) N).len := by
          simp [hstep_eq]
        set a := (bmRun (bmSeq M s) N).len
        set b := (bmRun (bmSeq M s) (N + 1)).len
        have hsq : 2 * (a + 1) ≤ (b ^ 2 - a ^ 2) + (b - a) := by
          have hb_eq : b = a + (b - a) := by omega
          have hpow : b ^ 2 = a ^ 2 + 2 * a * (b - a) + (b - a) ^ 2 := by
            conv_lhs => rw [hb_eq]
            ring
          have h1 : 2 * a ≤ 2 * a * (b - a) := Nat.le_mul_of_pos_right _ (by omega)
          have h2 : 1 ≤ (b - a) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          omega
        have hlog : 3 * (b - a) + (9 * Nat.log 2 p + 34) ≤ (b - a) * (9 * Nat.log 2 p + 37) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b - a by omega)
          have := Nat.mul_le_mul_left k (show 3 ≤ 9 * Nat.log 2 p + 37 by omega)
          have hba : b - a = 1 + k := by omega
          rw [hba, Nat.add_mul, one_mul]
          omega
        omega
      · simp only [hjump, ↓reduceIte]
        omega
  -- Phase 2: bound the three partial sums separately and telescope the jump terms.
  have hsum_le : (∑ N ∈ Finset.range (2 * M), bmStepCost M s N) ≤
      (∑ N ∈ Finset.range (2 * M), baseCost N) + (∑ N ∈ Finset.range (2 * M), nonJumpExtra N) +
      (∑ N ∈ Finset.range (2 * M), jumpExtra N) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun N hN => hpoint N (Finset.mem_range.mp hN)
  have hbase_le : (∑ N ∈ Finset.range (2 * M), baseCost N) ≤ (18 * d + 20) * M := by
    refine (Finset.sum_le_sum fun N hN => show baseCost N ≤ 9 * d + 10 by
      have : (bmRun (bmSeq M s) N).len ≤ d :=
        hlc ▸ bmRun_map_range_len_le hs0 (le_of_lt (Finset.mem_range.mp hN))
      dsimp only [baseCost]
      omega).trans ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hnj_le : (∑ N ∈ Finset.range (2 * M), nonJumpExtra N) ≤ 10 * d * d + 34 * d := by
    have h2d_le : 2 * d ≤ 2 * M := by omega
    rw [← Finset.sum_subset (Finset.range_mono h2d_le) (fun N _ hnot => by
      have hge : ¬ N < 2 * d := by
        simp only [Finset.mem_range] at hnot
        omega
      simp [nonJumpExtra, hge])]
    refine (Finset.sum_le_sum fun N hN => show nonJumpExtra N ≤ 10 * (N / 2) + 22 by
      have hNlt := Finset.mem_range.mp hN
      have hprev := bmRun_two_mul_prevLen_le (bmSeq M s) N
      dsimp only [nonJumpExtra]
      simp only [hNlt, ↓reduceIte]
      omega).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_half_range]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    cases d with
    | zero => simp
    | succ d' =>
      rw [Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  have hj_le : (∑ N ∈ Finset.range (2 * M), jumpExtra N) ≤
      3 * d * d + d * (9 * Nat.log 2 p + 37) := by
    dsimp only [jumpExtra]
    have hmono := bmRun_len_mono (bmSeq M s)
    have hL0 : (bmRun (bmSeq M s) 0).len = 0 := rfl
    have h0sq : (0 : ℕ) ^ 2 = 0 := rfl
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_range_tsub (f := fun N => (bmRun (bmSeq M s) N).len ^ 2)
        (fun _ _ h => Nat.pow_le_pow_left (hmono h) 2) (2 * M),
      Finset.sum_range_tsub hmono (2 * M), hrec.1, hlc, hL0, h0sq,
      Nat.sub_zero, Nat.sub_zero, sq, Nat.mul_assoc]
  have hdd : d * d ≤ d * M := Nat.mul_le_mul_left d hdegM
  have h10 : 10 * d * d + 3 * d * d = 13 * (d * d) := by ring
  have hdm : (18 * d + 20) * M + 13 * (d * M) + 4 * M = (31 * d + 24) * M := by ring
  have hdp : d * (9 * Nat.log 2 p + 37) + 34 * d = d * (9 * Nat.log 2 p + 71) := by ring
  omega

private theorem bmDiscLoop_exec {w M p N seqBase cBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {C : Polynomial (ZMod p)} {L : ℕ}
    (hN_lt : N < 2 * M) (hL_le_M : L ≤ M) (hL_le_N : L ≤ N) (hC0 : C.coeff 0 = 1)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (seqBase + 2 * M + 2))
    (hc_fit : Fits w (cBase + M + 2))
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hseq : HoldsSeq seqBase (2 * M) p z.mem s)
    (h1 : z.regs 1 = p) (h12 : z.regs 12 = 1) (h14 : z.regs 14 = (s N).val)
    (h15 : z.regs 15 = cBase + 1) (h16 : z.regs 16 = seqBase + N)
    (h20 : z.regs 20 = cBase + L + 1) :
    ∃ u, ExecWithin w bmDiscLoop z u (9 * L + 2) ∧
      u.regs 14 = (connDisc s C L N).val ∧ u.mem = z.mem ∧
      (∀ i : Fin 21, i.val < 14 ∨ i = 20 → u.regs i = z.regs i) := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  unfold bmDiscLoop
  refine WP.exists_execWithin ?_
  let P (pos : ℕ) (u : Data 21) : Prop :=
    cBase + 1 ≤ pos ∧ u.regs 16 = seqBase + N - (pos - (cBase + 1)) ∧
    u.regs 14 = (∑ j ∈ Finset.range (pos - cBase), C.coeff j * s (N - j)).val ∧
    u.mem = z.mem
  wram_loop_count P limit (cBase + L + 1) cost 7 [h15, h16, h20]
  · exact ⟨le_rfl, by simp [hC0, h14]⟩
  · intro pos hlt r m hpos ⟨hlo, hu16, hu14, hum⟩
    set j := pos - cBase
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ L := by omega
    have hptr2_sub : r 16 - 1 = seqBase + (N - j) := by omega
    have hpos_eq : pos = cBase + j := by omega
    have hc_val : z.mem pos = (C.coeff j).val := by
      rw [hpos_eq]
      exact hC.coeff_mem j (by omega)
    have hs_val : z.mem (r 16 - 1) = (s (N - j)).val := by
      rw [hptr2_sub]
      exact hseq (N - j) (by omega)
    have hacc_lt : r 14 < p := hu14 ▸ ZMod.val_lt _
    have hcj_lt : (C.coeff j).val < p := ZMod.val_lt _
    have hsj_lt : (s (N - j)).val < p := ZMod.val_lt _
    wram_exec [h1, h12, hpos, hum, hc_val, hs_val]
    wram_simp [hpos, hum]
    refine ⟨by omega, by omega, ?_⟩
    have hj1 : pos + 1 - cBase = j + 1 := by omega
    rw [hj1, Finset.sum_range_succ, hu14]
    exact zmod_val_add_mul _ _ _
  · rintro r m - ⟨-, -, hu14, hum⟩
    refine ⟨by omega, ?_, hum, fun i hi => Data.havoc_regs_of_preserves ?_ z r m⟩
    · have hL1 : cBase + L + 1 - cBase = L + 1 := by omega
      rw [hu14, hL1]
      rfl
    · have hne : 14 ≠ i.val ∧ 15 ≠ i.val ∧ 16 ≠ i.val ∧ 18 ≠ i.val ∧ 19 ≠ i.val := by
        rcases hi with h | rfl
        · omega
        · decide
      simp [Code.Preserves, Op.dest, Op.bin, Fin.ext_iff, hne]

private theorem bmAxpyCode_exec {w M p cBase bBase degB shift : ℕ} [Fact p.Prime]
    {rScr : Fin 21} (hScr : rScr = 13 ∨ rScr = 14)
    {C B : Polynomial (ZMod p)} {negCoef : ZMod p}
    (hB_deg : B.natDegree ≤ degB) (hsh_deg : shift + degB ≤ M) (hmod : Fits w (p * p + p + 4))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase)
    (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift) (h12 : z.regs 12 = 1)
    (h18 : z.regs 18 = negCoef.val) :
    ∃ u, ExecWithin w (bmAxpyCode rScr) z u (10 * (degB + 1) + 6) ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      Modifies (Block.mk cBase (M + 1)).footprint z.mem u.mem ∧
      (∀ i : Fin 21, i ≠ rScr → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 19 → u.regs i = z.regs i) := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hC'_deg : (C + Polynomial.C negCoef * X ^ shift * B).natDegree ≤ M := by
    have _ := hC.natDegree_le
    nat_degree
  wram_exec [bmAxpyCode, h3, h4, h7, h8, h12]
  let P (pos : ℕ) (v : Data 21) : Prop :=
    bBase ≤ pos ∧ v.regs 16 = cBase + shift + (pos - bBase) ∧
    (∀ j ≤ M, v.mem (cBase + j) =
      (C.coeff j + if shift ≤ j ∧ j - shift < pos - bBase then
        negCoef * B.coeff (j - shift) else 0).val) ∧
    Modifies (Block.mk cBase (M + 1)).footprint z.mem v.mem
  wram_loop_count P limit (bBase + degB + 1) cost 8
  · rcases hScr with rfl | rfl <;> decide
  · exact ⟨le_rfl, fun j hj => by simpa using hC.coeff_mem j hj, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hv16, hCv, hvm⟩
    set k := pos - bBase
    have hk_le : k ≤ degB := by omega
    have hb_not := Block.notMem_footprint (a := pos) (b := cBase) (l := M + 1) (by omega)
    have hpos_eq : pos = bBase + k := by omega
    have hbv : m pos = (B.coeff k).val := by
      rw [hvm _ hb_not, hpos_eq]
      exact hB.coeff_mem k hk_le
    have hcv : m (cBase + shift + k) = (C.coeff (shift + k)).val := by
      have h1 := hCv (shift + k) (by omega)
      have hnot : ¬ (shift ≤ shift + k ∧ shift + k - shift < k) := by omega
      rw [Nat.add_assoc]
      simpa only [hnot, ↓reduceIte, add_zero] using h1
    have hb_lt : (B.coeff k).val < p := ZMod.val_lt _
    have hc_lt : (C.coeff (shift + k)).val < p := ZMod.val_lt _
    have hnc_lt : negCoef.val < p := ZMod.val_lt _
    rcases hScr with rfl | rfl <;> (
      wram_exec [h1, h12, h18, hpos, hv16, hbv, hcv]
      wram_simp [hpos, hv16]
      refine ⟨by omega, by omega, fun j hj => ?_,
        Modifies.trans_self hvm (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
      simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
      by_cases hjeq : j = shift + k
      · subst hjeq
        have haddr : cBase + (shift + k) = cBase + shift + k := by omega
        rw [haddr, Function.update_self, Nat.mul_comm (B.coeff k).val negCoef.val, zmod_val_add_mul]
        simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and,
          show k < pos + 1 - bBase by omega, ↓reduceIte]
      · rw [Function.update_of_ne (by omega)]
        simpa only [show (shift ≤ j ∧ j - shift < pos + 1 - bBase) ↔
          (shift ≤ j ∧ j - shift < k) by omega] using hCv j hj)
  · rintro r m - ⟨-, -, hCv, hv1m⟩
    refine ⟨by omega, ⟨hC'_deg, fun j hj => ?_⟩, hv1m, fun i hiS hi15 hi16 hi17 hi19 => ?_⟩
    · have hCj := hCv j hj
      have hlen : bBase + degB + 1 - bBase = degB + 1 := by omega
      rw [hlen] at hCj
      rw [hCj]
      congr 1
      simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      congr 1
      by_cases h1' : shift ≤ j
      · by_cases h2' : j - shift < degB + 1
        · simp [h1', h2']
        · simp only [h1', h2', and_false, ↓reduceIte]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp [h1']
    · rw [Data.havoc_regs_of_preserves (by
        simp [Code.Preserves, Op.dest, Op.bin, hi15.symm, hi16.symm, hi19.symm, hiS.symm])]
      rw [Data.set_regs_of_ne hi16, Data.set_regs_of_ne hi17, Data.set_regs_of_ne hi17,
        Data.set_regs_of_ne hi15]

private theorem bmUpdateNonJump_exec {w M p cBase bBase degB shift : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {negCoef : ZMod p}
    (hB_deg : B.natDegree ≤ degB) (hsh_deg : shift + degB ≤ M) (hmod : Fits w (p * p + p + 4))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase)
    (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift) (h12 : z.regs 12 = 1)
    (h18 : z.regs 18 = negCoef.val) (hfit_sh1 : Fits w (shift + 1)) :
    ∃ u, ExecWithin w bmUpdateNonJump z u (10 * (degB + 1) + 7) ∧
      u.regs 8 = shift + 1 ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      Modifies (Block.mk cBase (M + 1)).footprint z.mem u.mem ∧
      (∀ i : Fin 21, (i.val < 14 ∧ i ≠ 8) ∨ i = 20 → u.regs i = z.regs i) := by
  wram_exec [bmUpdateNonJump]
  refine WP.of_spec (bmAxpyCode_exec (Or.inr rfl) hB_deg hsh_deg hmod hc_fit hb_fit hdisj_cb
    hC hB h1 h3 h4 h7 h8 h12 h18) ?_
  rintro v1 ⟨hC', hv1m, hpres⟩
  have hv8 := (hpres 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
  have hv12 := (hpres 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12
  wram_exec [hv8, hv12]
  wram_simp
  refine ⟨hC', hv1m, fun i hi => ?_⟩
  have h8ne : i ≠ 8 := hi.elim (fun ⟨_, h8⟩ => h8) (fun h => by subst h; decide)
  have hne : ∀ k : Fin 21, 14 ≤ k.val → k.val ≤ 19 → i ≠ k := fun k hk1 hk2 heq => by
    subst heq
    rcases hi with ⟨hi, _⟩ | rfl <;> omega
  rw [Data.set_regs_of_ne h8ne]
  exact hpres i (hne 14 (by decide) (by decide)) (hne 15 (by decide) (by decide))
    (hne 16 (by decide) (by decide)) (hne 17 (by decide) (by decide))
    (hne 19 (by decide) (by decide))

private theorem bmUpdateJump_exec {w M p N L degB shift cBase bBase tBase : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {Δ negCoef : ZMod p}
    (hΔ_ne : Δ ≠ 0) (hC_deg : C.natDegree ≤ L) (hB_deg : B.natDegree ≤ degB)
    (hL_le_M : L ≤ M) (hLnew_le_M : N + 1 - L ≤ M) (hsh_deg : shift + degB ≤ M)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (N + 2))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (ht_fit : Fits w (tBase + M + 2)) (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase) (h5 : z.regs 5 = tBase)
    (h6 : z.regs 6 = L) (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift)
    (h10 : z.regs 10 = N) (h12 : z.regs 12 = 1) (h14 : z.regs 14 = Δ.val)
    (h18 : z.regs 18 = negCoef.val) (h20 : z.regs 20 = cBase + L + 1) :
    ∃ u, ExecWithin w bmUpdateJump z u
        (6 * (L + 1) + 10 * (degB + 1) + (9 * Nat.log 2 p + 38)) ∧
      u.regs 4 = tBase ∧ u.regs 5 = bBase ∧ u.regs 6 = N + 1 - L ∧ u.regs 7 = L ∧
      u.regs 8 = 1 ∧ u.regs 9 = Δ⁻¹.val ∧ u.regs 13 = 0 ∧ u.regs 20 = cBase + (N + 1 - L) + 1 ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      HoldsPoly tBase L p u.mem C ∧
      Modifies ((Block.mk cBase (M + 1)).footprint ∪
        (Block.mk tBase (M + 1)).footprint) z.mem u.mem ∧
      (∀ i : Fin 21, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 10 ∨ i = 11 ∨ i = 12 →
        u.regs i = z.regs i) := by
  wram_exec * [bmUpdateJump]
  -- Phase 1: snapshot `C[0 .. L]` into temporary buffer `tBase`.
  let Pcopy (pos : ℕ) (v : Data 21) : Prop :=
    cBase ≤ pos ∧ v.regs 16 = tBase + (pos - cBase) ∧
    (∀ k < pos - cBase, v.mem (tBase + k) = (C.coeff k).val) ∧
    Modifies (Block.mk tBase (M + 1)).footprint z.mem v.mem
  wram_loop_count Pcopy limit (cBase + L + 1) cost 4 [h20]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hv16, hcop, hvm⟩
    set k := pos - cBase
    have hpos_eq : pos = cBase + k := by omega
    have hcv : m pos = (C.coeff k).val := by
      rw [hvm _ (Block.notMem_footprint (by omega)), hpos_eq]
      exact hC.coeff_mem k (by omega)
    wram_exec * [hpos, hv16, hcv]
    wram_simp * [hpos, hv16]
    have hw_t : Modifies (Block.mk tBase (M + 1)).footprint m
        (Function.update m (tBase + k) (C.coeff k).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨by omega, by omega, fun i hi => ?_, Modifies.trans_self hvm hw_t⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hik : i = k
    · subst hik
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hcop i (by omega)
  -- Phase 2: apply shifted AXPY to `C`, swap `B`/`T`, update `L`, and invert `Δ`.
  · rintro r m - ⟨-, -, hcop, hv1m⟩
    have hT_holds : HoldsPoly tBase L p m C := ⟨hC_deg, fun k hk => hcop k (by omega)⟩
    have hC1 := holdsPoly_frame hC
      (hdisj_ct.elim (fun h => Block.disj_right (by omega))
        (fun h => Block.disj_left (by omega))) hv1m
    have hB1 := holdsPoly_frame hB
      (hdisj_bt.elim (fun h => Block.disj_right (by omega))
        (fun h => Block.disj_left (by omega))) hv1m
    wram_exec *
    wram_call (bmAxpyCode_exec (Or.inl rfl) hB_deg hsh_deg hmod hc_fit hb_fit hdisj_cb)
      [hC1, hB1, h1, h3, h4, h7, h8, h12, h18] with v2 ⟨hC2, hv2m, hpres2⟩
    wram_simp at hv2m
    wram_exec *
    wram_call (ExecWithin.rename_post bmInvEmbed_injective (modInvCode_exec hΔ_ne hmod _
      (by simp only [Data.comap, bmInvEmbed, Function.comp_apply, Matrix.cons_val_zero]; wram_simp)
      (by simp only [Data.comap, bmInvEmbed, Function.comp_apply, Matrix.cons_val_one]
          regs_frame))) with v3 ⟨⟨hv3_inv, hv3_p, hv3_mem⟩, hv3_frame⟩
    simp only [bmInvEmbed, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons] at hv3_inv hv3_p hv3_mem
    wram_simp at hv3_mem
    have hlen_c : cBase + L + 1 - cBase = L + 1 := by omega
    refine ⟨by rw [hlen_c]; omega,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, hv3_inv,
      by regs_frame, by regs_frame, hv3_mem.symm ▸ hC2,
      hv3_mem.symm ▸ holdsPoly_frame hT_holds
        (hdisj_ct.elim (fun h => Block.disj_left (by omega))
          (fun h => Block.disj_right (by omega))) hv2m,
      hv3_mem.symm ▸ Modifies.trans_self (Modifies.mono Finset.subset_union_right hv1m)
        (Modifies.mono Finset.subset_union_left hv2m), fun i hi => ?_⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hv3_p.trans h1.symm | (regs_frame)

/-- Loop invariant for `berlekampMasseyCode` relating machine registers and memory at step `N`
to the canonical functional state `bmRun (bmSeq M s) N`. -/
private structure BMStateInv {p : ℕ} [Fact p.Prime] (M seqBase cBase bBase tBase : ℕ)
    (s : ℕ → ZMod p) (xmem : ℕ → ℕ) (N : ℕ) (z : Data 21) : Prop where
  step_le : N ≤ 2 * M
  regM : z.regs 0 = M
  regP : z.regs 1 = p
  regSeq : z.regs 2 = seqBase
  regC : z.regs 3 = cBase
  regBT_swap : (z.regs 4 = bBase ∧ z.regs 5 = tBase) ∨ (z.regs 4 = tBase ∧ z.regs 5 = bBase)
  regL : z.regs 6 = (bmRun (bmSeq M s) N).len
  regDegB : z.regs 7 = (bmRun (bmSeq M s) N).prevLen
  regShift : z.regs 8 = (bmRun (bmSeq M s) N).gap
  regInvB : z.regs 9 = (bmRun (bmSeq M s) N).prevDisc⁻¹.val
  regN : z.regs 10 = N
  regTwoM : z.regs 11 = 2 * M
  regOne : z.regs 12 = 1
  regZero : z.regs 13 = 0
  regCEnd : z.regs 20 = cBase + (bmRun (bmSeq M s) N).len + 1
  holdsC : HoldsPoly cBase M p z.mem (bmRun (bmSeq M s) N).connPoly
  holdsB : HoldsPoly (z.regs 4) (bmRun (bmSeq M s) N).prevLen p z.mem
    (bmRun (bmSeq M s) N).prevPoly
  modifies : Modifies ((Block.mk cBase (M + 1)).footprint ∪
    ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)) xmem z.mem

private theorem bmOuterBody_exec {w M p seqBase cBase bBase tBase N : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)} {xmem : ℕ → ℕ} {z : Data 21}
    (hN_lt : N < 2 * M) (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (seqBase + 2 * M + 2))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (ht_fit : Fits w (tBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    (hseq_z : HoldsSeq seqBase (2 * M) p z.mem s)
    (hI : BMStateInv M seqBase cBase bBase tBase s xmem N z) :
    ∃ z' t, ExecWithin w bmOuterBody z z' t ∧ t + 2 ≤ bmStepCost M s N ∧
      BMStateInv M seqBase cBase bBase tBase s xmem (N + 1) z' := by
  obtain ⟨hN_le, h0, h1, h2, h3, hbt, h6, h7, h8, h9, h10, h11, h12, h13, h20, hC, hB, hzm⟩ := hI
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  obtain ⟨hmp, hs0, hlc⟩ := minpoly_eq_of_iff hmon hmin
  set st := bmRun (bmSeq M s) N with hst
  have hgap_pos : 1 ≤ st.gap := bmRun_gap_pos (bmSeq M s) N
  have hgap_add : st.gap + st.prevLen + st.len = N + 1 := bmRun_gap_add (bmSeq M s) N
  have hstL_le_M : st.len ≤ M :=
    (hlc ▸ bmRun_map_range_len_le hs0 hN_lt.le).trans hdegM
  have hdisc_eq : connDisc (seqOfList (bmSeq M s)) st.connPoly st.len N =
      connDisc s st.connPoly st.len N :=
    connDisc_congr fun j hj => seqOfList_map_range s (by omega)
  obtain ⟨hfit_4, hfit_5⟩ : Fits w (z.regs 4 + M + 2) ∧ Fits w (z.regs 5 + M + 2) :=
    hbt.elim (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hb_fit, ht_fit⟩) (fun ⟨a, b⟩ => a ▸ b ▸ ⟨ht_fit, hb_fit⟩)
  obtain ⟨hdisj_c4, hdisj_c5, hdisj_45⟩ :
      (cBase + M + 1 ≤ z.regs 4 ∨ z.regs 4 + M + 1 ≤ cBase) ∧
      (cBase + M + 1 ≤ z.regs 5 ∨ z.regs 5 + M + 1 ≤ cBase) ∧
      (z.regs 4 + M + 1 ≤ z.regs 5 ∨ z.regs 5 + M + 1 ≤ z.regs 4) :=
    hbt.elim (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hdisj_cb, hdisj_ct, hdisj_bt⟩)
      (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hdisj_ct, hdisj_cb, hdisj_bt.symm⟩)
  have hbt_sub : (Block.mk (z.regs 5) (M + 1)).footprint ⊆ (Block.mk cBase (M + 1)).footprint ∪
      ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint) :=
    hbt.elim (fun ⟨_, b⟩ => b ▸ Finset.subset_union_right.trans' Finset.subset_union_right)
      (fun ⟨_, b⟩ => b ▸ Finset.subset_union_right.trans' Finset.subset_union_left)
  have hsN : z.mem (seqBase + N) = (s N).val := hseq_z N hN_lt
  suffices hwp : WP w bmOuterBody z (fun z' t =>
      t + 2 ≤ bmStepCost M s N ∧ BMStateInv M seqBase cBase bBase tBase s xmem (N + 1) z') by
    obtain ⟨z', t, he, ht, hI'⟩ := hwp
    exact ⟨z', t, he, ht, hI'⟩
  -- Phase 1: compute the discrepancy `Δ = connDisc s st.connPoly st.len N` in register `14`.
  wram_exec * [bmOuterBody, hsN]
  wram_call (bmDiscLoop_exec hN_lt hstL_le_M (by omega) (connPoly_coeff_zero_bmRun (bmSeq M s) N)
    hmod hseq_fit hc_fit hC hseq_z (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp)
    (by wram_simp) (by regs_frame)) with u1 ⟨hu14, hu1m, hpres1⟩
  set Δ := connDisc s st.connPoly st.len N with hΔ_def
  by_cases hΔ0 : Δ = 0
  -- Phase 2a: `Δ = 0`, increment `gap` and `N`.
  · have h14_zero : u1.regs 14 = 0 := by rw [hu14, hΔ0, ZMod.val_zero]
    wram_exec * [h14_zero]
    have hst_next : bmRun (bmSeq M s) (N + 1) = { st with gap := st.gap + 1 } := by
      rw [bmRun_succ, bmStep]
      dsimp only
      rw [← connDisc_bmRun_eq_dotCoeffs, ← hst, hdisc_eq, ite_eq_left hΔ0]
    refine ⟨?_, ?_⟩
    · simp only [bmStepCost, ← hst, show connDisc s st.connPoly st.len N = 0 from hΔ0, ↓reduceIte]
      omega
    · refine ⟨by omega, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
        ?_, by wram_simp * [hst_next], by wram_simp * [hst_next], by wram_simp * [hst_next],
        by wram_simp * [hst_next], by wram_simp *, by wram_simp *, by wram_simp *,
        by wram_simp *, by wram_simp * [hst_next], ?_, ?_, ?_⟩
      · wram_simp *
        exact hbt
      · rw [hst_next]
        wram_simp [hu1m]
        exact hC
      · rw [hst_next]
        wram_simp * [hu1m]
        exact hB
      · wram_simp [hu1m, hzm]
  -- Phase 2b: `Δ ≠ 0`, compute `-Δ * prevDisc⁻¹` and branch on `2 * len ≤ N`.
  · have h14_ne : u1.regs 14 ≠ 0 := fun h0' => hΔ0 ((ZMod.val_eq_zero Δ).mp (hu14 ▸ h0'))
    set coef : ZMod p := Δ * st.prevDisc⁻¹
    obtain ⟨hneg_val, hfit_neg, -⟩ := zmod_neg_fits
      (show coef ≠ 0 from
        mul_ne_zero hΔ0 (inv_ne_zero (hst ▸ bmRun_prevDisc_ne_zero (bmSeq M s) N))) hmod
    have _ := ZMod.val_lt Δ
    have _ := ZMod.val_lt st.prevDisc⁻¹
    have hdim_eq : Δ.val * st.prevDisc⁻¹.val % p = coef.val := zmod_val_mul Δ st.prevDisc⁻¹
    have hC_sub_eq : st.connPoly + Polynomial.C (-coef) * X ^ st.gap * st.prevPoly =
        st.connPoly - Polynomial.C coef * X ^ st.gap * st.prevPoly := by
      simp only [map_neg, neg_mul, sub_eq_add_neg]
    have hconn_next : (bmRun (bmSeq M s) (N + 1)).connPoly =
        st.connPoly - Polynomial.C coef * X ^ st.gap * st.prevPoly := by
      simpa only [← hst, hdisc_eq, ite_eq_right hΔ0] using connPoly_bmRun_succ (bmSeq M s) N
    by_cases hjump : 2 * st.len ≤ N
    · obtain ⟨q, hstep_eq⟩ := bmRun_bmSeq_succ_jump hN_lt hΔ0 hjump
      rw [← hst, ← hΔ_def] at hstep_eq
      have hLnext_le : N + 1 - st.len ≤ M := by
        have h1 := (hlc ▸ bmRun_map_range_len_le hs0 (N := 2 * M) (n := N + 1) (by omega)).trans
          hdegM
        simpa [hstep_eq] using h1
      wram_exec * [hu14, h14_ne, hdim_eq, hneg_val, show ¬ N < st.len + st.len by omega]
      wram_call (bmUpdateJump_exec (shift := st.gap) (negCoef := -coef) hΔ0
        (natDegree_connPoly_le st) (natDegree_prevPoly_le st) hstL_le_M hLnext_le (by omega) hmod
        (hseq_fit.of_le (by omega)) hc_fit hfit_4 hfit_5 hdisj_c4 hdisj_c5 hdisj_45
        (hu1m.symm ▸ hC) (hu1m.symm ▸ hB) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by wram_simp) (by regs_frame))
        with u2 ⟨hu2_4, hu2_5, hu2_6, hu2_7, hu2_8, hu2_9, hu2_13, hu2_20, hC', hT', hmod2, hpres2⟩
      wram_exec *
      refine ⟨?_, ?_⟩
      · simp only [bmStepCost, ← hst, show connDisc s st.connPoly st.len N ≠ 0 from hΔ0,
          hjump, ↓reduceIte]
        omega
      · refine ⟨by omega, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, ?_,
          by wram_simp * [hstep_eq], by wram_simp * [hstep_eq], by wram_simp * [hstep_eq],
          by wram_simp * [hstep_eq], by wram_simp *, by wram_simp *, by wram_simp *,
          by wram_simp *, by wram_simp * [hstep_eq], ?_, ?_, ?_⟩
        · wram_simp *
          exact hbt.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)
        · rw [hconn_next]
          wram_simp *
          exact hC_sub_eq ▸ hC'
        · rw [hstep_eq]
          wram_simp *
          exact hT'
        · wram_simp *
          exact Modifies.trans_self hzm
            (Modifies.mono (Finset.union_subset Finset.subset_union_left hbt_sub) (hu1m ▸ hmod2))
    · have hstep_eq : ∃ q, bmRun (bmSeq M s) (N + 1) =
          { st with conn := q, gap := st.gap + 1 } := by
        rw [bmRun_succ, bmStep]
        dsimp only
        rw [← connDisc_bmRun_eq_dotCoeffs, ← hst, hdisc_eq, ite_eq_right hΔ0, ite_eq_right hjump]
        exact ⟨_, rfl⟩
      obtain ⟨q, hstep_eq⟩ := hstep_eq
      wram_exec * [hu14, h14_ne, hdim_eq, hneg_val, show N < st.len + st.len by omega]
      wram_call (bmUpdateNonJump_exec (shift := st.gap) (negCoef := -coef)
        (natDegree_prevPoly_le st) (by omega) hmod hc_fit hfit_4 hdisj_c4 (hu1m.symm ▸ hC)
        (hu1m.symm ▸ hB) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by wram_simp) (hseq_fit.of_le (by omega)))
        with u2 ⟨hu2_8, hC', hmod2, hpres2⟩
      wram_exec *
      refine ⟨?_, ?_⟩
      · simp only [bmStepCost, ← hst, show connDisc s st.connPoly st.len N ≠ 0 from hΔ0,
          hjump, ↓reduceIte]
        omega
      · refine ⟨by omega, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, ?_,
          by wram_simp * [hstep_eq], by wram_simp * [hstep_eq], by wram_simp * [hstep_eq],
          by wram_simp * [hstep_eq], by wram_simp *, by wram_simp *, by wram_simp *,
          by wram_simp *, by wram_simp * [hstep_eq], ?_, ?_, ?_⟩
        · wram_simp *
          exact hbt
        · rw [hconn_next]
          wram_simp *
          exact hC_sub_eq ▸ hC'
        · rw [hstep_eq]
          wram_simp *
          exact holdsPoly_frame hB
            (hdisj_c4.elim (fun h => Block.disj_left (by omega))
              (fun h => Block.disj_right (by omega))) (hu1m ▸ hmod2)
        · wram_simp *
          exact Modifies.trans_self hzm
            (Modifies.mono Finset.subset_union_left (hu1m ▸ hmod2))

/-- Execution specification for `berlekampMasseyCode`: synthesizes `revPoly h.natDegree h` at
`cBase` and returns `h.natDegree` in register `6` in at most
`(31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24` instructions. -/
theorem berlekampMasseyCode_exec {w M p seqBase cBase bBase tBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)}
    (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M) (hmod : Fits w (p * p + p + 4))
    (hseq_fit : Fits w (seqBase + 2 * M + 2)) (hc_fit : Fits w (cBase + M + 2))
    (hb_fit : Fits w (bBase + M + 2)) (ht_fit : Fits w (tBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    (hdisj_sc : seqBase + 2 * M ≤ cBase ∨ cBase + M + 1 ≤ seqBase)
    (hdisj_sb : seqBase + 2 * M ≤ bBase ∨ bBase + M + 1 ≤ seqBase)
    (hdisj_st : seqBase + 2 * M ≤ tBase ∨ tBase + M + 1 ≤ seqBase)
    {x : Data 21} (hseq : HoldsSeq seqBase (2 * M) p x.mem s)
    (hM : x.regs 0 = M) (hp : x.regs 1 = p)
    (hseq_reg : x.regs 2 = seqBase) (hc_reg : x.regs 3 = cBase)
    (hb_reg : x.regs 4 = bBase) (ht_reg : x.regs 5 = tBase) :
    ∃ y, ExecWithin w berlekampMasseyCode x y
        ((31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24) ∧
      y.regs 6 = h.natDegree ∧ HoldsPoly cBase h.natDegree p y.mem (revPoly h.natDegree h) ∧
      Modifies ((Block.mk cBase (M + 1)).footprint ∪
        ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)) x.mem y.mem := by
  obtain ⟨_, _, hfit_1⟩ := fits_mod_p_basics hmod
  obtain ⟨hmp, hs0, hlc⟩ := minpoly_eq_of_iff hmon hmin
  have hrec := bmRun_map_range_eq_revPoly_minpoly hs0 (n := 2 * M) (by omega)
  rw [hlc, hmp] at hrec
  let F : Finset ℕ := (Block.mk cBase (M + 1)).footprint ∪
    ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)
  have hseq_disj : ∀ a ∈ F, a < seqBase ∨ seqBase + 2 * M ≤ a := fun a ha => by
    simp only [F, Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
    rcases ha with h1 | h2 | h3 <;> omega
  -- Phase 1: zero-initialize the `C` buffer `[cBase, cBase + M]`.
  wram_exec [berlekampMasseyCode, hM, hc_reg]
  let P0 (pos : ℕ) (z : Data 21) : Prop :=
    cBase ≤ pos ∧ (∀ k < pos - cBase, z.mem (cBase + k) = 0) ∧ Modifies F x.mem z.mem
  wram_loop_count P0 limit (cBase + M + 1) cost 2 [hc_reg]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hzero, hzm⟩
    wram_exec [hpos]
    wram_simp [hpos]
    refine ⟨by omega, fun k hk => ?_, Modifies.trans_self hzm
      (Modifies.mono Finset.subset_union_left (Modifies.write_of_owns ⟨by omega, by omega⟩ _))⟩
    simp only [Data.write_mem, Data.havoc_mem]
    by_cases hkeq : cBase + k = pos
    · rw [hkeq]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hkeq]
      exact hzero k (by omega)
  -- Phase 2: run the `2 * M`-step outer Berlekamp–Massey loop under `BMStateInv`.
  · rintro r m - ⟨-, hzero0, hz0m⟩
    wram_exec [hc_reg, hb_reg]
    let μ (N : ℕ) : ℕ := ∑ k ∈ Finset.Ico N (2 * M), bmStepCost M s k
    refine WP.of_loop_potential_state (BMStateInv M seqBase cBase bBase tBase s x.mem) μ ?_
      (s := 0) ?_ ?_
    · rintro N z hI hc
      have hN_lt : N < 2 * M := by
        simpa only [Cond.holds_lt, hI.regN, hI.regTwoM] using hc
      obtain ⟨z', t, he, ht, hI'⟩ := bmOuterBody_exec hN_lt hmon hmin hdegM hmod hseq_fit hc_fit
        hb_fit ht_fit hdisj_cb hdisj_ct hdisj_bt (holdsSeq_frame hseq hseq_disj hI.modifies) hI
      refine ⟨N + 1, z', t, he, hI', ?_⟩
      dsimp only [μ]
      rw [Finset.sum_eq_sum_Ico_succ_bot hN_lt]
      omega
    · have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
      have hmod0 : Modifies F x.mem (Function.update (Function.update m cBase 1) bBase 1) :=
        Modifies.trans_self (Modifies.trans_self hz0m (Modifies.mono Finset.subset_union_left
          (Modifies.write_of_owns ⟨by omega, by omega⟩ _)))
          (Modifies.mono (Finset.subset_union_right.trans' Finset.subset_union_left)
            (Modifies.write_of_owns ⟨by omega, by omega⟩ _))
      have hC0_holds :
          HoldsPoly cBase M p (Function.update (Function.update m cBase 1) bBase 1) 1 :=
        ⟨by simp, fun j hj => by
          rw [Function.update_of_ne (by omega)]
          cases j with
          | zero => simp [h1val]
          | succ j' =>
            rw [Function.update_of_ne (by omega)]
            simp [Polynomial.coeff_one, hzero0 (j' + 1) (by omega)]⟩
      have hB0_holds :
          HoldsPoly bBase 0 p (Function.update (Function.update m cBase 1) bBase 1) 1 :=
        ⟨by simp, fun j hj => by
          obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
          simp [h1val]⟩
      refine ⟨Nat.zero_le _, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
        Or.inl ⟨by wram_simp *, by wram_simp *⟩,
        by wram_simp * [bmRun_zero, bmInit], by wram_simp * [bmRun_zero, bmInit],
        by wram_simp * [bmRun_zero, bmInit], by wram_simp * [bmRun_zero, bmInit, inv_one, h1val],
        by wram_simp *, ?_, by wram_simp *, by wram_simp *, by wram_simp * [bmRun_zero, bmInit],
        ?_, ?_, ?_⟩
      · wram_simp *
        omega
      · wram_simp * [bmRun_zero, connPoly_bmInit]
        exact hC0_holds
      · rw [bmRun_zero, prevPoly_bmInit]
        wram_simp * [bmInit]
        exact hB0_holds
      · wram_simp *
        exact hmod0
    · rintro N y hI hstop
      have hN_eq : N = 2 * M := by
        have hle := hI.step_le
        have h10 := hI.regN
        have h11 := hI.regTwoM
        simp only [Cond.holds_lt, h10, h11] at hstop
        omega
      subst hN_eq
      have hsum_bd := bmStepCost_sum_le hmon hmin hdegM
      refine ⟨?_, hI.regL.trans hrec.1,
        ⟨natDegree_revPoly_le h.natDegree h,
         fun j hj => hrec.2 ▸ hI.holdsC.coeff_mem j (hj.trans hdegM)⟩, hI.modifies⟩
      dsimp only [μ]
      rw [Nat.Ico_zero_eq_range]
      omega

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal
