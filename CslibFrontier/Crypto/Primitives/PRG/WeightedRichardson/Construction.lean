/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Basic
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.CayleyTower
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Richardson–INW weighted pseudorandom generator construction

Given a base weighted PRG `base : WeightedPRG (BitString s₀) Bool L` and a `d`-level
Boolean-cube Cayley expander tower `T : CayleyTower (s₀ + 2) m d` with `k ≤ 2 ^ d`, this module
constructs the expander-derandomized Richardson weighted pseudorandom generator
`WeightedPRG.richardsonINW hk base T` on seed space
`CutConfig L k × BitString (s₀ + 2 + 2 * m * d)`.

For each cutpoint configuration `cfg = ⟨j, f⟩` partitioning `[0, L)` into `j + 1 ≤ k` contiguous
intervals, the Cayley tower generates `2 ^ d` block seeds in `BitString (s₀ + 2)`. Each block seed
unpacks into a base seed, a fresh single-step coin bit, and a sign bit; interval `0` realizes the
preconditioner block `B_{0, f₀}`, while each subsequent interval `r > 0` realizes the exact
signed right-residual block `M_{a} * B_{a + 1, b} - B_{a, b}` in expectation. Combining the
layered Richardson contraction (`Matrix.sum_abs_intervalProd_sub_richardson_le`), the cutpoint-tuple
expansion (`Matrix.richardsonRight_layered_zero_last_eq_sum`), and the recursive signed
matrix-product INW bound (`sum_abs_cayleyTowerProd_sub_le`) yields exact row-`ℓ₁` error and
`L₁`-weight bounds.

## Main definitions

* `Cslib.Crypto.PRG.WeightedPRG.richardsonINW`: expander-derandomized Richardson error-reduction
  weighted PRG combining a base `WeightedPRG` with a `CayleyTower` and cutpoint configurations.

## Main results

* `Cslib.Crypto.PRG.WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le`: exact combined
  Richardson-truncation and Cayley-tower INW-mixing row-`ℓ₁` error bound on `[0, L)`.
* `Cslib.Crypto.PRG.WeightedPRG.l1Weight_richardsonINW_le`: explicit `L₁`-weight bound
  `card (CutConfig L k) * 2 ^ (k - 1) * Winf ^ k`.

## Implementation notes

`cutEndpointTo b f` generalizes the `j + 2` endpoints of a `CutTuple b.val j` to an arbitrary
upper layer `b : Fin (L + 1)`, so both the coordinate-to-interval map (`cutIntervalIdx_eq_of_mem`)
and the inductive identification of expected slot products with `Matrix.cutBlockProd`
(`expect_richardsonSlotMatrix_eq_cutBlockProd`) share the same endpoint reduction lemmas. All
internal block, slot, and cutpoint definitions remain `private`, exposing only
`WeightedPRG.richardsonINW` and its error and `L₁`-weight theorems.

## References

* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [E. Pyne and S. Vadhan, *Pseudodistributions That Beat All Pseudorandom
  Generators*][PyneVadhan2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.RotationMap Finset Matrix
open scoped BigOperators

/-! ### Block seed unpacking and cutpoint intervals -/

/-- Unpack a single-interval block seed `z : BitString (s₀ + 2)` into
`(baseSeed : BitString s₀, coin : Bool, sign : Bool)`. -/
private def blockSeedEquiv (s₀ : ℕ) : BitString (s₀ + 2) ≃ BitString s₀ × Bool × Bool :=
  (Fin.appendEquiv s₀ 2).symm.trans
    (Equiv.prodCongr (Equiv.refl _)
      { toFun := fun b => (b 0, b 1)
        invFun := fun p i => if i = 0 then p.fst else p.snd
        left_inv := fun b => funext fun i => by fin_cases i <;> rfl
        right_inv := fun p => by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [↓reduceIte, ite_eq_right h10] })

section CutEndpoints

variable {L j : ℕ}

/-- Endpoints of the `j + 1` contiguous intervals partitioning `[0, b)` defined by
`f : CutTuple b.val j`: index `0` is `0`, index `r` (`1 ≤ r ≤ j`) is `f (r - 1)`, and index
`j + 1` is `b`. -/
private def cutEndpointTo (b : Fin (L + 1)) (f : CutTuple b.val j) (r : Fin (j + 2)) :
    Fin (L + 1) :=
  if h0 : r.val = 0 then 0
  else if hj : r.val ≤ j then
    ⟨(f.val ⟨r.val - 1, by omega⟩).val, (f.val ⟨r.val - 1, by omega⟩).isLt.trans b.isLt⟩
  else b

/-- Endpoints of the `j + 1` contiguous intervals partitioning `[0, L)` defined by
`f : CutTuple L j`. -/
private abbrev cutEndpoint (f : CutTuple L j) (r : Fin (j + 2)) : Fin (L + 1) :=
  cutEndpointTo (Fin.last L) f r

private theorem cutEndpointTo_zero (b : Fin (L + 1)) (f : CutTuple b.val j) :
    cutEndpointTo b f 0 = 0 := by
  simp only [cutEndpointTo, Fin.val_zero, ↓reduceDIte]

private theorem cutEndpointTo_last (b : Fin (L + 1)) (f : CutTuple b.val j) :
    cutEndpointTo b f (Fin.last (j + 1)) = b := by
  simp only [cutEndpointTo, Fin.val_last, dite_eq_right (by omega : ¬ j + 1 = 0),
    dite_eq_right (by omega : ¬ j + 1 ≤ j)]

private theorem cutEndpointTo_of_pos_le (b : Fin (L + 1)) (f : CutTuple b.val j)
    {r : Fin (j + 2)} (h0 : r.val ≠ 0) (hj : r.val ≤ j) :
    cutEndpointTo b f r =
      ⟨(f.val ⟨r.val - 1, by omega⟩).val, (f.val ⟨r.val - 1, by omega⟩).isLt.trans b.isLt⟩ := by
  simp only [cutEndpointTo, dite_eq_right h0, dite_eq_left hj]

private theorem cutEndpointTo_castSucc_eq_cutInit (b : Fin (L + 1)) (f : CutTuple b.val (j + 1))
    (r : Fin (j + 2)) :
    cutEndpointTo b f r.castSucc =
      cutEndpointTo ⟨(f.val (Fin.last j)).val, (f.val (Fin.last j)).isLt.trans b.isLt⟩
        (cutInit f) r := by
  simp only [cutEndpointTo, Fin.val_castSucc, dite_eq_left (Nat.lt_succ_iff.mp r.isLt)]
  split_ifs with h0 hj
  · rfl
  · rfl
  · ext
    exact congrArg (fun k : Fin (j + 1) => (f.val k).val)
      (Fin.ext (Nat.sub_eq_of_eq_add (Nat.le_antisymm (Nat.lt_succ_iff.mp r.isLt) (not_le.mp hj))))

private theorem cutEndpoint_succ_le_succ (f : CutTuple L j) (r : Fin (j + 1)) :
    (cutEndpoint f r.castSucc).val ≤ (cutEndpoint f r.succ).val := by
  simp only [cutEndpoint, cutEndpointTo, Fin.val_castSucc, Fin.val_succ,
    dite_eq_right (Nat.succ_ne_zero r.val), dite_eq_left (Nat.lt_succ_iff.mp r.isLt)]
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceDIte, Fin.val_zero, Nat.zero_le]
  · simp only [dite_eq_right h0]
    split_ifs with hlt
    · exact (f.property (Fin.mk_lt_mk.mpr (by omega : r.val - 1 < r.val + 1 - 1))).le
    · exact (f.val _).isLt.le

/-- Unique interval index `r ∈ Fin (j + 1)` containing coordinate `i : Fin L`: the count of
cutpoints `f q ≤ i`. -/
private def cutIntervalIdx (f : CutTuple L j) (i : Fin L) : Fin (j + 1) :=
  ⟨#(Finset.univ.filter fun q : Fin j => f.val q ≤ i),
    Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩

private theorem cutIntervalIdx_eq_of_mem (f : CutTuple L j) (r : Fin (j + 1)) (i : Fin L)
    (hlo : (cutEndpoint f r.castSucc).val ≤ i.val) (hhi : i.val < (cutEndpoint f r.succ).val) :
    cutIntervalIdx f i = r := by
  dsimp only [cutEndpoint] at hlo hhi
  apply Fin.ext
  have hset : Finset.univ.filter (fun q : Fin j => f.val q ≤ i) =
      Finset.univ.filter (fun q : Fin j => q.val < r.val) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    refine ⟨fun hqi => by_contra fun hge => ?_, fun hqr => ?_⟩
    · have hrj : r.val < j := lt_of_le_of_lt (not_lt.mp hge) q.isLt
      rw [cutEndpointTo_of_pos_le (Fin.last L) f (r := r.succ) (by simp)
        (Nat.succ_le_of_lt hrj)] at hhi
      have hle := f.property.monotone (show (⟨r.val, hrj⟩ : Fin j) ≤ q from not_lt.mp hge)
      exact absurd (hle.trans hqi) (not_le.mpr (by simpa [Fin.val_succ] using hhi))
    · rw [cutEndpointTo_of_pos_le (Fin.last L) f (r := r.castSucc)
        (by simp only [Fin.val_castSucc]; omega) (Nat.lt_succ_iff.mp r.isLt)] at hlo
      exact (f.property.monotone
        (show q ≤ ⟨r.val - 1, by omega⟩ from Nat.le_sub_one_of_lt hqr)).trans hlo
  change #(Finset.univ.filter fun q : Fin j => f.val q ≤ i) = r.val
  rw [hset]
  rcases (Nat.lt_succ_iff.mp r.isLt).eq_or_lt with h | h
  · simp [h]
  · have hIio : Finset.univ.filter (fun q : Fin j => q.val < r.val) = Finset.Iio ⟨r.val, h⟩ := by
      ext q
      simp [Fin.lt_def]
    rw [hIio, Fin.card_Iio]

end CutEndpoints

/-! ### Single-interval Richardson blocks and their expectations -/

section BlockMatrices

variable {s₀ L : ℕ}

/-- Single-interval bit output of the Richardson block generator on `[a, b)` for block seed `z`.
At `isResidual = false`, outputs `base.gen y`. At `isResidual = true` (so `a < b`), if
`sign = true` outputs `coin` at position `a` and `base.gen y` on `(a, b)`; if `sign = false`,
outputs `base.gen y` on `[a, b)`. -/
private def richardsonBlockWord (base : WeightedPRG (BitString s₀) Bool L)
    (isResidual : Bool) (a : ℕ) (z : BitString (s₀ + 2)) : Fin L → Bool :=
  let (baseSeed, coin, sign) := blockSeedEquiv s₀ z
  if isResidual then
    if sign then
      fun i => if i.val = a then coin else base.gen baseSeed i
    else
      base.gen baseSeed
  else
    base.gen baseSeed

/-- Single-interval signed weight factor of the Richardson block generator on `[a, b)`. -/
private def richardsonBlockWeight (base : WeightedPRG (BitString s₀) Bool L)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) : ℝ :=
  let (baseSeed, _, sign) := blockSeedEquiv s₀ z
  if isResidual then
    if sign then
      if a + 1 = b then 2 else 2 * base.weight baseSeed
    else
      -2 * base.weight baseSeed
  else
    if a = b then 1 else base.weight baseSeed

/-- Single-interval random transition matrix on `[a, b)` driven by block seed `z`. -/
private noncomputable def richardsonBlockMatrix {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) : Matrix S S ℝ :=
  fun s t =>
    richardsonBlockWeight base isResidual a b z *
      if runInterval P a b s (richardsonBlockWord base isResidual a z) = t then 1 else 0

/-- Preconditioner `(a, b)` block `blockUpperBlock (base.intervalMatrix P) a b`. -/
private noncomputable def baseBlock {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (a b : Fin (L + 1)) : Matrix S S ℝ :=
  blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val) a b

private theorem baseBlock_self {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (a : Fin (L + 1)) :
    baseBlock base P a a = 1 := by
  simp only [baseBlock, blockUpperBlock, ↓reduceIte]

private theorem baseBlock_of_lt {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a < b) :
    baseBlock base P a b = base.intervalMatrix P a.val b.val := by
  simp only [baseBlock, blockUpperBlock, ite_eq_right (Fin.ne_of_lt hab), ite_eq_left hab]

/-- Right-residual `(a, b)` block `M_a * B_{a + 1, b} - B_{a, b}` for `a < b`, and `0`
otherwise. -/
private noncomputable def residualBlock {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (a b : Fin (L + 1)) : Matrix S S ℝ :=
  if h : a.val < b.val then
    stepMatrix P ⟨a.val, lt_of_lt_of_le h (Nat.lt_succ_iff.mp b.isLt)⟩ *
        baseBlock base P ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt⟩ b -
      baseBlock base P a b
  else 0

/-- Magnitude bound on a single-interval Richardson block weight. -/
private theorem abs_richardsonBlockWeight_le (base : WeightedPRG (BitString s₀) Bool L)
    {Winf : ℝ} (hWinf1 : 1 ≤ Winf) (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) :
    |richardsonBlockWeight base isResidual a b z| ≤ if isResidual then 2 * Winf else Winf := by
  have hw := hbaseW (blockSeedEquiv s₀ z).fst
  unfold richardsonBlockWeight
  cases isResidual <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
    (try simp only [abs_one, abs_mul, abs_neg, abs_two]) <;> linarith

/-- Row-`ℓ₁` norm of a single-interval random transition matrix is bounded by the magnitude of
its scalar weight. -/
private theorem sum_abs_richardsonBlockMatrix_le {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) (s : S) :
    ∑ t, |richardsonBlockMatrix base P isResidual a b z s t| ≤
      |richardsonBlockWeight base isResidual a b z| := by
  simp only [richardsonBlockMatrix, mul_ite, mul_one, mul_zero, apply_ite abs, abs_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_refl]

/-- Expectation of the interval-`0` block matrix (`isResidual = false`) equals `baseBlock`. -/
private theorem expect_richardsonBlockMatrix_base {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val ≤ b.val) (s t : S) :
    𝔼 z : BitString (s₀ + 2), richardsonBlockMatrix base P false a.val b.val z s t =
      baseBlock base P a b s t := by
  rw [Fintype.expect_equiv (blockSeedEquiv s₀) _
    (fun u => (if a.val = b.val then (1 : ℝ) else base.weight u.fst) *
      if runInterval P a.val b.val s (base.gen u.fst) = t then 1 else 0)
    (fun _ => by simp only [richardsonBlockMatrix, richardsonBlockWeight, richardsonBlockWord,
      Bool.false_eq_true, ↓reduceIte]),
    Fintype.expect_comp_fst (fun y => (if a.val = b.val then (1 : ℝ) else base.weight y) *
      if runInterval P a.val b.val s (base.gen y) = t then 1 else 0)]
  rcases hab.eq_or_lt with heq | hlt
  · obtain rfl : a = b := Fin.ext heq
    simp only [baseBlock_self, ↓reduceIte, one_mul, runInterval_self, Fintype.expect_const]
    rfl
  · simp only [baseBlock_of_lt base P (Fin.lt_def.mpr hlt), ite_eq_right hlt.ne]
    rfl

/-- Positive-sign branch of `expect_richardsonBlockMatrix_residual`: replacing coordinate `a` with
a fresh uniform coin bit produces `stepMatrix P a * baseBlock base P (a + 1) b`. -/
private theorem expect_richardsonBlockMatrix_residual_pos {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val < b.val) (s t : S) :
    (𝔼 y : BitString s₀, 𝔼 c : Bool,
      (if a.val + 1 = b.val then (1 : ℝ) else base.weight y) *
        if runInterval P a.val b.val s
          (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0) =
      (stepMatrix P ⟨a.val, lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩ *
        baseBlock base P ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt⟩ b) s t := by
  have haL : a.val < L := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)
  have hrun (y : BitString s₀) (c : Bool) :
      runInterval P a.val b.val s (fun i => if i.val = a.val then c else base.gen y i) =
        runInterval P (a.val + 1) b.val (P.step ⟨a.val, haL⟩ s c) (base.gen y) := by
    rw [← runInterval_comp P (Nat.le_succ a.val) hab (Nat.lt_succ_iff.mp b.isLt) s,
      runInterval_succ_right P le_rfl haL s, runInterval_self]
    simp only [↓reduceIte]
    exact runInterval_congr P _ fun i hi _ => ite_eq_right (by omega)
  simp_rw [hrun]
  rw [Finset.expect_comm]
  by_cases heq : a.val + 1 = b.val
  · rw [show (⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt⟩ : Fin (L + 1)) = b from
      Fin.ext heq, baseBlock_self, mul_one]
    simp only [heq, ↓reduceIte, one_mul, runInterval_self, Fintype.expect_const]
    rfl
  · rw [baseBlock_of_lt base P (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hab) heq), Matrix.mul_apply]
    simp only [ite_eq_right heq, stepMatrix, Finset.expect_mul, ← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun c _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl

/-- Expectation of a residual block matrix (`isResidual = true`, `a < b`) equals the exact
right-residual block `residualBlock base P a b`. -/
private theorem expect_richardsonBlockMatrix_residual {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val < b.val) (s t : S) :
    𝔼 z : BitString (s₀ + 2), richardsonBlockMatrix base P true a.val b.val z s t =
      residualBlock base P a b s t := by
  let posVal (y : BitString s₀) (c : Bool) : ℝ :=
    (if a.val + 1 = b.val then (1 : ℝ) else base.weight y) *
      if runInterval P a.val b.val s
        (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0
  let negVal (y : BitString s₀) : ℝ :=
    base.weight y * if runInterval P a.val b.val s (base.gen y) = t then 1 else 0
  rw [Fintype.expect_equiv (blockSeedEquiv s₀) _
    (fun (y, c, σ) => if σ then 2 * posVal y c else -(2 * negVal y))
    (fun _ => by
      simp only [richardsonBlockMatrix, richardsonBlockWeight, richardsonBlockWord, posVal, negVal,
        ↓reduceIte]
      split_ifs <;> ring)]
  have havg (y : BitString s₀) (c : Bool) :
      (𝔼 σ : Bool, if σ then 2 * posVal y c else -(2 * negVal y)) = posVal y c - negVal y := by
    simp only [Fintype.expect_bool, Bool.false_eq_true, ↓reduceIte]; ring
  simp only [Fintype.expect_prod_type, havg, Finset.expect_sub_distrib, Fintype.expect_const]
  rw [expect_richardsonBlockMatrix_residual_pos base P hab s t,
    show (𝔼 y, negVal y) = baseBlock base P a b s t from by
      rw [baseBlock_of_lt base P (Fin.lt_def.mpr hab)]
      rfl]
  simp only [residualBlock, dite_eq_left hab, Matrix.sub_apply]

end BlockMatrices

/-! ### The Richardson–INW WPRG and its slot-matrix factorization -/

section RichardsonINW

variable {s₀ L k m d : ℕ}

/-- Combined length-`L` output word assembled from a cutpoint configuration `cfg = ⟨j, f⟩` and a
tuple of `2 ^ d` block seeds `zs` (with `k ≤ 2 ^ d`). -/
private def richardsonCombinedWord (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) : Fin L → Bool :=
  fun i =>
    let r := cutIntervalIdx cfg.snd i
    let q : Fin (2 ^ d) :=
      ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩
    richardsonBlockWord base (decide (0 < r.val)) (cutEndpoint cfg.snd r.castSucc).val (zs q) i

/-- Combined scalar weight for a cutpoint configuration `cfg = ⟨j, f⟩` and `2 ^ d` block seeds `zs`,
scaled by `Fintype.card (CutConfig L k)` so averaging over `cfg` realizes the sum over all
cutpoint configurations. -/
private def richardsonCombinedWeight (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) : ℝ :=
  (Fintype.card (CutConfig L k) : ℝ) *
    ∏ r : Fin (cfg.fst.val + 1),
      richardsonBlockWeight base (decide (0 < r.val))
        (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
        (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)

/-- **The Richardson–INW weighted pseudorandom generator**: combines a base `WeightedPRG` on
`BitString s₀` with a `d`-level `CayleyTower` on `BitString (s₀ + 2)` and cutpoint configurations
of size `< k ≤ 2 ^ d`. -/
def WeightedPRG.richardsonINW (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d) :
    WeightedPRG (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) Bool L where
  gen p := richardsonCombinedWord hk base p.fst (cayleyTowerEval T p.snd)
  weight p := richardsonCombinedWeight hk base p.fst (cayleyTowerEval T p.snd)

/-- Slot-`q` matrix factor of a cutpoint configuration `cfg` on `P`: active intervals `q ≤ j` use
`richardsonBlockMatrix`, and padding slots `q > j` use the identity matrix `1`. -/
private noncomputable def richardsonSlotMatrix {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (q : Fin (2 ^ d)) (z : BitString (s₀ + 2)) : Matrix S S ℝ :=
  if hq : q.val < cfg.fst.val + 1 then
    let r : Fin (cfg.fst.val + 1) := ⟨q.val, hq⟩
    richardsonBlockMatrix base P (decide (0 < r.val))
      (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val z
  else 1

/-- Active-prefix factorization of the Richardson slot-matrix product for `n ≤ cfg.fst + 1`. -/
private theorem finMatProd_richardsonSlotMatrix_prefix {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) (s : S) :
    ∀ (n : ℕ) (hn : n ≤ cfg.fst.val + 1) (t : S),
      finMatProd (fun q : Fin n =>
          richardsonSlotMatrix base P cfg
            ⟨q.val, q.isLt.trans_le (hn.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩
            (zs ⟨q.val,
              q.isLt.trans_le (hn.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩)) s t =
        (∏ r : Fin n,
          richardsonBlockWeight base (decide (0 < r.val))
            (cutEndpoint cfg.snd ⟨r.val, by omega⟩).val
            (cutEndpoint cfg.snd ⟨r.val + 1, by omega⟩).val
            (zs ⟨r.val,
              r.isLt.trans_le (hn.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩)) *
          (if runInterval P 0 (cutEndpoint cfg.snd ⟨n, by omega⟩).val s
              (richardsonCombinedWord hk base cfg zs) = t then (1 : ℝ) else 0)
  | 0, _, t => by
    rw [finMatProd_zero, Fintype.prod_empty, one_mul,
      show (cutEndpoint cfg.snd ⟨0, by omega⟩).val = 0 from
        congrArg Fin.val (cutEndpointTo_zero (Fin.last L) cfg.snd), runInterval_self]
    rfl
  | n + 1, hn, t => by
    let r : Fin (cfg.fst.val + 1) := ⟨n, hn⟩
    let u₀ := runInterval P 0 (cutEndpoint cfg.snd r.castSucc).val s
      (richardsonCombinedWord hk base cfg zs)
    rw [finMatProd_succ, Matrix.mul_apply]
    simp only [Fin.val_castSucc]
    rw [Finset.sum_eq_single u₀]
    · have hlt : n < cfg.fst.val + 1 := hn
      rw [finMatProd_richardsonSlotMatrix_prefix hk base P cfg zs s n (Nat.le_of_succ_le hn) u₀]
      simp only [richardsonSlotMatrix, Fin.val_last, dite_eq_left hlt, richardsonBlockMatrix,
        u₀, r, Fin.castSucc_mk, ↓reduceIte, mul_one, Fin.prod_univ_castSucc, Fin.val_castSucc,
        ← mul_assoc]
      have hrun :
          runInterval P (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val u₀
            (richardsonBlockWord base (decide (0 < r.val)) (cutEndpoint cfg.snd r.castSucc).val
              (zs ⟨n, Nat.lt_of_lt_of_le hlt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)) =
          runInterval P 0 (cutEndpoint cfg.snd r.succ).val s
            (richardsonCombinedWord hk base cfg zs) :=
        (runInterval_congr P u₀ fun i hlo hhi => by
          simp only [richardsonCombinedWord, cutIntervalIdx_eq_of_mem cfg.snd r i hlo hhi]
          rfl).trans
          (runInterval_comp P (Nat.zero_le _) (cutEndpoint_succ_le_succ cfg.snd r)
            (Nat.lt_succ_iff.mp (cutEndpoint cfg.snd r.succ).isLt) s _)
      simp only [u₀, r, Fin.castSucc_mk, Fin.succ_mk] at hrun
      simp only [Fin.succ_mk, hrun]
    · intro u _ hu
      rw [finMatProd_richardsonSlotMatrix_prefix hk base P cfg zs s n (Nat.le_of_succ_le hn) u]
      simp only [u₀, r, Fin.castSucc_mk] at hu
      rw [ite_eq_right (Ne.symm hu), mul_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h

/-- Exact matrix-product factorization of the weighted indicator of `richardsonCombinedWord` across
the `2 ^ d` slots. -/
private theorem richardsonCombined_eq_finMatProd {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) (s t : S) :
    (∏ r : Fin (cfg.fst.val + 1),
        richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)) *
      (if runInterval P 0 L s (richardsonCombinedWord hk base cfg zs) = t then (1 : ℝ) else 0) =
      finMatProd (fun q : Fin (2 ^ d) => richardsonSlotMatrix base P cfg q (zs q)) s t := by
  have hkn : cfg.fst.val + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)
  rw [finMatProd_eq_take_of_eq_one hkn _ fun q hq => by
      simp only [richardsonSlotMatrix, dite_eq_right (not_lt.mpr hq)],
    finMatProd_richardsonSlotMatrix_prefix hk base P cfg zs s (cfg.fst.val + 1) le_rfl t,
    show (cutEndpoint cfg.snd ⟨cfg.fst.val + 1, by omega⟩).val = L from
      congrArg Fin.val (cutEndpointTo_last (Fin.last L) cfg.snd)]
  rfl

/-- Inductive core of `expect_richardsonSlotMatrix_eq_cutBlockProd`: the expected block product
over a `CutTuple b.val j` equals `Matrix.cutBlockProd`. -/
private theorem finMatProd_expect_block_eq_cutBlockProd {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool) :
    ∀ (j : ℕ) (b : Fin (L + 1)) (f : CutTuple b.val j),
      finMatProd (fun r : Fin (j + 1) =>
          expectMatrix fun z : BitString (s₀ + 2) =>
            richardsonBlockMatrix base P (decide (0 < r.val))
              (cutEndpointTo b f r.castSucc).val (cutEndpointTo b f r.succ).val z) =
        cutBlockProd L (baseBlock base P) (residualBlock base P) b f
  | 0, b, f => by
    rw [finMatProd_succ, finMatProd_zero, Matrix.one_mul]
    ext s t
    rw [expectMatrix_apply, show (Fin.last 0).castSucc = 0 from rfl, Fin.succ_last,
      cutEndpointTo_zero, cutEndpointTo_last]
    exact expect_richardsonBlockMatrix_base base P (Nat.zero_le _) s t
  | j + 1, b, f => by
    let c : Fin (L + 1) := ⟨(f.val (Fin.last j)).val, (f.val (Fin.last j)).isLt.trans b.isLt⟩
    rw [finMatProd_succ, cutBlockProd]
    dsimp only
    rw [← finMatProd_expect_block_eq_cutBlockProd base P j c (cutInit f)]
    refine congrArg₂ (· * ·) (finMatProd_congr rfl _ _ fun r => by
      ext x y
      simp only [expectMatrix_apply, Fin.val_castSucc, Fin.eta,
        show cutEndpointTo b f r.castSucc.succ = cutEndpointTo b f r.succ.castSucc from rfl,
        cutEndpointTo_castSucc_eq_cutInit]
      rfl) ?_
    ext s t
    rw [expectMatrix_apply, show decide (0 < (Fin.last (j + 1)).val) = true by simp,
      cutEndpointTo_castSucc_eq_cutInit, Fin.succ_last, cutEndpointTo_last, cutEndpointTo_last]
    exact expect_richardsonBlockMatrix_residual base P (f.val (Fin.last j)).isLt s t

/-- The expected slot matrix product of `cfg = ⟨j, f⟩` equals `Matrix.cutBlockProd` along `f`. -/
private theorem expect_richardsonSlotMatrix_eq_cutBlockProd {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) :
    finMatProd (fun q : Fin (2 ^ d) => expectMatrix (richardsonSlotMatrix base P cfg q)) =
      cutBlockProd L (baseBlock base P) (residualBlock base P) (Fin.last L) cfg.snd := by
  have hkn : cfg.fst.val + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)
  rw [finMatProd_eq_take_of_eq_one hkn _ fun q hq => by
      ext x y
      simp only [expectMatrix_apply, richardsonSlotMatrix, dite_eq_right (not_lt.mpr hq),
        Fintype.expect_const],
    ← finMatProd_expect_block_eq_cutBlockProd base P cfg.fst.val (Fin.last L) cfg.snd]
  exact finMatProd_congr rfl _ _ fun r => by
    ext x y
    simp only [expectMatrix_apply, richardsonSlotMatrix, dite_eq_left r.isLt]

/-- Product bound for `n + 1 ≤ k` Richardson block weights (`W` at `0`, `2 * W` for `r > 0`). -/
private theorem prod_block_weight_bound {n k : ℕ} (hnk : n < k) {W : ℝ} (hW : 1 ≤ W) :
    ∏ r : Fin (n + 1), (if decide (0 < r.val) then 2 * W else W) ≤ (2 : ℝ) ^ (k - 1) * W ^ k := by
  have heq :
      ∏ r : Fin (n + 1), (if decide (0 < r.val) then 2 * W else W) = (2 : ℝ) ^ n * W ^ (n + 1) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      Fin.val_succ, Nat.succ_pos, decide_true, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [mul_pow, pow_succ']
    ring
  rw [heq]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.le_sub_one_of_lt hnk))
    (pow_le_pow_right₀ hW hnk) (by positivity) (by positivity)

/-- Single-configuration INW mixing error bound for `richardsonSlotMatrix`. -/
private theorem sum_abs_richardsonSlotMatrix_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf lam : ℝ} (hWinf1 : 1 ≤ Winf) (hlam : 0 ≤ lam)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (P : ReadOnceProgram L S Bool) (cfg : CutConfig L k) (s : S) :
    ∑ t : S, |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        finMatProd (fun q => richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
        finMatProd (fun q : Fin (2 ^ d) =>
          expectMatrix (richardsonSlotMatrix base P cfg q)) s t| ≤
      ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  let g (i : ℕ) : ℝ := if decide (0 < i) then 2 * Winf else Winf
  let α : Fin (2 ^ d) → ℝ := fun q => if q.val < cfg.fst.val + 1 then g q.val else 1
  have hα_nn (q : Fin (2 ^ d)) : 0 ≤ α q := by
    dsimp only [α, g]
    split_ifs <;> linarith
  have hF_bd (q : Fin (2 ^ d)) (z : BitString (s₀ + 2)) (x : S) :
      ∑ y, |richardsonSlotMatrix base P cfg q z x y| ≤ α q := by
    dsimp only [richardsonSlotMatrix, α]
    split_ifs with hq
    · exact (sum_abs_richardsonBlockMatrix_le base P _ _ _ z x).trans
        (abs_richardsonBlockWeight_le base hWinf1 hbaseW _ _ _ z)
    · rw [sum_abs_one_apply]
  have hprod_le : ∏ q : Fin (2 ^ d), α q ≤ (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    have hsplit : 2 ^ d = cfg.fst.val + 1 + (2 ^ d - (cfg.fst.val + 1)) :=
      (Nat.add_sub_of_le (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))).symm
    rw [Fintype.prod_equiv (finCongr hsplit) α (fun q => α ((finCongr hsplit).symm q))
        (fun q => congrArg α (Equiv.symm_apply_apply _ q).symm), Fin.prod_univ_add]
    have h1 (i : Fin (cfg.fst.val + 1)) :
        α ((finCongr hsplit).symm (Fin.castAdd _ i)) =
          if decide (0 < i.val) then 2 * Winf else Winf :=
      ite_eq_left i.isLt
    have h2 (i : Fin (2 ^ d - (cfg.fst.val + 1))) :
        α ((finCongr hsplit).symm (Fin.natAdd _ i)) = 1 :=
      ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))
    simp only [h1, h2, Finset.prod_const_one, mul_one]
    exact prod_block_weight_bound cfg.fst.isLt hWinf1
  refine (sum_abs_cayleyTowerProd_sub_le T hlam hT _ α hα_nn hF_bd s).trans ?_
  have hpow : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod_le
    (by positivity : 0 ≤ ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S))

private theorem nonempty_cutConfig {L k : ℕ} (hk1 : 1 ≤ k) : Nonempty (CutConfig L k) :=
  ⟨⟨⟨0, hk1⟩, ⟨Fin.elim0, fun i => i.elim0⟩⟩⟩

/-- Decomposing the `[0, L)` interval matrix of `base.richardsonINW hk T` as a sum over
cutpoint configurations of Cayley-tower-averaged slot-matrix products. -/
private theorem intervalMatrix_richardsonINW_eq_sum {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    (P : ReadOnceProgram L S Bool) (s t : S) :
    (base.richardsonINW hk T).intervalMatrix P 0 L s t =
      ∑ cfg : CutConfig L k, 𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        finMatProd (fun q : Fin (2 ^ d) =>
          richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t := by
  have : Nonempty (CutConfig L k) := nonempty_cutConfig hk1
  have hcard : (Fintype.card (CutConfig L k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [WeightedPRG.intervalMatrix, WeightedPRG.expect, Fintype.expect_prod_type]
  simp only [WeightedPRG.richardsonINW, richardsonCombinedWeight, mul_assoc, ← Finset.mul_expect]
  rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard]
  exact Finset.sum_congr rfl fun cfg _ => Finset.expect_congr rfl fun v _ =>
    richardsonCombined_eq_finMatProd hk base P cfg (cayleyTowerEval T v) s t

/-- The `(0, L)` block of the `k`-step layered Richardson iterate for `P` preconditioned by
`base`. -/
private noncomputable abbrev richardsonTargetBlock {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool) (k : ℕ) :
    Matrix S S ℝ :=
  fun x y =>
    richardsonRight (1 - layeredStepMatrix (stepMatrix P))
      (blockUpperMatrix (L := L) (fun a b => base.intervalMatrix P a.val b.val))
      k (0, x) (Fin.last L, y)

/-- INW derandomization error between `(base.richardsonINW hk T).intervalMatrix P 0 L` and the
exact `k`-step layered Richardson iterate `richardsonTargetBlock base P k`. -/
private theorem sum_abs_intervalMatrix_richardsonINW_sub_richardsonRight_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf lam : ℝ} (hWinf1 : 1 ≤ Winf)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (P : ReadOnceProgram L S Bool) (s : S) :
    ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
        richardsonTargetBlock base P k s t| ≤
      (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
        (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  have hrk (t : S) : richardsonTargetBlock base P k s t =
      ∑ cfg : CutConfig L k,
        finMatProd (fun q : Fin (2 ^ d) =>
          expectMatrix (richardsonSlotMatrix base P cfg q)) s t := by
    rw [richardsonTargetBlock, richardsonRight_layered_zero_last_eq_sum]
    exact Finset.sum_congr rfl fun cfg _ =>
      congrArg (fun M : Matrix S S ℝ => M s t)
        (expect_richardsonSlotMatrix_eq_cutBlockProd hk base P cfg).symm
  have hcfg (cfg : CutConfig L k) :
      ∑ t : S, |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
          finMatProd (fun q : Fin (2 ^ d) =>
            richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
        finMatProd (fun q : Fin (2 ^ d) =>
          expectMatrix (richardsonSlotMatrix base P cfg q)) s t| ≤
      ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa only [pow_zero, sub_self, zero_mul] using
        sum_abs_richardsonSlotMatrix_sub_le hk base T hWinf1 (le_refl 0) hbaseW
          (fun r => r.elim0) P cfg s
    · exact sum_abs_richardsonSlotMatrix_sub_le hk base T hWinf1
        ((cubeCayley (T ⟨0, hd⟩)).spectralExpansion_nonneg.trans (hT ⟨0, hd⟩)) hbaseW hT P cfg s
  calc ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
          richardsonTargetBlock base P k s t|
      ≤ ∑ t : S, ∑ cfg : CutConfig L k,
          |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
              finMatProd (fun q : Fin (2 ^ d) =>
                richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
            finMatProd (fun q : Fin (2 ^ d) =>
              expectMatrix (richardsonSlotMatrix base P cfg q)) s t| :=
        Finset.sum_le_sum fun t _ => by
          rw [intervalMatrix_richardsonINW_eq_sum hk1 hk base T P s t, hrk t,
            ← Finset.sum_sub_distrib]
          exact abs_sum_le_sum_abs _ _
    _ = ∑ cfg : CutConfig L k, ∑ t : S, _ := Finset.sum_comm
    _ ≤ ∑ _cfg : CutConfig L k, _ := Finset.sum_le_sum fun cfg _ => hcfg cfg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Exact error theorem for `WeightedPRG.richardsonINW`**:
for any base `WeightedPRG (BitString s₀) Bool L` with pointwise weight bound `Winf ≥ 1` and ROBP
error `δ₀ ≥ 0`, and any `d`-level `CayleyTower` (`k ≤ 2 ^ d`) with spectral expansion `≤ lam`,
every row of `(base.richardsonINW hk T).intervalMatrix P 0 L - intervalProd (stepMatrix P) 0 L`
has `ℓ₁`-norm at most
`(4 * L * δ₀) ^ k + card (CutConfig L k) * (2 ^ d - 1) * lam * √|S| * 2 ^ (k - 1) * Winf ^ k`. -/
theorem WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {δ₀ Winf lam : ℝ} (hWinf1 : 1 ≤ Winf)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (hbaseFool : ∀ Q : ReadOnceProgram L S Bool, base.FoolsProgram Q δ₀)
    (P : ReadOnceProgram L S Bool) (s : S) :
    ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
        intervalProd (stepMatrix P) 0 L s t| ≤
      (4 * L * δ₀) ^ k +
        (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  let Rk := richardsonTargetBlock base P k
  have hrich : ∑ t : S, |Rk s t - intervalProd (stepMatrix P) 0 L s t| ≤ (4 * L * δ₀) ^ k := by
    simp_rw [abs_sub_comm (Rk s _)]
    have h := sum_abs_intervalProd_sub_richardson_le (M := stepMatrix P)
      (P := fun a b => base.intervalMatrix P a.val b.val) (ε₀ := 2 * δ₀)
      (stepMatrix_nonneg P) (fun i x => (sum_stepMatrix_eq_one P i x).le)
      (fun a b hab x => base.sum_abs_intervalMatrix_sub_le P hbaseFool hab.le
        (Nat.lt_succ_iff.mp b.isLt) x) k (a := 0) (b := Fin.last L) (Nat.zero_le L) s
    simpa only [Fin.val_zero, Fin.val_last,
      show 2 * (L : ℝ) * (2 * δ₀) = 4 * L * δ₀ by ring] using h
  have hinw := sum_abs_intervalMatrix_richardsonINW_sub_richardsonRight_le hk1 hk base T
    hWinf1 hbaseW hT P s
  have htri : ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
        intervalProd (stepMatrix P) 0 L s t| ≤
      (∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t|) +
        ∑ t : S, |Rk s t - intervalProd (stepMatrix P) 0 L s t| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  linarith

/-- Explicit `L₁`-weight bound for `WeightedPRG.richardsonINW`:
`l1Weight ≤ (Fintype.card (CutConfig L k) : ℝ) * 2 ^ (k - 1) * Winf ^ k`. -/
theorem WeightedPRG.l1Weight_richardsonINW_le (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf : ℝ} (hWinf1 : 1 ≤ Winf) (hbaseW : ∀ y, |base.weight y| ≤ Winf) :
    (base.richardsonINW hk T).l1Weight ≤
      (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  have : Nonempty (CutConfig L k) := nonempty_cutConfig hk1
  refine (Finset.expect_le_expect fun ⟨cfg, v⟩ _ => ?_).trans_eq (Fintype.expect_const _)
  simp only [richardsonINW, richardsonCombinedWeight, abs_mul, Finset.abs_prod,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ =>
      abs_richardsonBlockWeight_le base hWinf1 hbaseW _ _ _ _).trans
      (prod_block_weight_bound cfg.fst.isLt hWinf1))
    (Nat.cast_nonneg _)

end RichardsonINW

end Cslib.Crypto.PRG
