/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Layout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul.Spec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul.Tables
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-stage batched Schönhage `MultiTapeTM` algorithm for rectangular matrix multiplication

Implements `fastMatMul` realizing `Schonhage.DenseRect` on native multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInOWithOutput`) inside the `fastBox` complexity envelope, proves
exact
agreement `fastMatMul_eq_rectMatMul`, and proves `fastLen_le_of_regime` bounding the dense-regime
work by `O((N^2 + |A| + |B| + 1) * fastWidth)`.

Consumed by `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul`.

## Main definitions

* `Turing.MultiTapeTM.fastMatMul`: five-stage batched Schönhage rectangular matrix multiplication.
* `Turing.MultiTapeTM.fastLen`, `.fastWidth`, `.fastBox`: dominant array length, scalar bit-width,
  and `linearPolyBox` envelope for `fastMatMul`.

## Main results

* `Turing.MultiTapeTM.fastMatMul_eq_rectMatMul`: exact functional agreement with `rectMatMul`.
* `Turing.MultiTapeTM.fastLen_le_of_regime`: near-quadratic length bound in the dense regime
  `(4 ^ Nat.clog 4 (max 1 D)) ^ 9 ≤ N`.
* `Turing.MultiTapeTM.computableInO_fastMatMul`: native `MultiTapeTM` `ComputableInOWithOutput`
  certificate
  for `fastMatMul` in the `fastBox` envelope.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
open ComputableInPolyTime

/-! ### 1. Five-stage batched Schönhage pipeline and exact correctness -/

private def fastLookupTab (inp : RectMatMulInput) : List ℕ :=
  let p := fastParamsOf inp.N inp.D
  maskScan false p.L p.m p.K0sq 0 (List.range p.pow2)

private def fastSelMasks (inp : RectMatMulInput) : List ℕ :=
  let p := fastParamsOf inp.N inp.D
  maskScan true p.L p.m p.K0sq 0 (List.range p.pow2)

private def fastIdxQ (inp : RectMatMulInput) : List (ℕ × ℕ) :=
  let p := fastParamsOf inp.N inp.D
  let idx7 := List.range (p.pow7 * p.T)
  let qList := (idx7.map fun idx => (BandDigits.parts p.L (idx % p.pow7)).mask).map
    fun c => (fastLookupTab inp).getD c 0
  List.zipWith Prod.mk idx7 qList

private def fastFlatBand (rightSide : Bool) (inp : RectMatMulInput) : List ℤ :=
  let p := fastParamsOf inp.N inp.D
  let src := if rightSide then inp.B else inp.A
  ((fastIdxQ inp).map fun iq => bandQueryAddr p rightSide src.length iq.1 iq.2).map
    fun addr => src.getD addr 0

private def fastEncBand (rightSide : Bool) (inp : RectMatMulInput) : List ℤ :=
  let L := (fastParamsOf inp.N inp.D).L
  if rightSide then encodeBandB L (fastFlatBand true inp)
  else encodeBandA L (fastFlatBand false inp)

private def fastLeafProd (inp : RectMatMulInput) : List ℤ :=
  let p := fastParamsOf inp.N inp.D
  let pRange := List.range (p.pow10 * (p.T * p.T))
  let valsEA := (pRange.map fun idx => (idx / p.pow10) / p.T + p.T * (idx % p.pow10)).map
    fun addr => (fastEncBand false inp).getD addr 0
  let valsEB := (pRange.map fun idx => (idx / p.pow10) % p.T + p.T * (idx % p.pow10)).map
    fun addr => (fastEncBand true inp).getD addr 0
  List.zipWith (· * ·) valsEA valsEB

private def fastOutAddrs (inp : RectMatMulInput) : List ℕ :=
  let p := fastParamsOf inp.N inp.D
  let outRange := List.range (p.N * p.N)
  let outMasks := (outRange.map fun idx =>
      (((idx / p.N) / p.N0v) % p.K0v) * p.K0v + (((idx % p.N) / p.N0v) % p.K0v)).map
    fun r => (fastSelMasks inp).getD r 0
  (List.zipWith Prod.mk outRange outMasks).map fun im =>
    let i := im.1 / p.N
    let j := im.1 % p.N
    let β := i / p.bandSz
    let β' := j / p.bandSz
    (β * p.T + β') + (p.T * p.T) * QueryDigits.pack p.L im.2 (i % p.N0v) (j % p.N0v)

/-- Five-stage batched Schönhage implementation of `rectMatMul`. -/
def fastMatMul (inp : RectMatMulInput) : List ℤ :=
  let p := fastParamsOf inp.N inp.D
  let decC := decodeBandC p.L (fastLeafProd inp)
  (fastOutAddrs inp).map fun addr => decC.getD addr 0

private theorem bandQueryAddr_getD_eq (inp : RectMatMulInput) (rightSide : Bool)
    (β : ℕ) (a : Fin (7 ^ (fastParamsOf inp.N inp.D).L)) :
    let p := fastParamsOf inp.N inp.D
    let matA (i k : ℕ) : ℤ := if k < inp.D then inp.A.getD (i * inp.D + k) 0 else 0
    let matB (j k : ℕ) : ℤ := if k < inp.D then inp.B.getD (k * inp.N + j) 0 else 0
    let q := MaskTable.lookup p.L p.m (BandDigits.parts p.L a.val).mask
    let idx := a.val + p.pow7 * β
    (if rightSide then inp.B else inp.A).getD
        (bandQueryAddr p rightSide (if rightSide then inp.B else inp.A).length idx q) 0 =
      BandDigits.bandValue p.L p.m inp.N β rightSide (if rightSide then matB else matA) a.val := by
  intro p matA matB q idx
  have ha : a.val < p.pow7 := a.isLt
  have hpos7 : 0 < p.pow7 := Nat.pow_pos (by decide : 0 < 7)
  have hdiv : idx / p.pow7 = β := by
    dsimp only [idx]
    rw [Nat.add_mul_div_left _ _ hpos7, Nat.div_eq_of_lt ha, zero_add]
  have hmod : idx % p.pow7 = a.val := by
    dsimp only [idx]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hN0 : p.N0v = N0 p.L p.m := (N0_ten_mul p.m).symm
  have hK0 : p.K0v = K0 p.L p.m := rfl
  have hN : p.N = inp.N := rfl
  have hD : p.D = inp.D := rfl
  dsimp only [bandQueryAddr, BandDigits.bandValue]
  rw [hdiv, hmod, hN0, hK0, hN, hD]
  dsimp only [q]
  by_cases hq : MaskTable.lookup p.L p.m (BandDigits.parts p.L a.val).mask = 0
  · cases rightSide <;> simp [hq, List.getD_eq_getElem?_getD]
  · cases rightSide
    · simp only [Bool.false_eq_true, ↓reduceIte, hq]
      by_cases hout : (β * K0 p.L p.m +
          (MaskTable.lookup p.L p.m (BandDigits.parts p.L a.val).mask - 1) / K0 p.L p.m) *
          N0 p.L p.m + (BandDigits.parts p.L a.val).outer < inp.N <;>
      by_cases hin : (BandDigits.parts p.L a.val).inner < inp.D <;>
      simp [matA, hout, hin, List.getD_eq_getElem?_getD]
    · simp only [↓reduceIte, hq]
      by_cases hout : (β * K0 p.L p.m +
          (MaskTable.lookup p.L p.m (BandDigits.parts p.L a.val).mask - 1) % K0 p.L p.m) *
          N0 p.L p.m + (BandDigits.parts p.L a.val).outer < inp.N <;>
      by_cases hin : (BandDigits.parts p.L a.val).inner < inp.D <;>
      simp [matB, hout, hin, List.getD_eq_getElem?_getD]

private theorem fastFlatBand_getElem? (rightSide : Bool) (inp : RectMatMulInput)
    {β : ℕ} (hβ : β < (fastParamsOf inp.N inp.D).T)
    (a : Fin (7 ^ (fastParamsOf inp.N inp.D).L)) :
    let p := fastParamsOf inp.N inp.D
    let matA (i k : ℕ) : ℤ := if k < inp.D then inp.A.getD (i * inp.D + k) 0 else 0
    let matB (j k : ℕ) : ℤ := if k < inp.D then inp.B.getD (k * inp.N + j) 0 else 0
    (fastFlatBand rightSide inp)[a.val + 7 ^ p.L * β]? =
      some (BandDigits.bandValue p.L p.m inp.N β rightSide
        (if rightSide then matB else matA) a.val) := by
  intro p matA matB
  have hlt : a.val + 7 ^ p.L * β < p.pow7 * p.T := by
    have hp7 : p.pow7 = 7 ^ p.L := rfl
    rw [hp7]
    calc a.val + 7 ^ p.L * β < 7 ^ p.L + 7 ^ p.L * β := Nat.add_lt_add_right a.isLt _
      _ = 7 ^ p.L * (β + 1) := by ring
      _ ≤ 7 ^ p.L * p.T := Nat.mul_le_mul_left _ hβ
  have hmod : (a.val + 7 ^ p.L * β) % p.pow7 = a.val := by
    have hp7 : p.pow7 = 7 ^ p.L := rfl
    rw [hp7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  have hlook : (fastLookupTab inp)[(BandDigits.parts p.L a.val).mask]? =
      some (MaskTable.lookup p.L p.m (BandDigits.parts p.L a.val).mask) :=
    maskScan_false_getElem? p.L p.m _ (BandDigits.parts_bounds p.L a.val).1
  rw [fastFlatBand, List.getElem?_map, List.getElem?_map, fastIdxQ, List.getElem?_zipWith,
    List.getElem?_range hlt, List.getElem?_map, List.getElem?_map, List.getElem?_range hlt]
  dsimp only [Option.map, Option.map₂]
  dsimp only [p] at hlook
  rw [hmod, List.getD_eq_getElem?_getD (l := fastLookupTab inp), hlook, Option.getD_some]
  exact congrArg some (bandQueryAddr_getD_eq inp rightSide β a)

private theorem fastLeafProd_getElem? (inp : RectMatMulInput)
    {β β' : ℕ} (hβ : β < (fastParamsOf inp.N inp.D).T) (hβ' : β' < (fastParamsOf inp.N inp.D).T)
    (q : Fin (10 ^ (fastParamsOf inp.N inp.D).L)) :
    let p := fastParamsOf inp.N inp.D
    (fastLeafProd inp)[q.val + 10 ^ p.L * (β * p.T + β')]? =
      some ((encodeBandA p.L (fastFlatBand false inp)).getD (β + p.T * q.val) 0 *
        (encodeBandB p.L (fastFlatBand true inp)).getD (β' + p.T * q.val) 0) := by
  intro p
  have htile : β * p.T + β' < p.T * p.T := by nlinarith
  have hlt : q.val + 10 ^ p.L * (β * p.T + β') < p.pow10 * (p.T * p.T) := by
    have hp10 : p.pow10 = 10 ^ p.L := rfl
    rw [hp10]
    calc q.val + 10 ^ p.L * (β * p.T + β') < 10 ^ p.L + 10 ^ p.L * (β * p.T + β') :=
          Nat.add_lt_add_right q.isLt _
      _ = 10 ^ p.L * (β * p.T + β' + 1) := by ring
      _ ≤ 10 ^ p.L * (p.T * p.T) := Nat.mul_le_mul_left _ htile
  have hd1 : (q.val + 10 ^ p.L * (β * p.T + β')) / 10 ^ p.L = β * p.T + β' := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 10)), Nat.div_eq_of_lt q.isLt,
      zero_add]
  have hm1 : (q.val + 10 ^ p.L * (β * p.T + β')) % 10 ^ p.L = q.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  have hd2 : (β * p.T + β') / p.T = β := Nat.mul_add_div_of_lt β hβ'
  have hm2 : (β * p.T + β') % p.T = β' := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ']
  rw [fastLeafProd, List.getElem?_zipWith, List.getElem?_map, List.getElem?_map,
    List.getElem?_map, List.getElem?_map, List.getElem?_range hlt]
  dsimp only [Option.map, Option.map₂, fastEncBand]
  rw [show (fastParamsOf inp.N inp.D).pow10 = 10 ^ p.L from rfl, hd1, hm1,
    show p.T = (fastParamsOf inp.N inp.D).T from rfl, hd2, hm2]
  rfl

private theorem padded_matrix_mul_eq (inp : RectMatMulInput) {m : ℕ} (hDle : inp.D ≤ D m)
    (I J : Fin inp.N) :
    let X : Matrix (Fin inp.N) (Fin (D m)) ℤ :=
      fun i k => if k.val < inp.D then inp.A.getD (i.val * inp.D + k.val) 0 else 0
    let Y : Matrix (Fin (D m)) (Fin inp.N) ℤ :=
      fun k j => if k.val < inp.D then inp.B.getD (k.val * inp.N + j.val) 0 else 0
    (X * Y) I J = ∑ k : Fin inp.D,
      inp.A.getD (I.val * inp.D + k.val) 0 * inp.B.getD (k.val * inp.N + J.val) 0 := by
  intro X Y
  rw [Matrix.mul_apply, ← Finset.sum_subset
      (Finset.filter_subset (fun k : Fin (D m) => k.val < inp.D) Finset.univ) fun k _ hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [X, Y, hk]]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ => ⟨⟨k.val, k.isLt.trans_le hDle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    fun k hk => by simp [X, Y, (Finset.mem_filter.mp hk).2]

/-- Exact functional agreement between `fastMatMul` and `rectMatMul`. -/
theorem fastMatMul_eq_rectMatMul (inp : RectMatMulInput) :
    fastMatMul inp = rectMatMul inp := by
  let p := fastParamsOf inp.N inp.D
  have hmL : p.m ≤ p.L := Nat.le_mul_of_pos_left _ (by decide)
  have hDle : inp.D ≤ D p.m :=
    (le_max_right 1 inp.D).trans (Nat.le_pow_clog (by decide : 1 < 4) _)
  let X : Matrix (Fin inp.N) (Fin (D p.m)) ℤ :=
    fun i k => if k.val < inp.D then inp.A.getD (i.val * inp.D + k.val) 0 else 0
  let Y : Matrix (Fin (D p.m)) (Fin inp.N) ℤ :=
    fun k j => if k.val < inp.D then inp.B.getD (k.val * inp.N + j.val) 0 else 0
  let matA (i k : ℕ) : ℤ := if k < inp.D then inp.A.getD (i * inp.D + k) 0 else 0
  let matB (j k : ℕ) : ℤ := if k < inp.D then inp.B.getD (k * inp.N + j) 0 else 0
  have hlen_fast : (fastMatMul inp).length = inp.N * inp.N := by
    simp [fastMatMul, fastOutAddrs, fastParamsOf]
  refine List.ext_getElem? fun idx => ?_
  by_cases hidx : idx < inp.N * inp.N
  · have hNpos : 0 < inp.N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
    let I : Fin inp.N := ⟨idx / inp.N, (Nat.div_lt_iff_lt_mul hNpos).mpr hidx⟩
    let J : Fin inp.N := ⟨idx % inp.N, Nat.mod_lt idx hNpos⟩
    have hidx_eq : I.val * inp.N + J.val = idx :=
      (congrArg (· + idx % inp.N) (mul_comm (idx / inp.N) inp.N)).trans (Nat.div_add_mod idx inp.N)
    rw [← hidx_eq, rectMatMul_eq_mul inp I J, hidx_eq]
    have hN0 : p.N0v = N0 p.L p.m := (N0_ten_mul p.m).symm
    have hband : p.bandSz = bandSize p.L p.m := congrArg (p.K0v * ·) hN0
    have hT : p.T = numBands p.L p.m inp.N := congrArg (fun b => (inp.N + b - 1) / b) hband
    have hdec := decodeBandC_batched_eq_mul (L := p.L) (m := p.m) (N := inp.N) (T := p.T)
      hmL hT.ge X Y matA matB (fun _ _ => rfl) (fun _ _ => rfl)
      (fastFlatBand false inp) (fastFlatBand true inp)
      (by simp [fastFlatBand, fastIdxQ, p, fastParamsOf])
      (by simp [fastFlatBand, fastIdxQ, p, fastParamsOf])
      (fun β hβ a => fastFlatBand_getElem? false inp hβ a)
      (fun β hβ a => fastFlatBand_getElem? true inp hβ a)
      (fastLeafProd inp) (by simp [fastLeafProd, p, fastParamsOf])
      (fun β hβ β' hβ' q => fastLeafProd_getElem? inp hβ hβ' q) I J
    have hsel : (fastSelMasks inp)[((idx / inp.N) / N0 p.L p.m % K0 p.L p.m) * K0 p.L p.m +
        ((idx % inp.N) / N0 p.L p.m % K0 p.L p.m)]? =
        some (MaskTable.selectedMask
          (blockOf (MaskTable.layout hmL) I.val, blockOf (MaskTable.layout hmL) J.val)).val :=
      maskScan_true_selectedMask (L := p.L) (m := p.m)
        (blockOf (MaskTable.layout hmL) I.val, blockOf (MaskTable.layout hmL) J.val)
    rw [fastMatMul, fastOutAddrs, List.getElem?_map, List.getElem?_map, List.getElem?_zipWith,
      List.getElem?_range (by simpa [p, fastParamsOf] using hidx),
      List.getElem?_map, List.getElem?_map,
      List.getElem?_range (by simpa [p, fastParamsOf] using hidx)]
    dsimp only [Option.map, Option.map₂]
    simp only [List.getD_eq_getElem?_getD, show (fastParamsOf inp.N inp.D).N = inp.N from rfl,
      show (fastParamsOf inp.N inp.D).N0v = N0 p.L p.m from hN0,
      show (fastParamsOf inp.N inp.D).K0v = K0 p.L p.m from rfl,
      show (fastParamsOf inp.N inp.D).bandSz = bandSize p.L p.m from hband,
      show (fastParamsOf inp.N inp.D).T = p.T from rfl,
      show (fastParamsOf inp.N inp.D).L = p.L from rfl, hsel, Option.getD_some]
    rw [show idx / inp.N / bandSize p.L p.m = bandOf p.L p.m I.val from rfl,
      show idx % inp.N / bandSize p.L p.m = bandOf p.L p.m J.val from rfl,
      show idx / inp.N % N0 p.L p.m = I.val % N0 p.L p.m from rfl,
      show idx % inp.N % N0 p.L p.m = J.val % N0 p.L p.m from rfl,
      hdec, Option.getD_some, padded_matrix_mul_eq inp hDle I J]
    simp only [List.getD_eq_getElem?_getD]
  · rw [List.getElem?_eq_none (hlen_fast ▸ Nat.le_of_not_lt hidx),
      List.getElem?_eq_none (length_rectMatMul inp ▸ Nat.le_of_not_lt hidx)]

/-! ### 2. Shared input-projection helpers and `fastMatMul` complexity bounds -/

/-- Dominant array length in the dense Schönhage pipeline. -/
@[expose] def fastLen (inp : RectMatMulInput) : ℕ :=
  let m := Nat.clog 4 (max 1 inp.D)
  numBands (10 * m) m inp.N ^ 2 * 10 ^ (10 * m) + 10 ^ (10 * m) +
    inp.N ^ 2 + inp.A.length + inp.B.length + 1

/-- Dominant scalar bit-width parameter across `RectMatMulInput`. -/
@[expose] def fastWidth (inp : RectMatMulInput) : ℕ :=
  inp.N.size + inp.D.size + inp.A.length.size + inp.B.length.size + maxEntryBits inp + 1

/-- `linearPolyBox` envelope for `fastMatMul`. -/
abbrev fastBox (d : ℕ) (inp : RectMatMulInput) : ℕ :=
  linearPolyBox (encRectMatMulInput inp).length (fastLen inp) (fastWidth inp) d

/-- Linear-box projection for `RectMatMulInput.N`. -/
theorem inputN_box {Lfn Wfn : RectMatMulInput → ℕ} :
    ComputableInOWithOutput RectMatMulInput.N encRectMatMulInput encNat
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1)
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1) :=
  encRectMatMulInput_N_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

/-- Linear-box projection for `RectMatMulInput.D`. -/
theorem inputD_box {Lfn Wfn : RectMatMulInput → ℕ} :
    ComputableInOWithOutput RectMatMulInput.D encRectMatMulInput encNat
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1)
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1) :=
  encRectMatMulInput_D_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

/-- Linear-box projection for `RectMatMulInput.A`. -/
theorem inputA_box {Lfn Wfn : RectMatMulInput → ℕ} :
    ComputableInOWithOutput RectMatMulInput.A encRectMatMulInput (encList encIntBin)
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1)
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1) :=
  encRectMatMulInput_A_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

/-- Linear-box projection for `RectMatMulInput.B`. -/
theorem inputB_box {Lfn Wfn : RectMatMulInput → ℕ} :
    ComputableInOWithOutput RectMatMulInput.B encRectMatMulInput (encList encIntBin)
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1)
      (fun inp => linearPolyBox (encRectMatMulInput inp).length (Lfn inp) (Wfn inp) 1) :=
  encRectMatMulInput_B_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

/-- Every encoded integer entry of `inp.A` or `inp.B` has length at most `fastWidth inp + 1`. -/
theorem inputSide_mem_len_le (rightSide : Bool) :
    ∃ c, ∀ inp, ∀ z ∈ (if rightSide then inp.B else inp.A),
      (encIntBin z).length ≤ c * (fastWidth inp + 1) :=
  ⟨1, fun inp z hz => by
    rw [length_encIntBin]
    cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;>
      (have := le_listMax (f := fun y : ℤ => y.natAbs.size) hz
       dsimp only [fastWidth, maxEntryBits]; omega)⟩

/-- Reading any position of `inp.A` or `inp.B` (defaulting to `0`) has magnitude width at most
`maxEntryBits inp`. -/
theorem inputSide_getD_bits_le (rightSide : Bool) (inp : RectMatMulInput) (addr : ℕ) :
    ((if rightSide then inp.B else inp.A).getD addr 0).natAbs.size ≤ maxEntryBits inp := by
  rcases List.getD_mem_or (if rightSide then inp.B else inp.A) addr 0 with hmem | hdef
  · cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    · exact (le_listMax (f := fun y : ℤ => y.natAbs.size) hmem).trans (le_max_left _ _)
    · exact (le_listMax (f := fun y : ℤ => y.natAbs.size) hmem).trans (le_max_right _ _)
  · rw [hdef]; simp

/-- In the dense rectangular regime `(4 ^ Nat.clog 4 (max 1 D)) ^ 9 ≤ N`, `fastLen inp` is
bounded by `330 * (N^2 + |A| + |B| + 1) * fastWidth inp`. -/
theorem fastLen_le_of_regime {inp : RectMatMulInput}
    (hreg : (4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N) :
    fastLen inp ≤ 330 * (inp.N ^ 2 + inp.A.length + inp.B.length + 1) * fastWidth inp := by
  set m := Nat.clog 4 (max 1 inp.D)
  have hNpos : 1 ≤ inp.N := (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))).trans hreg
  have hnb_pos : 1 ≤ numBands (10 * m) m inp.N := by
    rw [numBands, Nat.one_le_div_iff (bandSize_pos (by omega : m ≤ 10 * m))]
    omega
  have h10_le : 10 ^ (10 * m) ≤ numBands (10 * m) m inp.N ^ 2 * 10 ^ (10 * m) :=
    Nat.le_mul_of_pos_left _ (by nlinarith)
  have hmain := numBands_sq_mul_ten_pow_le ((bandSize_le_D_pow_nine m).trans hreg)
  have hm : 10 * m + 1 ≤ 10 * fastWidth inp := by
    have := clog4_max_le_size inp.D
    dsimp only [fastWidth]; omega
  have hpos : 1 ≤ fastWidth inp := by dsimp only [fastWidth]; omega
  dsimp only [fastLen]
  nlinarith

private theorem fastParams_T_eq (inp : RectMatMulInput) :
    (fastParamsOf inp.N inp.D).T =
      numBands (10 * Nat.clog 4 (max 1 inp.D)) (Nat.clog 4 (max 1 inp.D)) inp.N := by
  dsimp only [fastParamsOf, numBands, bandSize, K0, K]
  rw [N0_ten_mul]

private theorem fastLen_size_le (inp : RectMatMulInput) :
    (fastLen inp).size ≤ 60 * (fastWidth inp + 1) := by
  set m := Nat.clog 4 (max 1 inp.D)
  have hm : m ≤ inp.D.size := clog4_max_le_size inp.D
  have hT_le : numBands (10 * m) m inp.N ≤ inp.N :=
    Nat.add_sub_one_div_le inp.N (bandSize_pos (by omega : m ≤ 10 * m))
  have h10 : 10 ^ (10 * m) < 2 ^ (40 * m + 1) :=
    Nat.size_le.mp ((Nat.size_pow_le 10 (10 * m)).trans
      (by rw [show (10 : ℕ).size = 4 by decide]; omega))
  have hNsq : inp.N ^ 2 < 2 ^ (2 * inp.N.size) := by
    calc inp.N ^ 2 < (2 ^ inp.N.size) ^ 2 :=
          Nat.pow_lt_pow_left (Nat.lt_size_self inp.N) (by decide)
      _ = 2 ^ (2 * inp.N.size) := by rw [← pow_mul, mul_comm]
  have hTsq : numBands (10 * m) m inp.N ^ 2 < 2 ^ (2 * inp.N.size) :=
    (Nat.pow_le_pow_left hT_le 2).trans_lt hNsq
  have hterm1 : numBands (10 * m) m inp.N ^ 2 * 10 ^ (10 * m) <
      2 ^ (2 * inp.N.size + (40 * m + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hTsq h10
  refine Nat.size_le.mpr ?_
  have hpow_le (k : ℕ) (hk : k ≤ 60 * (fastWidth inp + 1) - 4) :
      2 ^ k ≤ 2 ^ (60 * (fastWidth inp + 1) - 4) := Nat.pow_le_pow_right (by decide) hk
  have hA := (Nat.lt_size_self inp.A.length).trans_le (hpow_le _ (by dsimp only [fastWidth]; omega))
  have hB := (Nat.lt_size_self inp.B.length).trans_le (hpow_le _ (by dsimp only [fastWidth]; omega))
  have h1' := hterm1.trans_le (hpow_le _ (by dsimp only [fastWidth]; omega))
  have h2' := h10.trans_le (hpow_le _ (by dsimp only [fastWidth]; omega))
  have h3' := hNsq.trans_le (hpow_le _ (by dsimp only [fastWidth]; omega))
  have h6 : 2 ^ (60 * (fastWidth inp + 1)) = 16 * 2 ^ (60 * (fastWidth inp + 1) - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hpos : 1 ≤ 2 ^ (60 * (fastWidth inp + 1) - 4) := Nat.one_le_two_pow
  change numBands (10 * m) m inp.N ^ 2 * 10 ^ (10 * m) + 10 ^ (10 * m) +
    inp.N ^ 2 + inp.A.length + inp.B.length + 1 < 2 ^ (60 * (fastWidth inp + 1))
  omega

private theorem fastParams_proj_box :
    ∃ d, ComputableInOWithOutput (fun inp : RectMatMulInput => fastParamsOf inp.N inp.D)
      encRectMatMulInput encFastParams (fastBox d) (fastBox d) := by
  obtain ⟨dp, _, hpdeg⟩ := polyTime_fastParamsOf.exists_degree
  exact ⟨max (max 1 dp) 1, computableInO_comp_polyBox (computableInO_prod_box inputN_box inputD_box)
    hpdeg.inO ⟨4, fun inp => by dsimp only [fastWidth]; enc_len [length_encNat_eq_size]⟩⟩

private theorem fastParams_enc_O :
    (fun inp => (encFastParams (fastParamsOf inp.N inp.D)).length) ≼ fastWidth :=
  ⟨1000, fun inp => (length_encFastParams_le inp.N inp.D).trans
    (by dsimp only [fastWidth]; nlinarith)⟩

private theorem fast_pow10_T2_le (inp : RectMatMulInput) :
    (fastParamsOf inp.N inp.D).pow10 *
      ((fastParamsOf inp.N inp.D).T * (fastParamsOf inp.N inp.D).T) ≤ fastLen inp := by
  rw [fastParams_T_eq]
  set m := Nat.clog 4 (max 1 inp.D)
  set t := numBands (10 * m) m inp.N
  have hcomm : 10 ^ (10 * m) * (t * t) = t ^ 2 * 10 ^ (10 * m) := by ring
  change 10 ^ (10 * m) * (t * t) ≤
    t ^ 2 * 10 ^ (10 * m) + 10 ^ (10 * m) + inp.N ^ 2 + inp.A.length + inp.B.length + 1
  rw [hcomm]
  generalize 10 ^ (10 * m) = p10
  omega

private theorem fast_pow10_T_le (inp : RectMatMulInput) :
    10 ^ (fastParamsOf inp.N inp.D).L * (fastParamsOf inp.N inp.D).T ≤ fastLen inp := by
  rw [fastParams_T_eq]
  set m := Nat.clog 4 (max 1 inp.D)
  set t := numBands (10 * m) m inp.N
  have hle : t ≤ t ^ 2 + 1 := by rcases Nat.eq_zero_or_pos t with h0 | hp <;> nlinarith
  have hmul : 10 ^ (10 * m) * t ≤ t ^ 2 * 10 ^ (10 * m) + 10 ^ (10 * m) :=
    (Nat.mul_le_mul_left _ hle).trans_eq (by ring)
  change 10 ^ (10 * m) * t ≤
    t ^ 2 * 10 ^ (10 * m) + 10 ^ (10 * m) + inp.N ^ 2 + inp.A.length + inp.B.length + 1
  omega

private theorem fast_pow7_T_le (inp : RectMatMulInput) :
    (fastParamsOf inp.N inp.D).pow7 * (fastParamsOf inp.N inp.D).T ≤ fastLen inp :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 7 ≤ 10) _)).trans (fast_pow10_T_le inp)

private theorem fast_N2_le (inp : RectMatMulInput) :
    (fastParamsOf inp.N inp.D).N * (fastParamsOf inp.N inp.D).N ≤ fastLen inp := by
  dsimp only [fastParamsOf, fastLen]
  rw [← sq]
  generalize 10 ^ (10 * Nat.clog 4 (max 1 inp.D)) = p10
  omega

private theorem computableInO_maskTable_stage (emitIdx : Bool) :
    ∃ d, ComputableInOWithOutput (fun inp =>
        let p := fastParamsOf inp.N inp.D
        maskScan emitIdx p.L p.m p.K0sq 0 (List.range p.pow2))
      encRectMatMulInput (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  have h2_le : (fun inp => (fastParamsOf inp.N inp.D).pow2) ≼ fastLen :=
    ⟨1, fun inp => by
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 10) (10 * Nat.clog 4 (max 1 inp.D))
      dsimp only [fastParamsOf, fastLen]; omega⟩
  obtain ⟨dr2, hr2⟩ := computableInO_listRange_box
    (encFastParams_pow2_inO.comp_linear hP) h2_le
    ⟨11, fun inp => by
      dsimp only [Function.comp, fastParamsOf]
      rw [length_encNat_eq_size]
      have := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide)
        (Nat.lt_succ_self (10 * Nat.clog 4 (max 1 inp.D))))
      have := clog4_max_le_size inp.D
      dsimp only [fastWidth]; omega⟩
  exact computableInO_maskScan_box emitIdx
    (encFastParams_L_inO.comp_linear hP) (encFastParams_m_inO.comp_linear hP)
    (encFastParams_K0sq_inO.comp_linear hP) hr2 ⟨60, fastLen_size_le⟩
    ⟨10, fun inp => by have := clog4_max_le_size inp.D; dsimp only [fastParamsOf, fastWidth]; omega⟩
    ⟨1, fun inp => by have := clog4_max_le_size inp.D; dsimp only [fastParamsOf, fastWidth]; omega⟩
    ⟨1000, fun inp => (encFastParams_K0sq_length_le _).trans
      ((length_encFastParams_le inp.N inp.D).trans (by dsimp only [fastWidth]; nlinarith))⟩
    ((BigOLe.of_le fun _ => by simp).trans h2_le)
    ⟨11, fun inp a ha => by
      rw [length_encNat_eq_size]
      have h1 : a.size ≤ 10 * Nat.clog 4 (max 1 inp.D) := Nat.size_le.mpr (List.mem_range.mp ha)
      have := clog4_max_le_size inp.D
      dsimp only [fastWidth]; omega⟩

private theorem maskTable_len_le (emitIdx : Bool) :
    (fun inp => (maskScan emitIdx (fastParamsOf inp.N inp.D).L (fastParamsOf inp.N inp.D).m
      (fastParamsOf inp.N inp.D).K0sq 0 (List.range (fastParamsOf inp.N inp.D).pow2)).length) ≼
      fastLen :=
  ⟨1, fun inp => by
    have h1 : (maskScan emitIdx (fastParamsOf inp.N inp.D).L (fastParamsOf inp.N inp.D).m
        (fastParamsOf inp.N inp.D).K0sq 0 (List.range (fastParamsOf inp.N inp.D).pow2)).length ≤
        (fastParamsOf inp.N inp.D).pow2 := (maskScan_length_le ..).trans (by simp)
    have h2 := Nat.pow_le_pow_left (by decide : 2 ≤ 10) (10 * Nat.clog 4 (max 1 inp.D))
    dsimp only [fastParamsOf, fastLen] at h1 ⊢; omega⟩

private theorem maskTable_mem_len_le (emitIdx : Bool) :
    ∃ c, ∀ inp, ∀ y ∈ maskScan emitIdx (fastParamsOf inp.N inp.D).L (fastParamsOf inp.N inp.D).m
      (fastParamsOf inp.N inp.D).K0sq 0 (List.range (fastParamsOf inp.N inp.D).pow2),
      (encNat y).length ≤ c * (fastWidth inp + 1) :=
  ⟨11, fun inp y hy => by
    have hle := maskScan_mem_le emitIdx _ _ _ 0 _ (fun c hc => (List.mem_range.mp hc).le) y hy
    rw [length_encNat_eq_size]
    have hsz : y.size ≤ 10 * Nat.clog 4 (max 1 inp.D) + 1 := by
      refine (Nat.size_le_size hle).trans (Nat.size_le.mpr ?_)
      simp only [List.length_range, zero_add, max_self]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have := clog4_max_le_size inp.D
    dsimp only [fastWidth]; omega⟩

private theorem computableInO_fastRange_of_poly {f : FastParams → ℕ}
    (hf : ComputableInPolyTime f encFastParams encNat)
    (hle : ∀ inp, f (fastParamsOf inp.N inp.D) ≤ fastLen inp) :
    ∃ d, ComputableInOWithOutput (fun inp => List.range (f (fastParamsOf inp.N inp.D)))
      encRectMatMulInput (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨df, _, hf_deg⟩ := hf.exists_degree
  have hval := computableInO_comp_polyBox hP hf_deg.inO (fastParams_enc_O.add (BigOLe.const 1 _))
  exact computableInO_listRange_box hval (BigOLe.of_le hle)
    ⟨60, fun inp => by
      dsimp only
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (hle inp)).trans (fastLen_size_le inp)⟩

private theorem fastRange_len_le {g : RectMatMulInput → ℕ} (hle : ∀ inp, g inp ≤ fastLen inp) :
    (fun inp => (List.range (g inp)).length) ≼ fastLen :=
  BigOLe.of_le fun inp => by simpa using hle inp

private theorem fastRange_mem_len_le (f : FastParams → ℕ)
    (hle : ∀ inp, f (fastParamsOf inp.N inp.D) ≤ fastLen inp) :
    ∃ c, ∀ inp, ∀ a ∈ List.range (f (fastParamsOf inp.N inp.D)),
      (encNat a).length ≤ c * (fastWidth inp + 1) :=
  ⟨60, fun inp a ha => by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size ((List.mem_range.mp ha).le.trans (hle inp))).trans
      (fastLen_size_le inp)⟩

private theorem computableInO_fastIdxQ :
    ∃ d, ComputableInOWithOutput fastIdxQ encRectMatMulInput (encList (encProd encNat encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨dlook, hlook⟩ := computableInO_maskTable_stage false
  obtain ⟨dr7, hr7⟩ := computableInO_fastRange_of_poly (f := fun p => p.pow7 * p.T)
    (by polytime) fast_pow7_T_le
  have hr7_len := fastRange_len_le fast_pow7_T_le
  have hr7_mem := fastRange_mem_len_le (fun p => p.pow7 * p.T) fast_pow7_T_le
  have hmask_poly : ComputableInPolyTime (fun q : FastParams × ℕ =>
      (BandDigits.parts q.1.L (q.2 % q.1.pow7)).mask) (encProd encFastParams encNat) encNat :=
    encBandParts_mask_polyTime (polyTime_parts.comp (by polytime :
      ComputableInPolyTime (fun q : FastParams × ℕ => (q.1.L, q.2 % q.1.pow7))
        (encProd encFastParams encNat) (encProd encUnary encNat)))
  obtain ⟨dmq, hmq⟩ := computableInO_streamMapWith_box hP hr7 hmask_poly fastParams_enc_O
    hr7_len hr7_mem
  have hmq_mem : ∃ c, ∀ inp, ∀ a ∈ (List.range ((fastParamsOf inp.N inp.D).pow7 *
      (fastParamsOf inp.N inp.D).T)).map (fun idx =>
      (BandDigits.parts (fastParamsOf inp.N inp.D).L
        (idx % (fastParamsOf inp.N inp.D).pow7)).mask),
      (encNat a).length ≤ c * (fastWidth inp + 1) :=
    ⟨11, fun inp a ha => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
      rw [length_encNat_eq_size]
      have h1 := Nat.size_le.mpr
        (BandDigits.parts_bounds (fastParamsOf inp.N inp.D).L
          (idx % (fastParamsOf inp.N inp.D).pow7)).1
      have := clog4_max_le_size inp.D
      dsimp only [fastParamsOf, fastWidth] at h1 ⊢; omega⟩
  obtain ⟨dq, hq⟩ := computableInO_listMap_getD_box 0 hlook hmq ⟨60, fastLen_size_le⟩
    (maskTable_len_le false) (maskTable_mem_len_le false)
    ((BigOLe.of_le fun _ => by simp).trans hr7_len) hmq_mem
  exact computableInO_listZipWith_box hr7 hq
    (ComputableInPolyTime.id' (encIn := encProd encNat encNat)) ⟨60, fastLen_size_le⟩
    hr7_len hr7_mem ((BigOLe.of_le fun _ => by simp).trans hr7_len)
    (mem_map_getD_len_le encNat 0 (maskTable_mem_len_le false))

private theorem bandQueryAddr_len_le (rightSide : Bool) (inp : RectMatMulInput) (i q : ℕ) :
    (encNat (bandQueryAddr (fastParamsOf inp.N inp.D) rightSide
      (if rightSide then inp.B else inp.A).length i q)).length ≤ 3 * (fastWidth inp + 1) := by
  rw [length_encNat_eq_size]
  dsimp only [bandQueryAddr]
  cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs with hq0 hval <;>
    first
    | (dsimp only [fastWidth]; omega)
    | exact (Nat.size_le_size (by dsimp only [fastParamsOf] at hval ⊢; nlinarith)).trans
        ((Nat.size_mul_le inp.N inp.D).trans (by dsimp only [fastWidth]; omega))

private theorem computableInO_fastFlatBand (rightSide : Bool) :
    ∃ d, ComputableInOWithOutput (fastFlatBand rightSide) encRectMatMulInput (encList encIntBin)
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨dziq, hziq⟩ := computableInO_fastIdxQ
  have hsrc :
    ComputableInOWithOutput (fun inp : RectMatMulInput => if rightSide then inp.B else inp.A)
      encRectMatMulInput (encList encIntBin) (fastBox 1) (fastBox 1) := by
    cases rightSide <;> [exact inputA_box; exact inputB_box]
  have hPS :=
    computableInO_prod_box hP ((ComputableInOWithOutput.listLengthBin encIntBin).comp_linear hsrc)
  have hsrc_sz : (fun inp => (encNat (if rightSide then inp.B else inp.A).length).length) ≼
      fastWidth :=
    ⟨1, fun inp => by
      dsimp only
      rw [length_encNat_eq_size]
      cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (dsimp only [fastWidth]; omega)⟩
  have hPS_sz : (fun inp => (encProd encFastParams encNat
      (fastParamsOf inp.N inp.D, (if rightSide then inp.B else inp.A).length)).length) ≼
      fastWidth :=
    (BigOLe.of_le (v := fun inp => 2 * (encFastParams (fastParamsOf inp.N inp.D)).length +
        (encNat (if rightSide then inp.B else inp.A).length).length + 1)
      fun _ => by enc_len).trans (by have := fastParams_enc_O; bigO)
  have hziq_len : (fun inp => (fastIdxQ inp).length) ≼ fastLen :=
    (BigOLe.of_le fun _ => by simp [fastIdxQ]).trans (BigOLe.of_le fast_pow7_T_le)
  obtain ⟨dqA, hqA⟩ := computableInO_streamMapWith_box hPS hziq (polyTime_bandQueryAddr rightSide)
    hPS_sz hziq_len
    (mem_zipWith_mk_len_le encNat encNat
      (fastRange_mem_len_le (fun p => p.pow7 * p.T) fast_pow7_T_le)
      (mem_map_getD_len_le encNat 0 (maskTable_mem_len_le false)))
  have hsrc_len : (fun inp => (if rightSide then inp.B else inp.A).length) ≼ fastLen :=
    BigOLe.of_le fun inp => by
      cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte, fastLen]
      · exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
      · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact computableInO_listMap_getD_box (0 : ℤ) hsrc hqA ⟨60, fastLen_size_le⟩
    hsrc_len (inputSide_mem_len_le rightSide) ((BigOLe.of_le fun _ => by simp).trans hziq_len)
    ⟨3, fun inp a ha => by
      obtain ⟨⟨i, q⟩, _, rfl⟩ := List.mem_map.mp ha
      exact bandQueryAddr_len_le rightSide inp i q⟩

private theorem fastFlatBand_mem_bits_le (rightSide : Bool) (inp : RectMatMulInput) :
    ∀ z ∈ fastFlatBand rightSide inp, z.natAbs.size ≤ maxEntryBits inp := fun z hz => by
  obtain ⟨addr, _, rfl⟩ := List.mem_map.mp hz
  exact inputSide_getD_bits_le rightSide inp addr

private theorem fastParams_L_bin_box :
    ∃ d, ComputableInOWithOutput (fun inp : RectMatMulInput => (fastParamsOf inp.N inp.D).L)
      encRectMatMulInput encNat (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨dLb, _, hLb_deg⟩ :=
    (unary_to_binary.comp (encFastParams_L_polyTime (id' (encIn := encFastParams)))).exists_degree
  exact ⟨_, computableInO_comp_polyBox hP hLb_deg.inO (fastParams_enc_O.add (BigOLe.const 1 _))⟩

private theorem fastParams_L_O :
    (fun inp : RectMatMulInput => (fastParamsOf inp.N inp.D).L) ≼ fastWidth :=
  ⟨10, fun inp => by have := clog4_max_le_size inp.D; dsimp only [fastParamsOf, fastWidth]; omega⟩

private theorem computableInO_fastEncBand (rightSide : Bool) :
    ∃ d, ComputableInOWithOutput (fastEncBand rightSide) encRectMatMulInput (encList encIntBin)
      (fastBox d) (fastBox d) := by
  obtain ⟨dL, hL_bin⟩ := fastParams_L_bin_box
  obtain ⟨df, hf⟩ := computableInO_fastFlatBand rightSide
  cases rightSide <;> exact computableInO_radixTransform_box
    (Tfn := fun inp : RectMatMulInput => (fastParamsOf inp.N inp.D).T)
    (by decide : 0 < 7) (by decide : 7 ≤ 10)
    (fun t _ => by first | exact polyTime_phiCoeff t | exact polyTime_psiCoeff t)
    (fun t _ s _ => by first | exact abs_phiCoeff_le_one t s | exact abs_psiCoeff_le_one t s)
    hL_bin hf (fun _ => by simp [fastFlatBand, fastIdxQ, fastParamsOf])
    (BigOLe.of_le fast_pow10_T_le) fastParams_L_O
    ⟨1, fun inp z hz => (fastFlatBand_mem_bits_le _ inp z hz).trans
      (by dsimp only [fastWidth]; omega)⟩

private theorem fastEncBand_mem_len_le (rightSide : Bool) :
    ∃ k, ∀ inp, ∀ z ∈ fastEncBand rightSide inp, (encIntBin z).length ≤ k * (fastWidth inp + 1) :=
  ⟨35, fun inp z hz => by
    have h7sz : (7 : ℕ).size = 3 := by decide
    have hm := clog4_max_le_size inp.D
    cases rightSide <;> simp only [fastEncBand, Bool.false_eq_true, ↓reduceIte,
        encodeBandA, encodeBandB, radixTransform] at hz <;>
      (have h := radixStep_iter_mem_len_le (bIn := 7) (bOut := 10)
          (L := (fastParamsOf inp.N inp.D).L)
          (fun t _ s _ => by first | exact abs_phiCoeff_le_one t s | exact abs_psiCoeff_le_one t s)
          (fastFlatBand_mem_bits_le _ inp) le_rfl z hz
       rw [h7sz] at h
       dsimp only [fastParamsOf, fastWidth] at h ⊢; omega)⟩

private theorem fastEncBand_length_le (rightSide : Bool) :
    (fun inp => (fastEncBand rightSide inp).length) ≼ fastLen :=
  (BigOLe.of_le fun inp => by
    have hfl : (fastFlatBand rightSide inp).length =
        7 ^ (fastParamsOf inp.N inp.D).L * (fastParamsOf inp.N inp.D).T := by
      simp [fastFlatBand, fastIdxQ, fastParamsOf]
    cases rightSide <;>
      simp only [fastEncBand, Bool.false_eq_true, ↓reduceIte, encodeBandA, encodeBandB,
        radixTransform] <;>
      rw [length_iterate_radixStep (bIn := 7) (bOut := 10) (by decide : 0 < 7) _ _ hfl le_rfl,
        Nat.sub_self, pow_zero, one_mul, mul_comm]).trans (BigOLe.of_le fast_pow10_T_le)

private theorem computableInO_fastLeafSide (isB : Bool) :
    ∃ d, ComputableInOWithOutput (fun inp =>
        let p := fastParamsOf inp.N inp.D
        ((List.range (p.pow10 * (p.T * p.T))).map fun idx =>
          (if isB then (idx / p.pow10) % p.T else (idx / p.pow10) / p.T) +
            p.T * (idx % p.pow10)).map fun addr => (fastEncBand isB inp).getD addr 0)
      encRectMatMulInput (encList encIntBin) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨de, he⟩ := computableInO_fastEncBand isB
  obtain ⟨dpr, hpr⟩ := computableInO_fastRange_of_poly (f := fun p => p.pow10 * (p.T * p.T))
    (by polytime) fast_pow10_T2_le
  have hpr_len := fastRange_len_le fast_pow10_T2_le
  have hqE_poly : ComputableInPolyTime (fun q : FastParams × ℕ =>
      (if isB then (q.2 / q.1.pow10) % q.1.T else (q.2 / q.1.pow10) / q.1.T) +
        q.1.T * (q.2 % q.1.pow10)) (encProd encFastParams encNat) encNat := by
    cases isB <;> polytime
  obtain ⟨dqE, hqE⟩ := computableInO_streamMapWith_box hP hpr hqE_poly fastParams_enc_O
    hpr_len (fastRange_mem_len_le (fun p => p.pow10 * (p.T * p.T)) fast_pow10_T2_le)
  have hqE_mem : ∃ c, ∀ inp, ∀ a ∈ (List.range ((fastParamsOf inp.N inp.D).pow10 *
      ((fastParamsOf inp.N inp.D).T * (fastParamsOf inp.N inp.D).T))).map (fun idx =>
      (if isB then (idx / (fastParamsOf inp.N inp.D).pow10) % (fastParamsOf inp.N inp.D).T
        else (idx / (fastParamsOf inp.N inp.D).pow10) / (fastParamsOf inp.N inp.D).T) +
        (fastParamsOf inp.N inp.D).T * (idx % (fastParamsOf inp.N inp.D).pow10)),
      (encNat a).length ≤ c * (fastWidth inp + 1) :=
    ⟨60, fun inp a ha => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp ha
      rw [length_encNat_eq_size]
      set p := fastParamsOf inp.N inp.D
      have hlt := List.mem_range.mp hidx
      have hp10 : 0 < p.pow10 := Nat.pow_pos (by decide : 0 < 10)
      have hTpos : 0 < p.T := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
      have hdiv : idx / p.pow10 < p.T * p.T :=
        (Nat.div_lt_iff_lt_mul hp10).mpr (by rw [mul_comm]; exact hlt)
      have hf : (if isB then (idx / p.pow10) % p.T else (idx / p.pow10) / p.T) < p.T := by
        cases isB <;> [exact (Nat.div_lt_iff_lt_mul hTpos).mpr hdiv; exact Nat.mod_lt _ hTpos]
      have hm : idx % p.pow10 < p.pow10 := Nat.mod_lt _ hp10
      exact (Nat.size_le_size ((by nlinarith : _ ≤ p.pow10 * p.T).trans
        (fast_pow10_T_le inp))).trans (fastLen_size_le inp)⟩
  exact computableInO_listMap_getD_box (0 : ℤ) he hqE ⟨60, fastLen_size_le⟩
    (fastEncBand_length_le isB) (fastEncBand_mem_len_le isB)
    ((BigOLe.of_le fun _ => by simp).trans hpr_len) hqE_mem

private theorem computableInO_fastLeafProd :
    ∃ d, ComputableInOWithOutput fastLeafProd encRectMatMulInput (encList encIntBin)
      (fastBox d) (fastBox d) := by
  obtain ⟨dvA, hvA⟩ := computableInO_fastLeafSide false
  obtain ⟨dvB, hvB⟩ := computableInO_fastLeafSide true
  have hlen := fastRange_len_le fast_pow10_T2_le
  exact computableInO_listZipWith_box hvA hvB intBin_mul ⟨60, fastLen_size_le⟩
    ((BigOLe.of_le fun _ => by simp).trans hlen)
    (mem_map_getD_len_le encIntBin 0 (fastEncBand_mem_len_le false))
    ((BigOLe.of_le fun _ => by simp).trans hlen)
    (mem_map_getD_len_le encIntBin 0 (fastEncBand_mem_len_le true))

private theorem fastLeafProd_mem_size_le :
    ∃ c, ∀ inp, ∀ z ∈ fastLeafProd inp, z.natAbs.size ≤ c * (fastWidth inp + 1) := by
  obtain ⟨cA, hcA⟩ := mem_map_getD_len_le encIntBin 0 (fastEncBand_mem_len_le false)
  obtain ⟨cB, hcB⟩ := mem_map_getD_len_le encIntBin 0 (fastEncBand_mem_len_le true)
  refine ⟨cA + cB, fun inp z hz => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := List.exists_of_mem_zipWith hz
  have h1 := hcA inp a ha
  have h2 := hcB inp b hb
  rw [length_encIntBin] at h1 h2
  exact (Int.size_natAbs_mul_le a b).trans (by nlinarith)

private theorem computableInO_fastOutMasks :
    ∃ d, ComputableInOWithOutput (fun inp : RectMatMulInput =>
        let p := fastParamsOf inp.N inp.D
        ((List.range (p.N * p.N)).map fun idx =>
          (((idx / p.N) / p.N0v) % p.K0v) * p.K0v + (((idx % p.N) / p.N0v) % p.K0v)).map
          fun r => (fastSelMasks inp).getD r 0)
      encRectMatMulInput (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨dsel, hsel⟩ := computableInO_maskTable_stage true
  obtain ⟨dor, hor⟩ := computableInO_fastRange_of_poly (f := fun p => p.N * p.N)
    (by polytime) fast_N2_le
  have hor_len := fastRange_len_le fast_N2_le
  have hrank_poly : ComputableInPolyTime (fun q : FastParams × ℕ =>
      (((q.2 / q.1.N) / q.1.N0v) % q.1.K0v) * q.1.K0v +
        (((q.2 % q.1.N) / q.1.N0v) % q.1.K0v)) (encProd encFastParams encNat) encNat := by
    polytime
  obtain ⟨drk, hrk⟩ := computableInO_streamMapWith_box hP hor hrank_poly fastParams_enc_O
    hor_len (fastRange_mem_len_le (fun p => p.N * p.N) fast_N2_le)
  exact computableInO_listMap_getD_box 0 hsel hrk ⟨60, fastLen_size_le⟩
    (maskTable_len_le true) (maskTable_mem_len_le true)
    ((BigOLe.of_le fun _ => by simp).trans hor_len)
    ⟨25, fun inp r hr => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hr
      rw [length_encNat_eq_size]
      set p := fastParamsOf inp.N inp.D
      have hKpos : 0 < p.K0v := K0_pos (by omega)
      have hlt : ((idx / p.N) / p.N0v) % p.K0v * p.K0v + ((idx % p.N) / p.N0v) % p.K0v <
          2 ^ (10 * Nat.clog 4 (max 1 inp.D)) := by
        have hK := (sq p.K0v ▸ Nat.sqrt_le' _).trans (Nat.choose_le_two_pow _ _)
        nlinarith [Nat.mod_lt ((idx / p.N) / p.N0v) hKpos, Nat.mod_lt ((idx % p.N) / p.N0v) hKpos]
      have := clog4_max_le_size inp.D
      exact (Nat.size_le.mpr hlt).trans (by dsimp only [fastWidth]; omega)⟩

private theorem computableInO_fastOutAddrs :
    ∃ d, ComputableInOWithOutput fastOutAddrs encRectMatMulInput (encList encNat)
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := fastParams_proj_box
  obtain ⟨dor, hor⟩ := computableInO_fastRange_of_poly (f := fun p => p.N * p.N)
    (by polytime) fast_N2_le
  obtain ⟨dom, hom⟩ := computableInO_fastOutMasks
  have hor_len := fastRange_len_le fast_N2_le
  have hor_mem := fastRange_mem_len_le (fun p => p.N * p.N) fast_N2_le
  obtain ⟨dzim, hzim⟩ := computableInO_listZipWith_box hor hom
    (ComputableInPolyTime.id' (encIn := encProd encNat encNat)) ⟨60, fastLen_size_le⟩
    hor_len hor_mem ((BigOLe.of_le fun _ => by simp).trans hor_len)
    (mem_map_getD_len_le encNat 0 (maskTable_mem_len_le true))
  have houtAddr_poly : ComputableInPolyTime (fun (p, (idx, msk)) =>
      let i := idx / p.N
      let j := idx % p.N
      ((i / p.bandSz) * p.T + (j / p.bandSz)) +
        (p.T * p.T) * QueryDigits.pack p.L msk (i % p.N0v) (j % p.N0v))
      (encProd encFastParams (encProd encNat encNat)) encNat := by
    have hp := fst encFastParams (encProd encNat encNat)
    have hi := binary_div' ((fst encNat encNat).comp (snd _ _)) (encFastParams_N_polyTime hp)
    have hj := binary_mod' ((fst encNat encNat).comp (snd _ _)) (encFastParams_N_polyTime hp)
    have hT := encFastParams_T_polyTime hp
    have hw := polyTime_pack.comp (encPackInput_mk_polyTime (encFastParams_L_polyTime hp)
      ((snd encNat encNat).comp (snd _ _)) (binary_mod' hi (encFastParams_N0v_polyTime hp))
      (binary_mod' hj (encFastParams_N0v_polyTime hp)))
    exact (binary_add' (binary_add' (binary_mul' (binary_div' hi (encFastParams_bandSz_polyTime hp))
      hT) (binary_div' hj (encFastParams_bandSz_polyTime hp)))
      (binary_mul' (binary_mul' hT hT) hw)).of_enc_eq fun ⟨_, ⟨_, _⟩⟩ => rfl
  exact computableInO_streamMapWith_box hP hzim houtAddr_poly fastParams_enc_O
    ((BigOLe.of_le fun _ => by simp).trans hor_len)
    (mem_zipWith_mk_len_le encNat encNat hor_mem
      (mem_map_getD_len_le encNat 0 (maskTable_mem_len_le true)))

private theorem fastOutAddrs_mem_len_le :
    ∃ c, ∀ inp, ∀ a ∈ fastOutAddrs inp, (encNat a).length ≤ c * (fastWidth inp + 1) :=
  ⟨60, fun inp a ha => by
    obtain ⟨⟨idx, msk⟩, hmem, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i', hi', _, _, heq⟩ := List.exists_of_mem_zipWith hmem
    cases heq
    rw [length_encNat_eq_size]
    set p := fastParamsOf inp.N inp.D
    have hidx := List.mem_range.mp hi'
    have hNpos : 0 < p.N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
    have hbd (x : ℕ) (hx : x < p.N) : x / p.bandSz < p.T := by
      rw [show p.bandSz = bandSize p.L p.m from congrArg (p.K0v * ·) (N0_ten_mul p.m).symm,
        fastParams_T_eq inp]
      exact bandOf_lt_numBands (Nat.le_mul_of_pos_left _ (by decide)) inp.N x hx
    have htile : (idx / p.N) / p.bandSz * p.T + (idx % p.N) / p.bandSz < p.T * p.T := by
      nlinarith [hbd (idx / p.N) ((Nat.div_lt_iff_lt_mul hNpos).mpr hidx),
        hbd (idx % p.N) (Nat.mod_lt _ hNpos)]
    have hpk : QueryDigits.pack p.L msk ((idx / p.N) % p.N0v) ((idx % p.N) % p.N0v) < p.pow10 :=
      QueryDigits.pack_lt p.L msk _ _
    exact (Nat.size_le_size ((by dsimp only; nlinarith : _ ≤ p.pow10 * (p.T * p.T)).trans
      (fast_pow10_T2_le inp))).trans (fastLen_size_le inp)⟩

private theorem fastLeafProd_length (inp : RectMatMulInput) :
    (fastLeafProd inp).length =
      10 ^ (fastParamsOf inp.N inp.D).L *
        ((fastParamsOf inp.N inp.D).T * (fastParamsOf inp.N inp.D).T) := by
  simp only [fastLeafProd, List.length_zipWith, List.length_map, List.length_range, min_self]
  rfl

private theorem computableInO_fastDecode :
    ∃ d,
      ComputableInOWithOutput
      (fun inp => decodeBandC (fastParamsOf inp.N inp.D).L (fastLeafProd inp))
      encRectMatMulInput (encList encIntBin) (fastBox d) (fastBox d) := by
  obtain ⟨dL, hL_bin⟩ := fastParams_L_bin_box
  obtain ⟨dlp, hlp⟩ := computableInO_fastLeafProd
  exact computableInO_radixTransform_box
    (Tfn := fun inp : RectMatMulInput =>
      (fastParamsOf inp.N inp.D).T * (fastParamsOf inp.N inp.D).T)
    (by decide : 0 < 10) (le_rfl : 10 ≤ 10) (fun t _ => polyTime_chiCoeff t)
    (fun t _ s _ => abs_chiCoeff_le_one t s) hL_bin hlp fastLeafProd_length
    (BigOLe.of_le fast_pow10_T2_le) fastParams_L_O fastLeafProd_mem_size_le

/-- Native `MultiTapeTM` `ComputableInOWithOutput` certificate for `fastMatMul` in the `fastBox`
envelope. -/
theorem computableInO_fastMatMul :
    ∃ d, ComputableInOWithOutput fastMatMul encRectMatMulInput (encList encIntBin)
      (fastBox d) (fastBox d) := by
  obtain ⟨ddec, hdec⟩ := computableInO_fastDecode
  obtain ⟨doa, hoa⟩ := computableInO_fastOutAddrs
  obtain ⟨cLP, hcLP⟩ := fastLeafProd_mem_size_le
  have hdec_len : (fun inp => (decodeBandC (fastParamsOf inp.N inp.D).L
      (fastLeafProd inp)).length) ≼ fastLen := BigOLe.of_le fun inp => by
    dsimp only [decodeBandC, radixTransform]
    rw [length_iterate_radixStep (bIn := 10) (bOut := 10) (by decide : 0 < 10) chiCoeff
      (fastLeafProd inp) (fastLeafProd_length inp) le_rfl, Nat.sub_self, pow_zero, one_mul,
      mul_comm]
    exact fast_pow10_T2_le inp
  have hdec_mem : ∃ k, ∀ inp, ∀ z ∈ decodeBandC (fastParamsOf inp.N inp.D).L (fastLeafProd inp),
      (encIntBin z).length ≤ k * (fastWidth inp + 1) :=
    ⟨40 + cLP + 2, fun inp z hz => by
      have h := radixStep_iter_mem_len_le (bIn := 10) (bOut := 10)
        (fun t _ s _ => abs_chiCoeff_le_one t s) (hcLP inp) le_rfl z hz
      have h10s : (10 : ℕ).size = 4 := by decide
      have := clog4_max_le_size inp.D
      dsimp only [fastParamsOf, fastWidth] at h ⊢; nlinarith⟩
  obtain ⟨d, hres⟩ := computableInO_listMap_getD_box (0 : ℤ) hdec hoa ⟨60, fastLen_size_le⟩
    hdec_len hdec_mem (BigOLe.of_le fun inp => by simpa [fastOutAddrs] using fast_N2_le inp)
    fastOutAddrs_mem_len_le
  exact ⟨d, hres.of_enc_eq fun inp => congrArg (encList encIntBin) (by rw [fastMatMul])⟩

end Turing.MultiTapeTM
