/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul.Spec
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul.Fast
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul.Tables
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense rectangular integer matrix multiplication on multi-tape Turing machines

Realizes exact dense rectangular integer matrix multiplication `(N × D) × (D × N) → (N × N)`
directly on native multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInOWithOutput`) in
near-quadratic
time `O((N^2 + 1) * (N.size + maxEntryBits + 1)^c)` whenever `(4 * D)^9 ≤ N`, with a total
schoolbook fallback outside that regime.

## Representation and layout

`RectMatMulInput` (re-exported from `BigO.RectMatMul.Spec`) packages `(N, D, A, B)` encoded by
`encRectMatMulInput` (`encNat`, `encNat`, `encList encIntBin`, `encList encIntBin`):
* `A` is a flat row-major `N × D` integer list (`A[i * D + k]` is entry `(i, k)`).
* `B` is a flat row-major `D × N` integer list (`B[k * N + j]` is entry `(k, j)`).
* `rectMatMul inp` outputs the flat row-major `N × N` integer list `C` with
  `C[i * N + j] = ∑ k : Fin D, A.getD (i * D + k) 0 * B.getD (k * N + j) 0`.

## Multi-tape Turing machine realization

Choosing `m := Nat.clog 4 (max 1 D)` and `L := 10 * m`, we branch via `ComputableInOWithOutput.ite`
on
`(4 ^ m) ^ 9 ≤ N`:
1. In the dense Schönhage regime `(4 ^ m) ^ 9 ≤ N` (which includes `(4 * D) ^ 9 ≤ N` for `N ≥ 1`),
   `BigO.RectMatMul.Fast.fastMatMul` runs the 5-stage batched streaming/radix-sort pipeline over
   `Schonhage.DenseRect` (`BigO.RadixTransform`, `BigO.RectMatMul.Tables`).
2. Outside the regime, a streaming/radix-sort schoolbook fallback (`schoolbookMatMul`) computes the
   exact product in `O((N^2 * (D + 1) + |A| + |B| + 1) * poly(bit-width))`.

## Main definitions

* `Turing.MultiTapeTM.RectMatMulInput`, `.encRectMatMulInput`: flat row-major input record and
  binary-tape encoding (re-exported from `BigO.RectMatMul.Spec`).
* `Turing.MultiTapeTM.rectMatMul`: total flat row-major `(N × D) × (D × N)` integer product.
* `Turing.MultiTapeTM.maxEntryBits`, `.rectMatMulTime`: entry bit-width and time/space envelope.

## Main results

* `Turing.MultiTapeTM.length_rectMatMul`, `.rectMatMul_eq_mul`: exact dimension and entrywise
  matrix-product specification.
* `Turing.MultiTapeTM.rectMatMulTime_le_of_regime`: simplification of `rectMatMulTime` to
  `O((N^2 + 1) * (N.size + maxEntryBits + 1)^c)` whenever `(4 * D)^9 ≤ N` and `|A|, |B| ≤ N * D`.
* `Turing.MultiTapeTM.computableInO_rectMatMul`: unconditional native `MultiTapeTM`
  `ComputableInOWithOutput`
  certificate for `rectMatMul`.

## References

* Realizes the exact rank-10 tensor decomposition specialized in
  `CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect` ([AlmanWilliams2026,
  Section 2]).
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
open ComputableInPolyTime

/-! ### Schoolbook fallback and unconditional `computableInO_rectMatMul` -/

private def schoolbookProds (inp : RectMatMulInput) : List ℤ :=
  let triples := List.range (inp.N * inp.N * inp.D)
  let vA := (triples.map fun t => (t / inp.D / inp.N) * inp.D + t % inp.D).map
    fun a => inp.A.getD a 0
  let vB := (triples.map fun t => (t % inp.D) * inp.N + (t / inp.D % inp.N)).map
    fun a => inp.B.getD a 0
  List.zipWith (· * ·) vA vB

private def schoolbookMatMul (inp : RectMatMulInput) : List ℤ :=
  if inp.D = 0 then (List.range (inp.N * inp.N)).map fun _ => (0 : ℤ)
  else radixLinearPass inp.D (fun _ => 1) (schoolbookProds inp)

private theorem schoolbookMatMul_eq_rectMatMul (inp : RectMatMulInput) :
    schoolbookMatMul inp = rectMatMul inp := by
  by_cases hD0 : inp.D = 0
  · simp [schoolbookMatMul, rectMatMul, hD0]
  · rw [schoolbookMatMul, ite_eq_right hD0]
    obtain ⟨hlen, hget⟩ := radixLinearPass_spec (Q := inp.N * inp.N) (Nat.pos_of_ne_zero hD0)
      (fun _ => 1) (schoolbookProds inp) (by simp [schoolbookProds, mul_comm])
    refine List.ext_getElem? fun idx => ?_
    by_cases hidx : idx < inp.N * inp.N
    · rw [hget idx hidx]
      simp only [rectMatMul, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
        List.sum_map_range, one_mul]
      refine congrArg some (Finset.sum_congr rfl fun k _ => ?_)
      have hdiv : (idx * inp.D + k.val) / inp.D = idx := Nat.mul_add_div_of_lt idx k.isLt
      have hmod : (idx * inp.D + k.val) % inp.D = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      rw [List.getD_eq_getElem?_getD, schoolbookProds, mul_comm inp.D idx, List.getElem?_zipWith,
        List.getElem?_map, List.getElem?_map, List.getElem?_map, List.getElem?_map,
        List.getElem?_range (by nlinarith [k.isLt])]
      simp [hdiv, hmod]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private def schoolLen (inp : RectMatMulInput) : ℕ :=
  inp.N ^ 2 * (inp.D + 1) + inp.A.length + inp.B.length + 1

private abbrev schoolBox (d : ℕ) (inp : RectMatMulInput) : ℕ :=
  linearPolyBox (encRectMatMulInput inp).length (schoolLen inp) (fastWidth inp) d

private theorem schoolLen_size_le (inp : RectMatMulInput) :
    (schoolLen inp).size ≤ 10 * (fastWidth inp + 1) := by
  have hN2 : inp.N ^ 2 < 2 ^ (2 * inp.N.size) :=
    (Nat.pow_lt_pow_left (Nat.lt_size_self _) (by decide)).trans_eq (by rw [← pow_mul, mul_comm])
  have hD1 : inp.D + 1 < 2 ^ (inp.D.size + 1) := by
    rw [pow_succ]; have := Nat.lt_size_self inp.D; omega
  have h1 : inp.N ^ 2 * (inp.D + 1) < 2 ^ (2 * inp.N.size + inp.D.size + 1) := by
    rw [show 2 * inp.N.size + inp.D.size + 1 = 2 * inp.N.size + (inp.D.size + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hN2 hD1
  have hpow (k : ℕ) (hk : k ≤ 10 * (fastWidth inp + 1) - 3) :
      2 ^ k ≤ 2 ^ (10 * (fastWidth inp + 1) - 3) := Nat.pow_le_pow_right (by decide) hk
  have h1' := h1.trans_le (hpow _ (by dsimp only [fastWidth]; omega))
  have hA := (Nat.lt_size_self inp.A.length).trans_le (hpow _ (by dsimp only [fastWidth]; omega))
  have hB := (Nat.lt_size_self inp.B.length).trans_le (hpow _ (by dsimp only [fastWidth]; omega))
  have h8 : 2 ^ (10 * (fastWidth inp + 1)) = 8 * 2 ^ (10 * (fastWidth inp + 1) - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hpos : 1 ≤ 2 ^ (10 * (fastWidth inp + 1) - 3) := Nat.one_le_two_pow
  exact Nat.size_le.mpr (by dsimp only [schoolLen]; omega)

private theorem schoolSide_query_mem_le (isB : Bool) :
    ∃ c, ∀ inp : RectMatMulInput, ∀ a ∈ (List.range (inp.N * inp.N * inp.D)).map (fun t =>
      if isB then (t % inp.D) * inp.N + (t / inp.D % inp.N)
      else (t / inp.D / inp.N) * inp.D + t % inp.D),
      (encNat a).length ≤ c * (fastWidth inp + 1) :=
  ⟨10, fun inp a ha => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [length_encNat_eq_size]
    have hlt := List.mem_range.mp ht
    have hDpos : 0 < inp.D := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
    have hNpos : 0 < inp.N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
    have h1 : t / inp.D < inp.N * inp.N := (Nat.div_lt_iff_lt_mul hDpos).mpr hlt
    have h2 : t / inp.D / inp.N < inp.N := (Nat.div_lt_iff_lt_mul hNpos).mpr h1
    have h3 : t % inp.D < inp.D := Nat.mod_lt t hDpos
    have h4 : t / inp.D % inp.N < inp.N := Nat.mod_lt _ hNpos
    have hND : inp.N * inp.D ≤ inp.N ^ 2 * (inp.D + 1) := by
      have : inp.N ≤ inp.N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hNpos
      nlinarith
    have hle : (if isB then t % inp.D * inp.N + t / inp.D % inp.N
        else t / inp.D / inp.N * inp.D + t % inp.D) ≤ schoolLen inp := by
      cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, schoolLen] <;> nlinarith
    exact (Nat.size_le_size hle).trans (schoolLen_size_le inp)⟩

private theorem computableInO_schoolSide (isB : Bool) :
    ∃ d, ComputableInOWithOutput (fun inp : RectMatMulInput =>
        ((List.range (inp.N * inp.N * inp.D)).map fun t =>
          if isB then (t % inp.D) * inp.N + (t / inp.D % inp.N)
          else (t / inp.D / inp.N) * inp.D + t % inp.D).map
          fun a => (if isB then inp.B else inp.A).getD a 0)
      encRectMatMulInput (encList encIntBin) (schoolBox d) (schoolBox d) := by
  have hND := computableInO_prod_box (inputN_box (Lfn := schoolLen) (Wfn := fastWidth))
    (inputD_box (Lfn := schoolLen) (Wfn := fastWidth))
  have hND_sz : (fun inp => (encProd encNat encNat (inp.N, inp.D)).length) ≼ fastWidth :=
    ⟨4, fun inp => by dsimp only [fastWidth]; enc_len [length_encNat_eq_size]⟩
  obtain ⟨dn2d, _, hn2d_deg⟩ :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.1 * p.2)
      (encProd encNat encNat) encNat).exists_degree
  have hN2D_le : (fun inp : RectMatMulInput => inp.N * inp.N * inp.D) ≼ schoolLen :=
    ⟨1, fun inp => by dsimp only [schoolLen]; rw [sq]; nlinarith⟩
  obtain ⟨dt, ht⟩ := computableInO_listRange_box
    (computableInO_comp_polyBox hND hn2d_deg.inO (hND_sz.add (BigOLe.const 1 _))) hN2D_le
    ⟨10, fun inp => by
      dsimp only
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (by dsimp only [schoolLen]; rw [sq]; nlinarith)).trans
        (schoolLen_size_le inp)⟩
  have ht_len : (fun inp => (List.range (inp.N * inp.N * inp.D)).length) ≼ schoolLen :=
    (BigOLe.of_le fun _ => by simp).trans hN2D_le
  have ht_mem : ∃ c, ∀ inp, ∀ t ∈ List.range (inp.N * inp.N * inp.D),
      (encNat t).length ≤ c * (fastWidth inp + 1) :=
    ⟨10, fun inp t ht => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size ((List.mem_range.mp ht).le.trans
        (by dsimp only [schoolLen]; rw [sq]; nlinarith))).trans (schoolLen_size_le inp)⟩
  have hq_poly : ComputableInPolyTime (fun ((N, D), t) =>
      if isB then (t % D) * N + (t / D % N)
      else (t / D / N) * D + t % D)
      (encProd (encProd encNat encNat) encNat) encNat := by
    have hN := (fst encNat encNat).comp (fst (encProd encNat encNat) encNat)
    have hD := (snd encNat encNat).comp (fst (encProd encNat encNat) encNat)
    have ht' := snd (encProd encNat encNat) encNat
    cases isB
    · exact (binary_add' (binary_mul' (binary_div' (binary_div' ht' hD) hN) hD)
        (binary_mod' ht' hD)).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl
    · exact (binary_add' (binary_mul' (binary_mod' ht' hD) hN)
        (binary_mod' (binary_div' ht' hD) hN)).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl
  obtain ⟨dq, hq⟩ := computableInO_streamMapWith_box hND ht hq_poly hND_sz ht_len ht_mem
  have hsrc : ComputableInOWithOutput (fun inp : RectMatMulInput => if isB then inp.B else inp.A)
      encRectMatMulInput (encList encIntBin) (schoolBox 1) (schoolBox 1) := by
    cases isB <;> [exact inputA_box; exact inputB_box]
  exact computableInO_listMap_getD_box (0 : ℤ) hsrc hq ⟨10, schoolLen_size_le⟩
    ⟨1, fun inp => by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, schoolLen] <;> omega⟩
    (inputSide_mem_len_le isB) ((BigOLe.of_le fun _ => by simp).trans ht_len)
    (schoolSide_query_mem_le isB)

private theorem computableInO_schoolbookProds :
    ∃ d, ComputableInOWithOutput schoolbookProds encRectMatMulInput (encList encIntBin)
      (schoolBox d) (schoolBox d) := by
  obtain ⟨dvA, hvA⟩ := computableInO_schoolSide false
  obtain ⟨dvB, hvB⟩ := computableInO_schoolSide true
  have hlen : (fun inp : RectMatMulInput => (List.range (inp.N * inp.N * inp.D)).length) ≼
      schoolLen := ⟨1, fun inp => by simp [schoolLen, sq]; nlinarith⟩
  exact computableInO_listZipWith_box hvA hvB intBin_mul ⟨10, schoolLen_size_le⟩
    ((BigOLe.of_le fun _ => by simp).trans hlen)
    (mem_map_getD_len_le encIntBin 0 (inputSide_mem_len_le false))
    ((BigOLe.of_le fun _ => by simp).trans hlen)
    (mem_map_getD_len_le encIntBin 0 (inputSide_mem_len_le true))

private theorem computableInO_schoolbookSum :
    ∃ d,
      ComputableInOWithOutput (fun inp => radixLinearPass inp.D (fun _ => 1) (schoolbookProds inp))
      encRectMatMulInput (encList encIntBin) (schoolBox d) (schoolBox d) := by
  obtain ⟨dp, hp⟩ := computableInO_schoolbookProds
  exact computableInO_chunkSum_box (inputD_box (Lfn := schoolLen) (Wfn := fastWidth)) hp
    ⟨10, schoolLen_size_le⟩
    ⟨1, fun inp => (length_encNat_eq_size inp.D).le.trans (by dsimp only [fastWidth]; omega)⟩
    (BigOLe.of_le fun inp => by simp [schoolbookProds, schoolLen, sq]; nlinarith)
    ⟨3, fun inp z hz => by
      obtain ⟨a, ha, b, hb, rfl⟩ := List.exists_of_mem_zipWith hz
      obtain ⟨iA, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨iB, _, rfl⟩ := List.mem_map.mp hb
      have hA := inputSide_getD_bits_le false inp iA
      have hB := inputSide_getD_bits_le true inp iB
      simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
      exact (length_encIntBin _).le.trans
        ((Nat.add_le_add_right (Int.size_natAbs_mul_le _ _) 1).trans
          (by dsimp only [fastWidth]; omega))⟩

private theorem computableInO_schoolbookMatMul :
    ∃ d, ComputableInOWithOutput schoolbookMatMul encRectMatMulInput (encList encIntBin)
      (schoolBox d) (schoolBox d) := by
  obtain ⟨dcs, hsum⟩ := computableInO_schoolbookSum
  obtain ⟨dd0, _, hd0_deg⟩ :=
    ((id' (encIn := encNat)).decide_eq' (const 0)).exists_degree
  have hD0 := computableInO_comp_polyBox (inputD_box (Lfn := schoolLen) (Wfn := fastWidth))
    hd0_deg.inO ⟨2, fun inp => by
      dsimp only; rw [length_encNat_eq_size]; dsimp only [fastWidth]; omega⟩
  obtain ⟨dn2, _, hn2_deg⟩ :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => n * n) encNat encNat).exists_degree
  have hN2 := computableInO_comp_polyBox (inputN_box (Lfn := schoolLen) (Wfn := fastWidth))
    hn2_deg.inO ⟨2, fun inp => by
      dsimp only; rw [length_encNat_eq_size]; dsimp only [fastWidth]; omega⟩
  obtain ⟨drn, hrn⟩ := computableInO_listRange_box hN2
    ⟨1, fun inp => by dsimp only [schoolLen]; rw [sq]; nlinarith⟩
    ⟨2, fun inp => (length_encNat_eq_size _).le.trans
      ((Nat.size_mul_le inp.N inp.N).trans (by dsimp only [fastWidth]; omega))⟩
  obtain ⟨dz, hz⟩ := computableInO_streamMap_box hrn (const (encOut := encIntBin) (0 : ℤ))
    ⟨1, fun inp => by simp [schoolLen, sq]; nlinarith⟩
    ⟨2, fun inp a ha => (length_encNat_eq_size a).le.trans
      ((Nat.size_le_size (List.mem_range.mp ha).le).trans
        ((Nat.size_mul_le inp.N inp.N).trans (by dsimp only [fastWidth]; omega)))⟩
  let Dtot := max (max (max (max 1 dd0) 1) dz) dcs
  have hle (d0 : ℕ) (hd0 : d0 ≤ Dtot) : schoolBox d0 ≼ schoolBox Dtot :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd0
  have hweaken : (fun inp => schoolBox (max (max 1 dd0) 1) inp +
      if decide (inp.D = 0) then schoolBox dz inp else schoolBox dcs inp) ≼ schoolBox Dtot :=
    (hle _ (by omega)).add (BigOLe.ite _ (hle _ (by omega)) (hle _ (by omega)))
  exact ⟨Dtot, ((hD0.ite hz hsum).of_enc_eq fun inp =>
    congrArg (encList encIntBin) (by simp [schoolbookMatMul])).weaken hweaken hweaken⟩

private theorem length_encRectMatMulInput_le (inp : RectMatMulInput) :
    (encRectMatMulInput inp).length ≤
      32 * ((inp.A.length + inp.B.length + 1) * fastWidth inp) := by
  have hside (b : Bool) : (encList encIntBin (if b then inp.B else inp.A)).length ≤
      (if b then inp.B else inp.A).length * (2 * (fastWidth inp + 1) + 1) :=
    length_encList_le_mul encIntBin le_rfl fun z hz => by
      rw [length_encIntBin]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;>
        (have := le_listMax (f := fun y : ℤ => y.natAbs.size) hz
         dsimp only [fastWidth, maxEntryBits]; omega)
  have hA := hside false
  have hB := hside true
  simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
  have henc : (encRectMatMulInput inp).length ≤
      8 * inp.N.size + 4 * inp.D.size +
        2 * (encList encIntBin inp.A).length + (encList encIntBin inp.B).length + 10 := by
    enc_len [encRectMatMulInput_apply, encRectMatMulInputFields, length_encNat_eq_size]
  dsimp only [fastWidth] at *
  nlinarith

private theorem rectMatMul_combined_bound {df ds dr c : ℕ}
    (hc : max (df + 1) (max ds (max dr 1)) ≤ c) :
    (fun inp => ((encRectMatMulInput inp).length + (4 * fastWidth inp + 1) ^ dr) +
      if decide ((4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N) then fastBox df inp
      else schoolBox ds inp) ≼ rectMatMulTime c := by
  have hW1 (inp : RectMatMulInput) : 1 ≤ fastWidth inp := Nat.le_add_left 1 _
  have hWpow (inp : RectMatMulInput) (a k : ℕ) (ha : 1 ≤ a) (hk : k ≤ c) :
      (a * fastWidth inp) ^ k ≤ a ^ c * fastWidth inp ^ c :=
    (Nat.mul_pow a _ k).le.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right ha hk) (Nat.pow_le_pow_right (hW1 inp) hk))
  have hW1pow (inp : RectMatMulInput) (k : ℕ) (hk : k ≤ c) :
      (fastWidth inp + 1) ^ k ≤ 2 ^ c * fastWidth inp ^ c :=
    (Nat.pow_le_pow_left (by have := hW1 inp; omega) k).trans (hWpow inp 2 k (by decide) hk)
  have hbase_ge (inp : RectMatMulInput) :
      inp.A.length + inp.B.length + 1 ≤
        if (4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N then
          inp.N ^ 2 + inp.A.length + inp.B.length + 1
        else inp.N ^ 2 * (inp.D + 1) + inp.A.length + inp.B.length + 1 := by
    split_ifs <;> omega
  have hE : (fun inp => (encRectMatMulInput inp).length) ≼ rectMatMulTime c :=
    ⟨32, fun inp => (length_encRectMatMulInput_le inp).trans (Nat.mul_le_mul_left 32
      ((Nat.mul_le_mul (hbase_ge inp) (Nat.le_self_pow (by omega) _)).trans (Nat.le_succ _)))⟩
  have h4 : (fun inp => (4 * fastWidth inp + 1) ^ dr) ≼ rectMatMulTime c :=
    ⟨5 ^ c, fun inp => ((Nat.pow_le_pow_left (by have := hW1 inp; omega) dr).trans
      (hWpow inp 5 dr (by decide) (by omega))).trans (Nat.mul_le_mul_left _
        ((Nat.le_mul_of_pos_left _ (by have := hbase_ge inp; omega)).trans (Nat.le_succ _)))⟩
  have hbr : (fun inp => if decide ((4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N) then
      (fastLen inp + 1) * (fastWidth inp + 1) ^ df
    else (schoolLen inp + 1) * (fastWidth inp + 1) ^ ds) ≼ rectMatMulTime c := by
    refine ⟨331 * 2 ^ c, fun inp => ?_⟩
    dsimp only [rectMatMulTime]
    by_cases hreg' : (4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N
    · simp only [hreg', decide_true, ↓reduceIte]
      change _ ≤ 331 * 2 ^ c * ((inp.N ^ 2 + inp.A.length + inp.B.length + 1) *
        fastWidth inp ^ c + 1)
      have hfl1 : fastLen inp + 1 ≤
          331 * (inp.N ^ 2 + inp.A.length + inp.B.length + 1) * fastWidth inp := by
        nlinarith [fastLen_le_of_regime hreg', hW1 inp]
      have hpw : fastWidth inp * (fastWidth inp + 1) ^ df ≤ 2 ^ c * fastWidth inp ^ c :=
        ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_eq (pow_succ' _ _).symm).trans
          (hW1pow inp (df + 1) (by omega))
      exact ((Nat.mul_le_mul_right _ hfl1).trans (by
        rw [mul_assoc]; exact (Nat.mul_le_mul_left _ hpw).trans_eq (by ring))).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · simp only [hreg', decide_false, Bool.false_eq_true, ↓reduceIte]
      change _ ≤ 331 * 2 ^ c * ((inp.N ^ 2 * (inp.D + 1) + inp.A.length + inp.B.length + 1) *
        fastWidth inp ^ c + 1)
      exact ((Nat.mul_le_mul (by dsimp only [schoolLen]; omega : schoolLen inp + 1 ≤
          331 * (inp.N ^ 2 * (inp.D + 1) + inp.A.length + inp.B.length + 1))
        (hW1pow inp ds (by omega))).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
  refine (BigOLe.of_le fun inp => ?_).trans ((hE.add h4).add (hE.add hbr))
  dsimp only [fastBox, schoolBox, linearPolyBox]
  split_ifs <;> omega

/-- **Unconditional native `MultiTapeTM` dense rectangular integer matrix multiplication**:
computes `rectMatMul` in time and space `O(rectMatMulTime c)` (which simplifies to
`O((N ^ 2 + 1) * (N.size + maxEntryBits + 1) ^ c)` on all valid inputs satisfying `(4 * D) ^ 9 ≤ N`
via `rectMatMulTime_le_of_regime`). -/
theorem computableInO_rectMatMul :
    ∃ c, ComputableInOWithOutput rectMatMul encRectMatMulInput (encList encIntBin)
      (rectMatMulTime c) (rectMatMulTime c) := by
  obtain ⟨df, hf⟩ := computableInO_fastMatMul
  obtain ⟨ds, hs⟩ := computableInO_schoolbookMatMul
  obtain ⟨dr, _, hr_deg⟩ :=
    (binary_le' (binary_pow' (binary_pow' (const 4)
      (polyTime_clog4.comp (binary_max' (const 1) (snd encNat encNat)))) (const 9))
      (fst _ _)).exists_degree
  have hreg_le : (fun inp : RectMatMulInput =>
      ((encRectMatMulInput inp).length + (encRectMatMulInput inp).length) +
        ((encProd encNat encNat (inp.N, inp.D)).length + 1) ^ dr) ≼
      fun inp => (encRectMatMulInput inp).length + (4 * fastWidth inp + 1) ^ dr :=
    ⟨2, fun inp => by
      dsimp only
      have hp := Nat.pow_le_pow_left (by
        dsimp only [fastWidth]; enc_len [length_encNat_eq_size] :
        (encProd encNat encNat (inp.N, inp.D)).length + 1 ≤ 4 * fastWidth inp + 1) dr
      omega⟩
  have hreg := (hr_deg.inO.comp (encRectMatMulInput_N_inO.prod encRectMatMulInput_D_inO)).weaken
    hreg_le hreg_le
  let c := max (df + 1) (max ds (max dr 1))
  have hbound := rectMatMul_combined_bound (df := df) (ds := ds) (dr := dr) (c := c) le_rfl
  refine ⟨c, ((hreg.ite hf hs).of_enc_eq fun inp => congrArg (encList encIntBin) ?_).weaken
    hbound hbound⟩
  split_ifs
  · exact (fastMatMul_eq_rectMatMul inp).symm
  · exact (schoolbookMatMul_eq_rectMatMul inp).symm

end Turing.MultiTapeTM
