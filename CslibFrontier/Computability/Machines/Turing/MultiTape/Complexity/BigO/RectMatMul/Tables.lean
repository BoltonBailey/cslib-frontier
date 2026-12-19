/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time Schönhage digit, parameter, and streaming mask-table primitives

Provides the `Turing.MultiTapeTM` polynomial-time and streaming `linearPolyBox` realizations of
the scalar tables and coordinate maps from `Schonhage.DenseRect` consumed by `BigO.RectMatMul.Fast`
and `BigO.RectMatMul`.

## Main definitions

* `Turing.MultiTapeTM.encBandParts`: framed binary encoding of `BandDigits.Parts`.
* `Turing.MultiTapeTM.PackInput`, `.encPackInput`: input record and encoding for `QueryDigits.pack`.
* `Turing.MultiTapeTM.maskScan`: single-pass streaming scan building `MaskTable.lookup` or the
  ordered list of selected masks.
* `Turing.MultiTapeTM.FastParams`, `.encFastParams`, `.fastParamsOf`: precomputed scalar bundle
  for the dense Schönhage regime at `L = 10 * m`, `m = Nat.clog 4 (max 1 D)`.
* `Turing.MultiTapeTM.bandQueryAddr`: band-gather addressing map for `flatA` and `flatB`.

## Main results

* `Turing.MultiTapeTM.polyTime_clog4`, `.clog4_max_le_size`: polynomial-time base-4 ceiling log.
* `Turing.MultiTapeTM.polyTime_parts`, `.polyTime_pack`: polynomial-time digit splitting and
  query-digit packing.
* `Turing.MultiTapeTM.polyTime_phiCoeff`, `.polyTime_psiCoeff`, `.polyTime_chiCoeff`: polynomial-
  time tensor coefficient tables.
* `Turing.MultiTapeTM.maskScan_false_getElem?`, `.maskScan_true_selectedMask`,
  `.computableInO_maskScan_box`: specification and `linearPolyBox` realization of `maskScan`.
* `Turing.MultiTapeTM.polyTime_fastParamsOf`, `.length_encFastParams_le`,
  `.polyTime_bandQueryAddr`: polynomial-time parameter and address computation.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
open ComputableInPolyTime

/-! ### 1. Base-4 log, digit decomposition, query packing, and coefficient tables -/

/-- Base-4 ceiling logarithm from binary `ℕ` to unary `ℕ` is polynomial-time computable. -/
theorem polyTime_clog4 : ComputableInPolyTime (Nat.clog 4) encNat encUnary :=
  ((unary_div_const 2).comp (unary_add.comp (binary_clog_two.prod (const 1)))).of_enc_eq
    fun k => congrArg encUnary (by simpa using Nat.clog_pow_left 2 2 k)

/-- `Nat.clog 4 (max 1 D)` is bounded by the binary bit-width `D.size`. -/
theorem clog4_max_le_size (D : ℕ) : Nat.clog 4 (max 1 D) ≤ D.size := by
  have h4 : Nat.clog 4 (max 1 D) = (Nat.clog 2 (max 1 D) + 1) / 2 := by
    simpa using Nat.clog_pow_left 2 2 (max 1 D)
  rw [h4]
  have h1 : Nat.clog 2 (max 1 D) ≤ D.size := by
    rcases Nat.eq_zero_or_pos D with rfl | hpos
    · decide
    · rw [max_eq_right hpos]
      exact Nat.clog_le_of_le_pow (Nat.lt_size_self D).le
  omega

/-- Binary-tape encoding of `BandDigits.Parts`: framed binary `mask`, `outer`, and `inner`. -/
enc_structure encBandParts : BandDigits.Parts where
  mask : encNat, outer : encNat, inner : encNat

private def partsFoldStep (st : BandDigits.Parts) (d : ℕ) : BandDigits.Parts :=
  let d' := d % 7
  if d' < 3 then ⟨2 * st.mask, d' + 3 * st.outer, st.inner⟩
  else ⟨1 + 2 * st.mask, st.outer, (d' - 3) + 4 * st.inner⟩

private theorem foldl_partsFoldStep_eq (L a : ℕ) :
    (BandDigits.sevenDigits L a).reverse.foldl partsFoldStep ⟨0, 0, 0⟩ = BandDigits.parts L a := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    rw [BandDigits.sevenDigits, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih]
    have hlt : a % 7 < 7 := Nat.mod_lt a (by decide)
    simp only [partsFoldStep, BandDigits.parts, Nat.mod_eq_of_lt hlt]

private theorem size_add_mul_le (b c acc d : ℕ) (hb : b.size ≤ c) (hd : d.size ≤ c) :
    (d + b * acc).size ≤ acc.size + 2 * c + 1 := by
  have hm := Nat.size_mul_le b acc
  have ha := Nat.size_add_le d (b * acc)
  omega

private theorem polyTime_sevenDigitsRev :
    ComputableInPolyTime (fun p : ℕ × ℕ => (BandDigits.sevenDigits p.1 p.2).reverse)
      (encProd encUnary encNat) (encList encNat) := by
  let digStep (s : ℕ × List ℕ) : ℕ × List ℕ := (s.1 / 7, s.1 % 7 :: s.2)
  have hdig (L a : ℕ) (ds : List ℕ) :
      digStep^[L] (a, ds) = (a / 7 ^ L, (BandDigits.sevenDigits L a).reverse ++ ds) := by
    induction L generalizing a ds with
    | zero => simp [BandDigits.sevenDigits]
    | succ L ih =>
      rw [Function.iterate_succ_apply, ih, BandDigits.sevenDigits, List.reverse_cons,
        List.append_assoc, List.singleton_append, pow_succ', ← Nat.div_div_eq_div_mul]
  have hdigStep : ComputableInPolyTime digStep (encProd encNat (encList encNat))
      (encProd encNat (encList encNat)) := by polytime [digStep]
  exact ((snd encNat (encList encNat)).comp
    (iterate_of_bounded_growth (fst encUnary encNat) ((snd encUnary encNat).prod (const []))
      hdigStep (growth := 8) fun ⟨cur, ds⟩ => by
        have h1 : (cur / 7).size ≤ cur.size := Nat.size_le_size (Nat.div_le_self cur 7)
        have h2 : (cur % 7).size ≤ 3 :=
          Nat.size_le.mpr ((Nat.mod_lt cur (by decide)).trans (by decide))
        dsimp only [digStep]
        enc_len [length_encNat_eq_size])).of_enc_eq fun ⟨L, a⟩ => by
    simp only [Function.comp_apply, hdig, List.append_nil]

/-- Base-7 band-digit splitting `BandDigits.parts L a` (unary `L`, binary `a`) is polynomial-time
computable. -/
theorem polyTime_parts :
    ComputableInPolyTime (fun p : ℕ × ℕ => BandDigits.parts p.1 p.2)
      (encProd encUnary encNat) encBandParts := by
  have hfoldStep : ComputableInPolyTime (fun q : BandDigits.Parts × ℕ => partsFoldStep q.1 q.2)
      (encProd encBandParts encNat) encBandParts := by
    dsimp only [partsFoldStep]
    exact ite_decide (binary_lt' (by polytime) (by polytime))
      (encBandParts_mk_polyTime (by polytime) (by polytime) (by polytime))
      (encBandParts_mk_polyTime (by polytime) (by polytime) (by polytime))
  have hfold := foldl_of_bounded_growth polyTime_sevenDigitsRev (const ⟨0, 0, 0⟩) hfoldStep
    (growth := 22) fun ⟨m, o, i⟩ d => by
      have hd : (d % 7).size ≤ 3 := Nat.size_le.mpr ((Nat.mod_lt d (by decide)).trans (by decide))
      have hm1 : (2 * m).size ≤ m.size + 2 :=
        (Nat.size_mul_le 2 m).trans (by rw [show (2 : ℕ).size = 2 by decide]; omega)
      have hm2 : (1 + 2 * m).size ≤ m.size + 5 :=
        size_add_mul_le 2 2 m 1 (by decide) (by decide)
      have ho1 : (d % 7 + 3 * o).size ≤ o.size + 7 :=
        size_add_mul_le 3 3 o (d % 7) (by decide) hd
      have hi1 : (d % 7 - 3 + 4 * i).size ≤ i.size + 7 :=
        size_add_mul_le 4 3 i (d % 7 - 3) (by decide)
          ((Nat.size_le_size (Nat.sub_le _ _)).trans hd)
      dsimp only [partsFoldStep]
      split_ifs <;> enc_len [encBandParts_apply, encBandPartsFields, length_encNat_eq_size]
  exact hfold.of_enc_eq fun ⟨L, a⟩ => congrArg encBandParts (foldl_partsFoldStep_eq L a).symm

/-- Input record for `QueryDigits.pack L mask row col`. -/
structure PackInput where
  /-- Tensor depth `L`. -/
  L : ℕ
  /-- Binary inner-level mask. -/
  mask : ℕ
  /-- Compressed base-3 row offset. -/
  row : ℕ
  /-- Compressed base-3 column offset. -/
  col : ℕ
  deriving DecidableEq

/-- Framed tape encoding of `PackInput` (`L` unary; `mask`, `row`, `col` binary). -/
enc_structure encPackInput : PackInput where
  L : encUnary, mask : encNat, row : encNat, col : encNat

private structure PackState where
  mask : ℕ
  row : ℕ
  col : ℕ
  digits : List ℕ

private enc_structure encPackState : PackState where
  mask : encNat, row : encNat, col : encNat, digits : (encList encNat)

private def packDigStep (s : PackState) : PackState :=
  if s.mask % 2 = 0 then
    ⟨s.mask / 2, s.row / 3, s.col / 3, (3 * (s.row % 3) + s.col % 3) :: s.digits⟩
  else ⟨s.mask / 2, s.row, s.col, 9 :: s.digits⟩

private theorem packDigStep_fold_eq (L m r c : ℕ) :
    (packDigStep^[L] ⟨m, r, c, []⟩).digits.foldl (fun acc x => x % 10 + 10 * acc) 0 =
      QueryDigits.pack L m r c := by
  have hshift (L m r c : ℕ) (ds : List ℕ) :
      (packDigStep^[L] ⟨m, r, c, ds⟩).digits = (packDigStep^[L] ⟨m, r, c, []⟩).digits ++ ds := by
    induction L generalizing m r c ds with
    | zero => simp
    | succ L ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      dsimp only [packDigStep]
      split_ifs <;> rw [ih, ih _ _ _ [_], List.append_assoc, List.singleton_append]
  induction L generalizing m r c with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply, QueryDigits.pack]
    dsimp only [packDigStep]
    split_ifs with h0
    · have hd : 3 * (r % 3) + c % 3 < 10 := by omega
      rw [hshift, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.mod_eq_of_lt hd, ih]
    · rw [hshift, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.mod_eq_of_lt (by decide : 9 < 10), ih]

/-- Base-10 output-query packing `QueryDigits.pack` is polynomial-time computable on `PackInput`. -/
theorem polyTime_pack :
    ComputableInPolyTime (fun p : PackInput => QueryDigits.pack p.L p.mask p.row p.col)
      encPackInput encNat := by
  have hdigStep : ComputableInPolyTime packDigStep encPackState encPackState := by
    change ComputableInPolyTime (fun s : PackState => if s.mask % 2 = 0 then
        ⟨s.mask / 2, s.row / 3, s.col / 3, (3 * (s.row % 3) + s.col % 3) :: s.digits⟩
      else ⟨s.mask / 2, s.row, s.col, 9 :: s.digits⟩) encPackState encPackState
    exact ite_decide
      ((by polytime : ComputableInPolyTime (fun s : PackState => s.mask % 2) encPackState encNat
        ).decide_eq' (const 0))
      (encPackState_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime))
      (encPackState_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime))
  have hinit : ComputableInPolyTime (fun p : PackInput => (⟨p.mask, p.row, p.col, []⟩ : PackState))
      encPackInput encPackState := by polytime
  have hlist : ComputableInPolyTime (fun p : PackInput =>
      (packDigStep^[p.L] ⟨p.mask, p.row, p.col, []⟩).digits) encPackInput (encList encNat) :=
    encPackState_digits_polyTime
      (iterate_of_bounded_growth (encPackInput_L_polyTime id') hinit hdigStep
        (growth := 12) fun ⟨m, r, c, ds⟩ => by
          have hm1 : (m / 2).size ≤ m.size := Nat.size_le_size (Nat.div_le_self _ _)
          have hr1 : (r / 3).size ≤ r.size := Nat.size_le_size (Nat.div_le_self _ _)
          have hc1 : (c / 3).size ≤ c.size := Nat.size_le_size (Nat.div_le_self _ _)
          have hd0 : (3 * (r % 3) + c % 3).size ≤ 4 := Nat.size_le.mpr (by omega)
          have hd9 : (9 : ℕ).size ≤ 4 := by decide
          dsimp only [packDigStep]
          split_ifs <;> enc_len [encPackState_apply, encPackStateFields, length_encNat_eq_size])
  have hfoldStep : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 % 10 + 10 * q.1)
      (encProd encNat encNat) encNat := by polytime
  have hfold := foldl_of_bounded_growth (step := fun acc d => d % 10 + 10 * acc)
    hlist (const 0) hfoldStep (growth := 9) fun acc d => by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      exact size_add_mul_le 10 4 acc (d % 10) (by decide)
        (Nat.size_le.mpr ((Nat.mod_lt d (by decide)).trans (by decide)))
  exact hfold.of_enc_eq fun ⟨L, m, r, c⟩ => congrArg encNat (packDigStep_fold_eq L m r c).symm

/-- Each row `phiCoeff t` of the left-encoder coefficient table is polynomial-time computable. -/
theorem polyTime_phiCoeff (t : ℕ) : ComputableInPolyTime (phiCoeff t) encNat encIntBin :=
  polyTime_mod_table (by decide : 0 < 7) (phiCoeff t) fun s => by simp [phiCoeff]

/-- Each row `psiCoeff t` of the right-encoder coefficient table is polynomial-time computable. -/
theorem polyTime_psiCoeff (t : ℕ) : ComputableInPolyTime (psiCoeff t) encNat encIntBin :=
  polyTime_mod_table (by decide : 0 < 7) (psiCoeff t) fun s => by simp [psiCoeff]

/-- Each row `chiCoeff t` of the decoder coefficient table is polynomial-time computable. -/
theorem polyTime_chiCoeff (t : ℕ) : ComputableInPolyTime (chiCoeff t) encNat encIntBin :=
  polyTime_mod_table (by decide : 0 < 10) (chiCoeff t) fun s => by simp [chiCoeff]

/-! ### 2. Single-pass streaming mask-table scan (`maskScan`) -/

/-- Single streaming pass over `0, …, 2^L - 1` building either `MaskTable.lookup`
(`emitIdx = false`) or the ordered list of selected masks (`emitIdx = true`). -/
@[expose] def maskScan (emitIdx : Bool) (L m K0sq : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cnt, c :: rest =>
    let ok := decide (MaskTable.population L c = m)
    let cnt' := if ok then cnt + 1 else cnt
    let emitted :=
      if emitIdx then (if ok && decide (cnt < K0sq) then [c] else [])
      else [if ok && decide (cnt < K0sq) then cnt + 1 else 0]
    emitted ++ maskScan emitIdx L m K0sq cnt' rest

private theorem maskScan_append (emitIdx : Bool) (L m K0sq cnt : ℕ) (xs ys : List ℕ) :
    maskScan emitIdx L m K0sq cnt (xs ++ ys) =
      maskScan emitIdx L m K0sq cnt xs ++
        maskScan emitIdx L m K0sq (cnt + xs.countP fun c => decide (MaskTable.population L c = m))
          ys := by
  induction xs generalizing cnt with
  | nil => simp [maskScan]
  | cons c t ih =>
    simp only [List.cons_append, maskScan, List.countP_cons, List.append_assoc]
    congr 1
    by_cases h : MaskTable.population L c = m
    · simp only [h, decide_true, ↓reduceIte, ih, add_assoc, Nat.add_comm 1]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, ih]

private theorem countP_range_population (L m t : ℕ) :
    (List.range t).countP (fun c => decide (MaskTable.population L c = m)) =
      MaskTable.prefixCount L m t := by
  induction t with
  | zero => simp [MaskTable.prefixCount_zero]
  | succ t ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih, MaskTable.prefixCount_succ]
    by_cases h : MaskTable.population L t = m <;> simp [h]

/-- `maskScan false` over `0 .. 2^L - 1` produces `MaskTable.lookup L m c` at every `c < 2^L`. -/
theorem maskScan_false_getElem? (L m : ℕ) (c : ℕ) (hc : c < 2 ^ L) :
    (maskScan false L m (K0 L m * K0 L m) 0 (List.range (2 ^ L)))[c]? =
      some (MaskTable.lookup L m c) := by
  have hgen (t : ℕ) :
      maskScan false L m (K0 L m * K0 L m) 0 (List.range t) =
        (List.range t).map fun a =>
          if MaskTable.population L a = m ∧ MaskTable.prefixCount L m a < K0 L m * K0 L m then
            MaskTable.prefixCount L m a + 1 else 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.range_succ, maskScan_append, ih, zero_add, countP_range_population,
        List.map_append, List.map_singleton]
      simp [maskScan, Bool.and_eq_true]
  rw [hgen, List.getElem?_map, List.getElem?_range hc, Option.map_some, MaskTable.lookup]
  simp [hc]

/-- `maskScan true` over `0 .. 2^L - 1` lists `MaskTable.selectedMask gh` at row-major rank
`gh.1 * K0 + gh.2`. -/
theorem maskScan_true_selectedMask {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (maskScan true L m (K0 L m * K0 L m) 0 (List.range (2 ^ L)))[gh.1.val * K0 L m + gh.2.val]? =
      some (MaskTable.selectedMask gh).val := by
  have hgen (t : ℕ) :
      (maskScan true L m (K0 L m * K0 L m) 0 (List.range t)).length =
          min (MaskTable.prefixCount L m t) (K0 L m * K0 L m) ∧
        ∀ c < t, MaskTable.population L c = m →
          MaskTable.prefixCount L m c < K0 L m * K0 L m →
          (maskScan true L m (K0 L m * K0 L m) 0 (List.range t))[MaskTable.prefixCount L m c]? =
            some c := by
    induction t with
    | zero => simp [maskScan, MaskTable.prefixCount_zero]
    | succ t ih =>
      obtain ⟨hlen, hget⟩ := ih
      rw [List.range_succ, maskScan_append, zero_add, countP_range_population]
      simp only [maskScan, ↓reduceIte, List.append_nil, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hcond : MaskTable.population L t = m ∧
          MaskTable.prefixCount L m t < K0 L m * K0 L m
      · rw [ite_eq_left hcond]
        have hmin : min (MaskTable.prefixCount L m t) (K0 L m * K0 L m) =
            MaskTable.prefixCount L m t := Nat.min_eq_left hcond.2.le
        have hpc : MaskTable.prefixCount L m (t + 1) = MaskTable.prefixCount L m t + 1 := by
          rw [MaskTable.prefixCount_succ, ite_eq_left hcond.1]
        refine ⟨by rw [List.length_append, hlen, hmin, hpc]; simp; omega, fun c hc hp hlt => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hct | rfl
        · rw [List.getElem?_append_left (by have := MaskTable.prefixCount_lt hp hct; omega)]
          exact hget c hct hp hlt
        · rw [List.getElem?_append_right (by omega), hlen, hmin, Nat.sub_self]
          rfl
      · rw [ite_eq_right hcond, List.append_nil]
        refine ⟨?_, fun c hc hp hlt => ?_⟩
        · rw [hlen, MaskTable.prefixCount_succ]
          by_cases hp : MaskTable.population L t = m
          · rw [ite_eq_left hp]
            have : K0 L m * K0 L m ≤ MaskTable.prefixCount L m t :=
              Nat.le_of_not_lt fun h => hcond ⟨hp, h⟩
            omega
          · rw [ite_eq_right hp, add_zero]
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hct | rfl
          · exact hget c hct hp hlt
          · exact absurd ⟨hp, hlt⟩ hcond
  have hpop : MaskTable.population L (MaskTable.selectedMask gh).val = m :=
    (MaskTable.population_eq_card _).trans (MaskTable.card_selectedMask gh)
  have hrank : MaskTable.prefixCount L m (MaskTable.selectedMask gh).val =
      gh.1.val * K0 L m + gh.2.val := by
    rw [MaskTable.prefixCount_selectedMask, MaskTable.pairRank, Fin.val_castLE]
    simp [finProdFinEquiv, add_comm, mul_comm]
  have hlt : MaskTable.prefixCount L m (MaskTable.selectedMask gh).val < K0 L m * K0 L m := by
    rw [MaskTable.prefixCount_selectedMask]
    exact (finProdFinEquiv gh).isLt
  have hres := (hgen (2 ^ L)).2 (MaskTable.selectedMask gh).val (MaskTable.selectedMask gh).isLt
    hpop hlt
  rwa [hrank] at hres

/-- Output length of `maskScan` never exceeds the input list length. -/
theorem maskScan_length_le (emitIdx : Bool) (L m K0sq cnt : ℕ) (xs : List ℕ) :
    (maskScan emitIdx L m K0sq cnt xs).length ≤ xs.length := by
  induction xs generalizing cnt with
  | nil => simp [maskScan]
  | cons c t ih =>
    rw [maskScan, List.length_append, List.length_cons]
    have h1 : (if emitIdx then
        (if decide (MaskTable.population L c = m) && decide (cnt < K0sq) then [c] else [])
      else [if decide (MaskTable.population L c = m) && decide (cnt < K0sq) then cnt + 1 else 0]
      ).length ≤ 1 := by
      cases emitIdx <;> split_ifs <;> simp
    have := ih (if decide (MaskTable.population L c = m) then cnt + 1 else cnt)
    omega

/-- Every entry emitted by `maskScan` is bounded by `max M (cnt + xs.length)`. -/
theorem maskScan_mem_le (emitIdx : Bool) (L m K0sq cnt : ℕ) (xs : List ℕ)
    {M : ℕ} (hM : ∀ c ∈ xs, c ≤ M) :
    ∀ y ∈ maskScan emitIdx L m K0sq cnt xs, y ≤ max M (cnt + xs.length) := by
  induction xs generalizing cnt with
  | nil => intro _ hy; simp [maskScan] at hy
  | cons c t ih =>
    intro y hy
    rw [maskScan, List.mem_append] at hy
    rcases hy with hy | hy
    · have hc := hM c (List.mem_cons_self ..)
      cases emitIdx <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
      · simp only [List.mem_singleton] at hy
        subst hy
        split_ifs <;> (simp only [List.length_cons]; omega)
      · split_ifs at hy
        · simp only [List.mem_singleton] at hy
          subst hy
          omega
        · simp only [List.not_mem_nil] at hy
    · have hrec := ih _ (fun a ha => hM a (List.mem_cons_of_mem _ ha)) y hy
      have hcnt : (if decide (MaskTable.population L c = m) then cnt + 1 else cnt) + t.length ≤
          cnt + (c :: t).length := by split_ifs <;> (simp only [List.length_cons]; omega)
      omega

private theorem polyTime_population :
    ComputableInPolyTime (fun p : ℕ × ℕ => MaskTable.population p.1 p.2)
      (encProd encUnary encNat) encNat := by
  let step (s : ℕ × ℕ) : ℕ × ℕ := (s.1 / 2, s.2 + s.1 % 2)
  have hiter (L a acc : ℕ) :
      step^[L] (a, acc) = (a / 2 ^ L, acc + MaskTable.population L a) := by
    induction L generalizing a acc with
    | zero => simp [MaskTable.population_zero]
    | succ L ih =>
      rw [Function.iterate_succ_apply, ih, MaskTable.population_succ, pow_succ',
        ← Nat.div_div_eq_div_mul, add_assoc]
  have hstep : ComputableInPolyTime step (encProd encNat encNat) (encProd encNat encNat) := by
    polytime [step]
  exact ((snd encNat encNat).comp
    (iterate_of_bounded_growth (fst encUnary encNat) ((snd encUnary encNat).prod (const 0))
      hstep (growth := 4) fun ⟨cur, acc⟩ => by
        have h1 : (cur / 2).size ≤ cur.size := Nat.size_le_size (Nat.div_le_self cur 2)
        have h2 : (acc + cur % 2).size ≤ acc.size + 2 :=
          (Nat.size_add_le acc (cur % 2)).trans
            (by have : (cur % 2).size ≤ 1 := Nat.size_le.mpr (by omega); omega)
        dsimp only [step]
        enc_len [length_encNat_eq_size])).of_enc_eq fun ⟨L, a⟩ => by
    simp only [Function.comp_apply, hiter, zero_add]

private structure MaskScanState where
  L : ℕ
  m : ℕ
  K0sq : ℕ
  cnt : ℕ

private enc_structure encMaskScanState : MaskScanState where
  L : encUnary, m : encUnary, K0sq : encNat, cnt : encNat

private def maskScanNext (q : MaskScanState × ℕ) : MaskScanState :=
  { q.1 with
    cnt := if decide (MaskTable.population q.1.L q.2 = q.1.m) then q.1.cnt + 1 else q.1.cnt }

private def maskScanEmit (emitIdx : Bool) (q : MaskScanState × ℕ) : List ℕ :=
  let ok := decide (MaskTable.population q.1.L q.2 = q.1.m)
  if emitIdx then (if ok && decide (q.1.cnt < q.1.K0sq) then [q.2] else [])
  else [if ok && decide (q.1.cnt < q.1.K0sq) then q.1.cnt + 1 else 0]

private theorem polyTime_maskScan_callbacks (emitIdx : Bool) :
    ComputableInPolyTime maskScanNext (encProd encMaskScanState encNat) encMaskScanState ∧
    ComputableInPolyTime (maskScanEmit emitIdx) (encProd encMaskScanState encNat)
      (encList encNat) := by
  have hst := fst encMaskScanState encNat
  have hL := encMaskScanState_L_polyTime hst
  have hm := encMaskScanState_m_polyTime hst
  have hK := encMaskScanState_K0sq_polyTime hst
  have hcnt := encMaskScanState_cnt_polyTime hst
  have hok := (polyTime_population.comp (hL.prod (snd _ _))).decide_eq' (unary_to_binary.comp hm)
  have hboth := bool_and' hok (binary_lt' hcnt hK)
  refine ⟨(encMaskScanState_mk_polyTime hL hm hK (hok.ite' (binary_add' hcnt (const 1)) hcnt)
    ).of_enc_eq fun ⟨_, _⟩ => rfl, ?_⟩
  cases emitIdx
  · exact ((cons encNat).comp ((hboth.ite' (binary_add' hcnt (const 1)) (const 0)).prod
      (const []))).of_enc_eq fun ⟨_, _⟩ => rfl
  · exact (hboth.ite' ((cons encNat).comp ((snd _ _).prod (const []))) (const [])).of_enc_eq
      fun ⟨_, _⟩ => rfl

private theorem maskScan_streamState_inv (s : MaskScanState) (xs : List ℕ) (j : ℕ) :
    let st := streamState s maskScanNext xs j
    st.L = s.L ∧ st.m = s.m ∧ st.K0sq = s.K0sq ∧ st.cnt ≤ s.cnt + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hL, hm, hK, hcnt⟩ := ih
    by_cases hj : j < xs.length
    · rw [streamState_succ (hj := hj)]
      dsimp only [maskScanNext]
      split_ifs <;> exact ⟨hL, hm, hK, by omega⟩
    · have htake : xs.take (j + 1) = xs.take j := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [streamState, htake, ← streamState]
      exact ⟨hL, hm, hK, by omega⟩

private theorem computableInO_maskScan_raw (emitIdx : Bool) :
    let Wst (q : MaskScanState × List ℕ) :=
      q.1.L + q.1.m + (encNat q.1.K0sq).length + (encNat q.1.cnt).length +
        q.2.length.size + listMax (fun a => (encNat a).length) q.2
    ∃ d, ComputableInOWithOutput (fun q : MaskScanState × List ℕ =>
        maskScan emitIdx q.1.L q.1.m q.1.K0sq q.1.cnt q.2)
      (encStreamInput encMaskScanState encNat) (encList encNat)
      (fun q => (encStreamInput encMaskScanState encNat q).length +
        (q.2.length + 1) * (Wst q + 1) ^ d)
      (fun q => (Wst q + 1) ^ d + (q.2.length + 1) * (Wst q + 1)) := by
  obtain ⟨hnext, hemit⟩ := polyTime_maskScan_callbacks emitIdx
  have hloop (L m K0sq cnt : ℕ) (xs : List ℕ) :
      encList encNat (maskScan emitIdx L m K0sq cnt xs) =
        streamEmit maskScanNext (fun q => encList encNat (maskScanEmit emitIdx q))
          ⟨L, m, K0sq, cnt⟩ xs := by
    induction xs generalizing cnt with
    | nil => rfl
    | cons c t ih => rw [maskScan, streamEmit, encList_append, ih]; rfl
  let Wst (q : MaskScanState × List ℕ) :=
    q.1.L + q.1.m + (encNat q.1.K0sq).length + (encNat q.1.cnt).length +
      q.2.length.size + listMax (fun a => (encNat a).length) q.2
  exact ComputableInOWithOutput.streamFold (encIn := encStreamInput encMaskScanState encNat)
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl) hnext hemit
    (fun ⟨⟨L, m, K0sq, cnt⟩, xs⟩ => hloop L m K0sq cnt xs) (lMax := Wst)
    (B := fun q => (q.2.length + 1) * (Wst q + 1)) 12
    (fun q j hj => by
      obtain ⟨hL, hm, hK, hcnt⟩ := maskScan_streamState_inv q.1 q.2 j
      have hc : (streamState q.1 maskScanNext q.2 j).cnt.size ≤
          q.1.cnt.size + q.2.length.size + 1 :=
        (Nat.size_le_size (hcnt.trans (Nat.add_le_add_left hj _))).trans
          (by have := Nat.size_add_le_max q.1.cnt q.2.length; omega)
      dsimp only [Wst]
      enc_len [encMaskScanState_apply, encMaskScanStateFields, hL, hm, hK,
        length_encNat_eq_size, encUnary_apply, List.length_replicate])
    (fun q j hj => by
      have := le_listMax (f := fun a => (encNat a).length) (List.getElem_mem hj)
      dsimp only [Wst]; omega)
    ⟨10, fun q => by
      have hmem : ∀ y ∈ maskScan emitIdx q.1.L q.1.m q.1.K0sq q.1.cnt q.2,
          (encNat y).length ≤ Wst q + 2 := fun y hy => by
        rw [length_encNat_eq_size]
        have hyle := maskScan_mem_le emitIdx _ _ _ _ _ (fun c hc =>
          (Nat.lt_size_self c).le.trans (Nat.pow_le_pow_right (by decide)
            (length_encNat_eq_size c ▸ le_listMax (f := fun a => (encNat a).length) hc))) y hy
        refine Nat.size_le.mpr (hyle.trans_lt (max_lt
          (Nat.pow_lt_pow_right (by decide) (by dsimp only [Wst]; omega))
          ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
            ((Nat.size_add_le_max q.1.cnt q.2.length).trans
              (by have := length_encNat_eq_size q.1.cnt; dsimp only [Wst]; omega))))))
      exact (length_encList_le_mul encNat (maskScan_length_le ..) hmem).trans (by nlinarith)⟩

/-- Realizes `maskScan` in `linearPolyBox` native `MultiTapeTM` time and space. -/
theorem computableInO_maskScan_box {ι : Type} {encIn : ι ↪ List Bool}
    {N W Lfn mFn K0sqFn : ι → ℕ} {dP dR : ℕ} (emitIdx : Bool) {xsFn : ι → List ℕ}
    (hL : ComputableInOWithOutput Lfn encIn encUnary
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP))
    (hm : ComputableInOWithOutput mFn encIn encUnary
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP))
    (hK : ComputableInOWithOutput K0sqFn encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encNat)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dR)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dR))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hL_W : Lfn ≼ W) (hm_W : mFn ≼ W)
    (hK_W : (fun x => (encNat (K0sqFn x)).length) ≼ W)
    (hxs_len : (fun x => (xsFn x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ a ∈ xsFn x, (encNat a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => maskScan emitIdx (Lfn x) (mFn x) (K0sqFn x) 0 (xsFn x))
      encIn (encList encNat)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨dsf, hsf⟩ := computableInO_maskScan_raw emitIdx
  obtain ⟨cX, hcX⟩ := hxs_mem
  have hzero := computableInO_const_box (encIn := encIn) (encA := encNat) (N := N) (W := W) dP 0
  have hlen_sz := BigOLe.size_of_le_bound hxs_len hNsz
  have hinit_len : (fun x => (encMaskScanState ⟨Lfn x, mFn x, K0sqFn x, 0⟩).length) ≼ W :=
    (BigOLe.of_le (v := fun x => 16 * (Lfn x + mFn x + (encNat (K0sqFn x)).length + 1)) fun x => by
      enc_len [encMaskScanState_apply, encMaskScanStateFields, encUnary_apply,
        List.length_replicate, length_encNat_eq_size, Nat.size_zero]).trans (by bigO)
  have hmax := BigOLe.listMax_of_mem_le hcX
  have hWst : (fun x => Lfn x + mFn x + (encNat (K0sqFn x)).length + (encNat 0).length +
      (xsFn x).length.size + listMax (fun a => (encNat a).length) (xsFn x)) ≼ W := by bigO
  have hinit_box : ComputableInOWithOutput (fun x => (⟨Lfn x, mFn x, K0sqFn x, 0⟩ : MaskScanState))
      encIn encMaskScanState
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP) := by
    have hmk := encMaskScanState_mk_inO hL hm hK hzero
    exact hmk.weaken ⟨4, fun _ => by dsimp only; omega⟩ ⟨4, fun _ => by dsimp only; omega⟩
  exact computableInO_streamFold_box hsf hinit_box hxs hinit_len hxs_len ⟨cX, hcX⟩ hWst

/-! ### 3. Precomputed dense-regime parameters and band-gather query addresses -/

/-- Precomputed scalar parameters for the dense Schönhage pipeline at `L = 10 * m`,
`m = Nat.clog 4 (max 1 D)`. -/
structure FastParams where
  /-- Outer square dimension `N`. -/
  N : ℕ
  /-- Shared inner dimension `D`. -/
  D : ℕ
  /-- Depth scaling parameter `m = Nat.clog 4 (max 1 D)`. -/
  m : ℕ
  /-- Tensor depth `L = 10 * m`. -/
  L : ℕ
  /-- Outer block size `N0 (10 * m) m = 3 ^ (9 * m)`. -/
  N0v : ℕ
  /-- Floor square root `K0 (10 * m) m = Nat.sqrt ((10 * m).choose m)`. -/
  K0v : ℕ
  /-- Number of selected masks `K0v * K0v`. -/
  K0sq : ℕ
  /-- Band size `K0v * N0v`. -/
  bandSz : ℕ
  /-- Number of bands `numBands (10 * m) m N`. -/
  T : ℕ
  /-- Mask table size `2 ^ L`. -/
  pow2 : ℕ
  /-- Base-7 band input size `7 ^ L`. -/
  pow7 : ℕ
  /-- Base-10 tensor leaf count `10 ^ L`. -/
  pow10 : ℕ
  deriving DecidableEq

/-- Framed tape encoding of `FastParams` (`m` and `L` unary; all other fields binary). -/
enc_structure encFastParams : FastParams where
  N : encNat, D : encNat, m : encUnary, L : encUnary, N0v : encNat, K0v : encNat,
  K0sq : encNat, bandSz : encNat, T : encNat, pow2 : encNat, pow7 : encNat, pow10 : encNat

/-- Scalar parameter bundle for dimensions `(N, D)`. -/
@[expose] def fastParamsOf (N D : ℕ) : FastParams :=
  let m := Nat.clog 4 (max 1 D)
  let L := 10 * m
  let N0v := 3 ^ (9 * m)
  let K0v := Nat.sqrt (L.choose m)
  let bandSz := K0v * N0v
  { N := N
    D := D
    m := m
    L := L
    N0v := N0v
    K0v := K0v
    K0sq := K0v * K0v
    bandSz := bandSz
    T := (N + bandSz - 1) / bandSz
    pow2 := 2 ^ L
    pow7 := 7 ^ L
    pow10 := 10 ^ L }

/-- Computing `fastParamsOf N D` from binary `(N, D)` is polynomial-time computable. -/
theorem polyTime_fastParamsOf :
    ComputableInPolyTime (fun p : ℕ × ℕ => fastParamsOf p.1 p.2)
      (encProd encNat encNat) encFastParams := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.clog 4 (max 1 p.2))
      (encProd encNat encNat) encUnary :=
    polyTime_clog4.comp (binary_max' (by polytime) (by polytime))
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => 10 * Nat.clog 4 (max 1 p.2))
      (encProd encNat encNat) encUnary := by polytime
  have hN0 := binary_pow' (const 3) (by polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => 9 * Nat.clog 4 (max 1 p.2))
      (encProd encNat encNat) encUnary)
  have hK0 := binary_sqrt.comp (binary_choose' hL hm)
  exact encFastParams_mk_polyTime (by polytime) (by polytime) hm hL hN0 hK0
    (by polytime) (by polytime) (by polytime) (binary_pow' (const 2) hL)
    (binary_pow' (const 7) hL) (binary_pow' (const 10) hL)

/-- The encoded tape length of `fastParamsOf N D` is linear in `N.size + D.size + 1`. -/
theorem length_encFastParams_le (N D : ℕ) :
    (encFastParams (fastParamsOf N D)).length ≤ 1000 * (N.size + D.size + 1) := by
  dsimp only [fastParamsOf]
  generalize hm_eq : Nat.clog 4 (max 1 D) = m
  have hm : m ≤ D.size := hm_eq ▸ clog4_max_le_size D
  have hN0 : (3 ^ (9 * m)).size ≤ 18 * m + 1 :=
    (Nat.size_pow_le 3 (9 * m)).trans (by rw [show (3 : ℕ).size = 2 by decide]; omega)
  have hK0 : (Nat.sqrt ((10 * m).choose m)).size ≤ 10 * m + 1 :=
    (Nat.size_le_size ((Nat.sqrt_le_self _).trans (Nat.choose_le_two_pow (10 * m) m))).trans
      (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hK0sq : (Nat.sqrt ((10 * m).choose m) * Nat.sqrt ((10 * m).choose m)).size ≤ 20 * m + 2 :=
    (Nat.size_mul_le _ _).trans (by omega)
  have hband : (Nat.sqrt ((10 * m).choose m) * 3 ^ (9 * m)).size ≤ 28 * m + 2 :=
    (Nat.size_mul_le _ _).trans (by omega)
  have hT : ((N + Nat.sqrt ((10 * m).choose m) * 3 ^ (9 * m) - 1) /
      (Nat.sqrt ((10 * m).choose m) * 3 ^ (9 * m))).size ≤ N.size := by
    have hpos : 0 < bandSize (10 * m) m := bandSize_pos (by omega : m ≤ 10 * m)
    rw [bandSize, N0_ten_mul] at hpos
    exact Nat.size_le_size (Nat.add_sub_one_div_le N hpos)
  have hp2 : (2 ^ (10 * m)).size ≤ 10 * m + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hp7 : (7 ^ (10 * m)).size ≤ 30 * m + 1 :=
    (Nat.size_pow_le 7 (10 * m)).trans (by rw [show (7 : ℕ).size = 3 by decide]; omega)
  have hp10 : (10 ^ (10 * m)).size ≤ 40 * m + 1 :=
    (Nat.size_pow_le 10 (10 * m)).trans (by rw [show (10 : ℕ).size = 4 by decide]; omega)
  enc_len [encFastParams_apply, encFastParamsFields, length_encNat_eq_size, encUnary_apply,
    List.length_replicate]

/-- Query address for building `flatA` (`rightSide = false`) or `flatB` (`rightSide = true`),
returning `sentinel` whenever the mask is unselected or coordinates fall outside `N × D`. -/
@[expose] def bandQueryAddr (p : FastParams) (rightSide : Bool) (sentinel idx q : ℕ) : ℕ :=
  if q = 0 then sentinel
  else
    let β := idx / p.pow7
    let a := idx % p.pow7
    let pt := BandDigits.parts p.L a
    let b := if rightSide then (q - 1) % p.K0v else (q - 1) / p.K0v
    let outer := (β * p.K0v + b) * p.N0v + pt.outer
    if outer < p.N ∧ pt.inner < p.D then
      if rightSide then pt.inner * p.N + outer else outer * p.D + pt.inner
    else sentinel

/-- Computing `bandQueryAddr` from `(params, sentinel)` and `(idx, lookupVal)` is polynomial-time
computable. -/
theorem polyTime_bandQueryAddr (rightSide : Bool) :
    ComputableInPolyTime
      (fun ((p, sentinel), (idx, q)) => bandQueryAddr p rightSide sentinel idx q)
      (encProd (encProd encFastParams encNat) (encProd encNat encNat)) encNat := by
  let encL := encProd encFastParams encNat
  let encR := encProd encNat encNat
  have hp := (fst encFastParams encNat).comp (fst encL encR)
  have hsent := (snd encFastParams encNat).comp (fst encL encR)
  have hidx := (fst encNat encNat).comp (snd encL encR)
  have hq := (snd encNat encNat).comp (snd encL encR)
  have hN := encFastParams_N_polyTime hp
  have hD := encFastParams_D_polyTime hp
  have hK0 := encFastParams_K0v_polyTime hp
  have hp7 := encFastParams_pow7_polyTime hp
  have hpt := polyTime_parts.comp ((encFastParams_L_polyTime hp).prod (binary_mod' hidx hp7))
  have hin := encBandParts_inner_polyTime hpt
  have hb : ComputableInPolyTime
      (fun ((p, _), (_, q)) => if rightSide then (q - 1) % p.K0v else (q - 1) / p.K0v)
      (encProd encL encR) encNat := by
    cases rightSide <;> [exact binary_div' (binary_sub' hq (const 1)) hK0;
      exact binary_mod' (binary_sub' hq (const 1)) hK0]
  have houter := binary_add'
    (binary_mul' (binary_add' (binary_mul' (binary_div' hidx hp7) hK0) hb)
      (encFastParams_N0v_polyTime hp)) (encBandParts_outer_polyTime hpt)
  have haddr : ComputableInPolyTime (fun ((p, _), (idx, q)) =>
      let pt := BandDigits.parts p.L (idx % p.pow7)
      let outer := (idx / p.pow7 * p.K0v +
        if rightSide then (q - 1) % p.K0v else (q - 1) / p.K0v) * p.N0v + pt.outer
      if rightSide then pt.inner * p.N + outer else outer * p.D + pt.inner)
      (encProd encL encR) encNat := by
    cases rightSide <;> [exact binary_add' (binary_mul' houter hD) hin;
      exact binary_add' (binary_mul' hin hN) houter]
  exact (ite_decide (hq.decide_eq' (const 0)) hsent
    (ite_decide (decide_and (binary_lt' houter hN) (binary_lt' hin hD)) haddr hsent)).of_enc_eq
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by cases rightSide <;> simp [bandQueryAddr]

end Turing.MultiTapeTM
