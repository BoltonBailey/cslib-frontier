/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.BivWord
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.SudanBox
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Foundations.Data.Code.ListDecoding
import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.Internal.BivSolver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Concatenated RS ∘ Hadamard word codec and list-decoding theorem over `Cslib.TrinomialField`

Word-level concatenated Reed–Solomon ∘ Hadamard encoder (`rsHadamardEncodeWord`), Sudan +
Roth–Ruckenstein list decoder (`rsHadamardDecodeWord`), their `ComputableInPolyTime` certificates,
and the semantic bridge to `Cslib.ListCode` (`rsHadamardListCode`,
`listDecodes_rsHadamardListCode`).

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardEncodeWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.wordToLowBits`,
  `Cslib.Kolmogorov.KtNonBlackBox.wordsToBits`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardRootsWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardDecodeWord`: word-level encoder and list decoder.
* `Cslib.Kolmogorov.KtNonBlackBox.rsPolyOfMsg`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardEncode`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardDecode`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardListCode`: `Cslib.ListCode` interface over
  `TrinomialField t`.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardEncodeWord`: polynomial-time
  concatenated codeword evaluation.
* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardDecodeWord`: polynomial-time
  list decoding when `(r_tr, Qsize) = (3 ^ t, 2 ^ (2 * 3 ^ t))`.
* `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardEncode_eq_rsHadamardEncodeWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.list_ofFn_rsHadamardDecode_eq_decodeWord`: exact agreement
  between the `BitString` code and its executable word algorithms.
* `Cslib.Kolmogorov.KtNonBlackBox.listDecodes_rsHadamardListCode`: Sudan + Roth–Ruckenstein list
  decoding up to relative Hamming distance `1 / 2 - 1 / M`, for `2 ≤ M` and
  `2 ^ (2 * 3 ^ t) ≥ 16 * max 1 (k_rs - 1) * M ^ 4`.
-/

@[expose] public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Code.RothRuckenstein Cslib.BitString Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Word-level encoder, decoder, and polynomial-time certificates -/

attribute [local fun_prop] computableInPolyTime_trinomialMul computableInPolyTime_hadamardDotWord

private theorem computableInPolyTime_hadamardAgreeWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => hadamardAgreeWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encBits) encNat) encUnary := by
  polytime [hadamardAgreeWord]

private theorem computableInPolyTime_rsHadamardInnerPointsWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => rsHadamardInnerPointsWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits)
      (encList (encProd encUnary encUnary)) := by
  simp_rw [rsHadamardInnerPointsWord_eq_flatMap]
  let InnerIn := (((ℕ × ℕ) × List Bool) × ℕ) × ℕ
  let encInner : InnerIn ↪ List Bool :=
    encProd (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) encUnary
  have hagree : ComputableInPolyTime
      (fun q : InnerIn => hadamardAgreeWord q.1.1.1.1 q.1.2 q.1.1.2 q.2) encInner encUnary :=
    computableInPolyTime_hadamardAgreeWord.comp
      (g := fun q : InnerIn => (((q.1.1.1.1, q.1.2), q.1.1.2), q.2))
      (by
        have hy : ComputableInPolyTime (fun q : InnerIn => q.2) encInner encNat :=
          unary_to_binary.comp (g := fun q : InnerIn => q.2) (by polytime)
        polytime)
  polytime

private theorem computableInPolyTime_sudanBoxBivWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => sudanBoxBivWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encBits)
      (encList (encList encNat)) := by
  let PIn := ((ℕ × ℕ) × ℕ) × List Bool
  let encIn : PIn ↪ List Bool := encProd (encProd (encProd encUnary encUnary) encUnary) encBits
  let InnerIn := (PIn × (ℕ × ℕ)) × ℕ
  let encInner : InnerIn ↪ List Bool := encProd (encProd encIn (encProd encUnary encUnary)) encUnary
  have hpts := computableInPolyTime_rsHadamardInnerPointsWord.comp (encIn := encIn)
    (g := fun p : PIn => ((p.1.1.2, p.1.2), p.2)) (by polytime)
  have hbin1 := unary_to_binary.comp (encIn := encInner) (g := fun q : InnerIn => q.1.2.1)
    (by polytime)
  have hbin2 := unary_to_binary.comp (encIn := encInner) (g := fun q : InnerIn => q.1.2.2)
    (by polytime)
  have hpow1 := computableInPolyTime_gfPowWord.comp (encIn := encInner)
    (g := fun q : InnerIn => ((q.1.1.1.1.1, q.1.2.1), q.2 % (q.1.1.1.1.2 / (2 * q.1.1.1.2))))
    (by polytime)
  have hpow2 := computableInPolyTime_gfPowWord.comp (encIn := encInner)
    (g := fun q : InnerIn => ((q.1.1.1.1.1, q.1.2.2), q.2 / (q.1.1.1.1.2 / (2 * q.1.1.1.2))))
    (by polytime)
  have hrows : ComputableInPolyTime (fun p : PIn => sudanBoxRowsWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      encIn (encList (encList encNat)) := by
    polytime [sudanBoxRowsWord]
  have hvec := computableInPolyTime_kernelVecWord.comp (encIn := encIn)
    (g := fun p : PIn => ((p.1.1.1, p.1.1.2 / (2 * p.1.2) * (4 * p.1.2 ^ 3)),
      sudanBoxRowsWord p.1.1.1 p.1.1.2 p.1.2 p.2)) (by polytime)
  dsimp only [Function.comp_def] at hvec
  polytime [sudanBoxBivWord, bivOfBoxVecWord]

/-- Word-level concatenated RS ∘ Hadamard codeword evaluation at `zBits`. -/
def rsHadamardEncodeWord (r_tr k_rs : ℕ) (xBits zBits : List Bool) : Bool :=
  let w := 2 * r_tr
  let cs := (List.range k_rs).map fun i => Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w)
  let α := Turing.MultiTapeTM.ofBits (zBits.take w)
  let β := Turing.MultiTapeTM.ofBits ((zBits.drop w).take w)
  hadamardDotWord (evalPolyGFWord r_tr cs α) β

/-- Convert natural `v` into `w` LSB-first Booleans (`v.testBit 0, ..., v.testBit (w - 1)`). -/
def wordToLowBits (w v : ℕ) : List Bool :=
  (List.range w).map fun j => v.bits.getD j false

/-- Flatten `k_rs` word coefficients (`< 2 ^ w`) into `k_rs * w` LSB-first Booleans. -/
def wordsToBits (k_rs w : ℕ) (cs : List ℕ) : List Bool :=
  (List.range k_rs).foldl (fun acc i => acc ++ wordToLowBits w (cs.getD i 0)) []

/-- Word-level Sudan + Roth–Ruckenstein candidate root list. -/
def rsHadamardRootsWord (r_tr Qsize k_rs M : ℕ) (table : List Bool) : List (List ℕ) :=
  rrRootsWord r_tr Qsize k_rs (sudanBoxBivWord r_tr Qsize M table)

/-- Word-level `k`-th decoded `k_rs * (2 * r_tr)`-bit message from `rsHadamardRootsWord`. -/
def rsHadamardDecodeWord (r_tr Qsize k_rs M : ℕ) (table : List Bool) (k : ℕ) : List Bool :=
  wordsToBits k_rs (2 * r_tr) ((rsHadamardRootsWord r_tr Qsize k_rs M table).getD k [])

theorem computableInPolyTime_rsHadamardEncodeWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr k_rs : γ → ℕ} {xBits zBits : γ → List Bool}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hx : ComputableInPolyTime xBits encIn encBits)
    (hz : ComputableInPolyTime zBits encIn encBits) :
    ComputableInPolyTime
      (fun a => rsHadamardEncodeWord (r_tr a) (k_rs a) (xBits a) (zBits a))
      encIn encBool := by
  polytime [rsHadamardEncodeWord]

private theorem computableInPolyTime_wordsToBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => wordsToBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) encBits := by
  let encIn := encProd (encProd encUnary encUnary) (encList encNat)
  let step : (ℕ × List ℕ) → List Bool → ℕ → List Bool :=
    fun wcs acc i => acc ++ wordToLowBits wcs.1 (wcs.2.getD i 0)
  have hword : ComputableInPolyTime (fun p : ℕ × ℕ => wordToLowBits p.1 p.2)
      (encProd encUnary encNat) encBits := by
    have hmap : ComputableInPolyTime (fun p : ℕ × ℕ => wordToLowBits p.1 p.2)
        (encProd encUnary encNat) (encList encBool) := by
      polytime [wordToLowBits]
    exact ((bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encBits)
    (encL := encList encUnary) (encP := encProd encUnary (encList encNat))
    (par := fun p => (p.1.2, p.2)) (list := fun p => List.range p.1.1)
    (init := fun _ => []) (step := step)
    (by polytime) (by polytime) (by polytime) (by polytime [step])
    (fun p l st => st.length = l.length * p.1.2)
    (fun _ => by simp)
    (fun p l st i _ hst => by
      dsimp only [step]
      simp only [List.length_append, wordToLowBits, List.length_map, List.length_range,
        List.length_singleton, Nat.succ_mul]
      omega)
    (size := fun p => p.1.1 * p.1.2)
    (by growth_poly)
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.1.1 := by simpa using hpref.length_le
      simp only [encBits_apply, hinv]
      exact Nat.mul_le_mul_right _ hlen_l)).1
  exact hfold.of_enc_eq fun _ => rfl

theorem computableInPolyTime_rsHadamardDecodeWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs M : γ → ℕ} {table : γ → List Bool} {k : γ → ℕ}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hM : ComputableInPolyTime M encIn encUnary)
    (htbl : ComputableInPolyTime table encIn encBits)
    (hkIdx : ComputableInPolyTime k encIn encUnary)
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t)) :
    ComputableInPolyTime
      (fun a => rsHadamardDecodeWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a) (k a))
      encIn encBits := by
  have hbiv : ComputableInPolyTime
      (fun a => sudanBoxBivWord (r_tr a) (Qsize a) (M a) (table a))
      encIn (encList (encList encNat)) :=
    computableInPolyTime_sudanBoxBivWord.comp
      (g := fun a => (((r_tr a, Qsize a), M a), table a)) (by polytime)
  have hroots : ComputableInPolyTime
      (fun a => rsHadamardRootsWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a))
      encIn (encList (encList encNat)) :=
    Internal.computableInPolyTime_rrRootsWord hr hQsize hk hbiv ht
  exact computableInPolyTime_wordsToBits.comp
    (g := fun a => ((k_rs a, 2 * r_tr a),
      (rsHadamardRootsWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a)).getD (k a) []))
    (by polytime)

/-! ### 2. `ListCode` interface and semantic agreement with word algorithms -/

/-- Polynomial in `(TrinomialField t)[X]` associated to message `x : BitString (k_rs * w)`. -/
noncomputable def rsPolyOfMsg (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t))) :
    Polynomial (TrinomialField t) :=
  polyOfCoeffs (List.ofFn fun i : Fin k_rs =>
    (TrinomialField.equivBits t).symm (BitString.block x i))

private theorem degree_rsPolyOfMsg_lt (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t))) :
    (rsPolyOfMsg t k_rs x).degree < k_rs := by
  simpa [rsPolyOfMsg] using degree_polyOfCoeffs_lt
    (List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i))

private theorem coeff_rsPolyOfMsg (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t)))
    (i : Fin k_rs) :
    (rsPolyOfMsg t k_rs x).coeff i.val =
      (TrinomialField.equivBits t).symm (BitString.block x i) := by
  rw [rsPolyOfMsg, coeff_polyOfCoeffs, List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getElem_ofFn]

/-- Concatenated RS ∘ Hadamard encoder over `TrinomialField t`. -/
noncomputable def rsHadamardEncode (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t)))
    (z : BitString (2 * (2 * 3 ^ t))) : Bool :=
  let P := rsPolyOfMsg t k_rs x
  let α := (TrinomialField.equivBits t).symm (BitString.block z 0)
  let β := BitString.block z 1
  BitString.hadamardCode (TrinomialField.equivBits t (P.eval α)) β

/-- Concatenated RS ∘ Hadamard Sudan + Roth–Ruckenstein list decoder over `TrinomialField t`. -/
noncomputable def rsHadamardDecode (t k_rs M : ℕ)
    (f : BitString (2 * (2 * 3 ^ t)) → Bool) (k : Fin (4 * M ^ 3)) :
    BitString (k_rs * (2 * 3 ^ t)) :=
  let w := 2 * 3 ^ t
  let table : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) => f ((BitString.equivFin (2 * w)).symm i)
  BitString.ofList (k_rs * w) (rsHadamardDecodeWord (3 ^ t) (2 ^ w) k_rs M table k.val)

/-- Concatenated RS ∘ Hadamard `ListCode` over `TrinomialField t`. -/
noncomputable def rsHadamardListCode (t k_rs M : ℕ) :
    ListCode (BitString (k_rs * (2 * 3 ^ t))) (BitString (2 * (2 * 3 ^ t))) Bool (4 * M ^ 3) where
  encode := rsHadamardEncode t k_rs
  decode := rsHadamardDecode t k_rs M

private theorem ofBits_take_drop_eq_val_equivFin (k_rs w : ℕ) (xBits : List Bool)
    {i : ℕ} (hi : i < k_rs) :
    Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w) =
      (BitString.equivFin w
        (BitString.block (BitString.ofList (k_rs * w) xBits) ⟨i, hi⟩)).val := by
  rw [← ofBits_ofFn,
    ← ofBits_ofFn_ofList ((xBits.drop (i * w)).take w) w (List.length_take_le _ _)]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  simp only [BitString.ofList, BitString.block_apply, finProdFinEquiv_apply_val,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt, List.getElem?_drop,
    Nat.mul_comm, Nat.add_comm]

theorem rsHadamardEncode_eq_rsHadamardEncodeWord (t k_rs : ℕ) (xBits zBits : List Bool) :
    rsHadamardEncode t k_rs (BitString.ofList (k_rs * (2 * 3 ^ t)) xBits)
        (BitString.ofList (2 * (2 * 3 ^ t)) zBits) =
      rsHadamardEncodeWord (3 ^ t) k_rs xBits zBits := by
  dsimp only [rsHadamardEncode, rsHadamardEncodeWord]
  set w := 2 * 3 ^ t
  set x := BitString.ofList (k_rs * w) xBits
  set z := BitString.ofList (2 * w) zBits
  have hcs :
      (List.range k_rs).map (fun i => Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w)) =
        (List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i)).map
          fun c => (TrinomialField.equivFin t c).val := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hilt : i < k_rs := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
    rw [ofBits_take_drop_eq_val_equivFin k_rs w xBits hilt]
    simp [TrinomialField.equivFin, w, x]
  have hα_of : Turing.MultiTapeTM.ofBits (zBits.take w) =
      (TrinomialField.equivFin t
        ((TrinomialField.equivBits t).symm (BitString.block z 0))).val := by
    simpa [Nat.zero_mul, List.drop_zero, TrinomialField.equivFin, z, w] using
      ofBits_take_drop_eq_val_equivFin 2 w zBits (i := 0) (by decide)
  have hβ_of : Turing.MultiTapeTM.ofBits ((zBits.drop w).take w) =
      (BitString.equivFin w (BitString.block z 1)).val := by
    simpa [Nat.one_mul, z, w] using
      ofBits_take_drop_eq_val_equivFin 2 w zBits (i := 1) (by decide)
  rw [hcs, hα_of, hβ_of, evalPolyGFWord_equivFin,
    hadamardDotWord_eq (TrinomialField.equivFin t _).isLt (BitString.equivFin w _).isLt]
  simp only [TrinomialField.equivFin, Equiv.trans_apply, w, Fin.eta, Equiv.symm_apply_apply,
    rsPolyOfMsg]
  rfl

private theorem wordsToBits_eq_list_ofFn (k_rs w : ℕ) (cs : List ℕ) :
    wordsToBits k_rs w cs =
      List.ofFn ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i =>
        fun j => (cs.getD i.val 0).testBit j.val) := by
  have hfold_flat (l : List ℕ) (f : ℕ → List Bool) (init : List Bool) :
      l.foldl (fun acc x => acc ++ f x) init = init ++ l.flatMap f := by
    induction l generalizing init with
    | nil => simp
    | cons a l ih => simp [ih, List.append_assoc]
  have hlow (v : ℕ) : wordToLowBits w v = BitString.lowBits w v := by
    simp only [wordToLowBits, BitString.lowBits, Turing.MultiTapeTM.BinarySub.bits_getD]
  rw [wordsToBits, hfold_flat, List.nil_append, List.flatMap_def, BitString.ofFn_blocksEquiv_symm]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hlow,
    BitString.lowBits_eq_ofFn]

private theorem rsHadamardInnerPointsWord_congr_table {Qsize M : ℕ} {t₁ t₂ : List Bool}
    (h : ∀ idx < Qsize * Qsize, t₁.getD idx false = t₂.getD idx false) :
    rsHadamardInnerPointsWord Qsize M t₁ = rsHadamardInnerPointsWord Qsize M t₂ := by
  rw [rsHadamardInnerPointsWord_eq_flatMap, rsHadamardInnerPointsWord_eq_flatMap]
  refine List.flatMap_congr fun α hα => ?_
  have hα_lt : α < Qsize := List.mem_range.mp hα
  congr 1
  refine List.filter_congr fun y _ => ?_
  have hagree : hadamardAgreeWord Qsize α t₁ y = hadamardAgreeWord Qsize α t₂ y := by
    rw [hadamardAgreeWord, hadamardAgreeWord, List.countP_eq_length_filter,
      List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun β hβ => ?_
    have hβ_lt : β < Qsize := List.mem_range.mp hβ
    have hidx : α + β * Qsize < Qsize * Qsize := by
      calc α + β * Qsize < Qsize + β * Qsize := Nat.add_lt_add_right hα_lt _
        _ = (β + 1) * Qsize := by ring
        _ ≤ Qsize * Qsize := Nat.mul_le_mul_right _ hβ_lt
    rw [h _ hidx]
  rw [hagree]

theorem list_ofFn_rsHadamardDecode_eq_decodeWord (t k_rs M : ℕ) (table : List Bool)
    (k : Fin (4 * M ^ 3)) :
    List.ofFn ((rsHadamardListCode t k_rs M).decode
        (fun z => table.getD (BitString.equivFin (2 * (2 * 3 ^ t)) z).val false) k) =
      rsHadamardDecodeWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k_rs M table k.val := by
  dsimp only [rsHadamardListCode, rsHadamardDecode]
  set w := 2 * 3 ^ t
  let table' : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) =>
      table.getD (BitString.equivFin (2 * w) ((BitString.equivFin (2 * w)).symm i)).val false
  have hlen :
      (rsHadamardDecodeWord (3 ^ t) (2 ^ w) k_rs M table' k.val).length = k_rs * w := by
    dsimp only [rsHadamardDecodeWord]
    rw [wordsToBits_eq_list_ofFn, List.length_ofFn]
  rw [BitString.ofFn_ofList hlen]
  have hpts : rsHadamardInnerPointsWord (2 ^ w) M table' =
      rsHadamardInnerPointsWord (2 ^ w) M table := by
    refine rsHadamardInnerPointsWord_congr_table fun idx hidx => ?_
    have hlt : idx < 2 ^ (2 * w) := by
      rw [two_mul, pow_add]
      exact hidx
    dsimp only [table']
    rw [getD_ofFn_eq, dite_eq_left hlt, Equiv.apply_symm_apply]
  dsimp only [rsHadamardDecodeWord, rsHadamardRootsWord, sudanBoxBivWord, sudanBoxRowsWord]
  rw [hpts]

/-! ### 3. List-decoding theorem (`listDecodes_rsHadamardListCode`) -/

private theorem val_equivFin_pair_blocks {w α β : ℕ} (hα : α < 2 ^ w) (hβ : β < 2 ^ w) :
    (BitString.equivFin (2 * w)
      ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then (BitString.equivFin w).symm ⟨α, hα⟩
        else (BitString.equivFin w).symm ⟨β, hβ⟩)).val = α + β * 2 ^ w := by
  rw [← ofBits_ofFn, BitString.ofFn_blocksEquiv_symm, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
    ofBits_append, List.length_ofFn, ofBits_ofFn, ofBits_ofFn]
  simp [mul_comm]

private theorem exists_rsHadamardDecode_eq_of_agree {t k_rs M : ℕ}
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t))
    (x : BitString (k_rs * (2 * 3 ^ t))) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (hagree_nat :
      let w := 2 * 3 ^ t
      let g : TrinomialField t → BitString w → Bool := fun a b =>
        f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
          if i = 0 then TrinomialField.equivBits t a else b)
      (M + 2) * (2 ^ w) ^ 2 ≤
        2 * M * ∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t ((rsPolyOfMsg t k_rs x).eval α))) :
    ∃ k : Fin (4 * M ^ 3), rsHadamardDecode t k_rs M f k = x := by
  let w := 2 * 3 ^ t
  let Qsize := 2 ^ w
  let g : TrinomialField t → BitString w → Bool := fun a b =>
    f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
      if i = 0 then TrinomialField.equivBits t a else b)
  let table := List.ofFn fun i : Fin (2 ^ (2 * w)) => f ((BitString.equivFin (2 * w)).symm i)
  let pts := rsHadamardInnerPoints (TrinomialField.equivBits t).toEquiv (enumTrinomialField t) M g
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  have hQ_eq : polyOfBivWord t (sudanBoxBivWord (3 ^ t) Qsize M table) =
      sudanBoxInterpolant pts A_X B_Y := by
    let mat : Matrix (Fin pts.length) (Fin (A_X * B_Y)) (TrinomialField t) :=
      fun row col => (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X)
    have hrows : sudanBoxRowsWord (3 ^ t) Qsize M table =
        List.ofFn fun i : Fin pts.length =>
          List.ofFn fun col : Fin (A_X * B_Y) => (TrinomialField.equivFin t (mat i col)).val := by
      rw [sudanBoxRowsWord, rsHadamardInnerPointsWord_equiv t M f table fun α β hα hβ => by
        have hp := val_equivFin_pair_blocks hα hβ
        rw [getD_ofFn_eq, dite_eq_left (hp ▸ (BitString.equivFin (2 * w) _).isLt)]
        exact congrArg f ((BitString.equivFin (2 * w)).injective
          (Fin.ext ((congrArg Fin.val (Equiv.apply_symm_apply _ _)).trans hp.symm)))]
      refine List.ext_getElem (by simp [pts, g, w]) fun i hi _ =>
        List.ext_getElem (by simp [A_X, B_Y, Qsize]) fun col hcol _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, mat, pts, g, A_X, w]
      rw [gfPowWord_equivFin, gfPowWord_equivFin, trinomialMul_equivFin]
      rfl
    have hvec := hrows ▸ kernelVecWord_equivFin mat
    set vec := kernelVecWord (3 ^ t) (A_X * B_Y) (sudanBoxRowsWord (3 ^ t) Qsize M table)
    ext b a
    rw [Internal.coeff_polyOfBivWord, Internal.coeff_polyOfRowWord, sudanBoxBivWord,
      coeff_coeff_sudanBoxInterpolant]
    change fieldOfWord t (((bivOfBoxVecWord A_X B_Y vec).getD b []).getD a 0) = _
    by_cases hb : b < B_Y
    · rw [bivOfBoxVecWord, List.getD_eq_getElem _ [] (by simpa using hb), List.getElem_map,
        List.getElem_range]
      by_cases ha : a < A_X
      · rw [dite_eq_left ⟨ha, hb⟩, List.getD_eq_getElem _ 0 (by simpa using ha),
          List.getElem_map, List.getElem_range, hvec, getD_ofFn_eq,
          dite_eq_left (by nlinarith [Nat.mul_le_mul_right A_X hb])]
        simp only [fieldOfWord, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (TrinomialField.equivFin t _).isLt, Fin.eta, Equiv.symm_apply_apply]
        rfl
      · rw [dite_eq_right (fun h => ha h.1),
          List.getD_eq_default _ 0 (by simpa using Nat.le_of_not_lt ha), Internal.fieldOfWord_zero]
    · rw [dite_eq_right (fun h => hb h.2), bivOfBoxVecWord,
        List.getD_eq_default _ [] (by simpa using Nat.le_of_not_lt hb), List.getD_nil,
        Internal.fieldOfWord_zero]
  obtain ⟨_, _, _, hmem_rr, hlen_rr⟩ := mem_rsHadamardSudanRoots
    (TrinomialField.equivBits t).toEquiv (nodup_enumTrinomialField t) (mem_enumTrinomialField t)
    hQ_large g (degree_rsPolyOfMsg_lt t k_rs x) hagree_nat
  have hrr_eq : (rsHadamardRootsWord (3 ^ t) Qsize k_rs M table).map (List.map (fieldOfWord t)) =
      rrRoots (enumTrinomialField t) (sudanBoxInterpolant pts A_X B_Y) k_rs := by
    rw [rsHadamardRootsWord, rrRootsWord, rrRoots_eq, ← hQ_eq,
      ← Internal.rrLevelsWord_equiv t _ k_rs,
      List.filter_map, List.map_map, List.map_map]
    congr 1
    refine List.filter_congr fun p _ => ?_
    rw [Function.comp_def, Bool.eq_iff_iff, decide_eq_true_eq,
      Internal.coeff_polyOfBivWord, Internal.polyOfRowWord_eq_zero_iff]
  rw [← hrr_eq] at hmem_rr hlen_rr
  obtain ⟨cs, hcs_mem, hcs_map⟩ := List.mem_map.mp hmem_rr
  obtain ⟨kval, hkval, hcs_eq⟩ := List.mem_iff_getElem.mp hcs_mem
  refine ⟨⟨kval, hkval.trans (by simpa using hlen_rr)⟩, ?_⟩
  dsimp only [rsHadamardDecode, rsHadamardDecodeWord]
  rw [List.getD_eq_getElem _ _ hkval, hcs_eq, wordsToBits_eq_list_ofFn, BitString.ofList_ofFn]
  apply (BitString.blocksEquiv (m := k_rs) (k := w)).injective
  ext i j
  rw [Equiv.apply_symm_apply]
  have hi_cs : i.val < cs.length :=
    (show cs.length = k_rs by simpa using congrArg List.length hcs_map).symm ▸ i.isLt
  have hfield_i := congrArg (fun l => l[i.val]?) hcs_map
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi_cs, Option.map_some,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, coeff_rsPolyOfMsg] at hfield_i
  rw [List.getD_eq_getElem _ _ hi_cs,
    ← show TrinomialField.equivBits t (fieldOfWord t cs[i.val]) j = cs[i.val].testBit j.val by
      simp [fieldOfWord, TrinomialField.equivFin, BitString.equivFin_symm_apply,
        Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, j.isLt, w],
    hfield_i, AddEquiv.apply_symm_apply]
  rfl

/-- **Concatenated RS ∘ Hadamard list decoding theorem** for `rsHadamardListCode t k_rs M` at
relative Hamming distance `1 / 2 - 1 / M`, for `2 ≤ M` and a field `TrinomialField t` of size
`2 ^ (2 * 3 ^ t) ≥ 16 * max 1 (k_rs - 1) * M ^ 4`. -/
theorem listDecodes_rsHadamardListCode {t k_rs M : ℕ} (hM : 2 ≤ M)
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t)) :
    (rsHadamardListCode t k_rs M).ListDecodes (1 / 2 - 1 / (M : ℝ)) := by
  intro x f hdist
  let w := 2 * 3 ^ t
  let Qsize := 2 ^ w
  let P := rsPolyOfMsg t k_rs x
  let g : TrinomialField t → BitString w → Bool := fun a b =>
    f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
      if i = 0 then TrinomialField.equivBits t a else b)
  let ePairs : (TrinomialField t × BitString w) ≃ BitString (2 * w) :=
    { toFun := fun p => (BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t p.1 else p.2
      invFun := fun z =>
        ((TrinomialField.equivBits t).symm (BitString.block z 0), BitString.block z 1)
      left_inv := fun ⟨a, b⟩ => by simp [BitString.block_blocksEquiv_symm]
      right_inv := fun z => by
        apply (BitString.blocksEquiv (m := 2) (k := w)).injective
        ext i j
        fin_cases i <;> simp [BitString.block] }
  have hagree_sum :
      ∑ α : TrinomialField t, hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) =
        (Finset.univ.filter fun z : BitString (2 * w) =>
          f z = (rsHadamardListCode t k_rs M).encode x z).card := by
    simp only [hadamardAgreeCount, Finset.card_filter]
    rw [← Fintype.sum_prod_type (f := fun p : TrinomialField t × BitString w =>
      if g p.1 p.2 = BitString.hadamardCode (TrinomialField.equivBits t (P.eval p.1)) p.2
      then (1 : ℕ) else 0)]
    refine Fintype.sum_equiv ePairs _ _ fun p => ?_
    simp only [rsHadamardListCode, rsHadamardEncode, g, ePairs, Equiv.coe_fn_mk,
      BitString.block_blocksEquiv_symm, Fin.isValue, ↓reduceIte, one_ne_zero,
      AddEquiv.symm_apply_apply]
    rfl
  have htot :
      (∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α))) +
        hammingDist ((rsHadamardListCode t k_rs M).encode x) f = Qsize ^ 2 := by
    rw [hagree_sum, hammingDist_comm, hammingDist,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, BitString.card]
    simp only [Qsize, w, two_mul, pow_add, sq]
  refine exists_rsHadamardDecode_eq_of_agree hQ_large x f ?_
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have htot_r := congrArg (Nat.cast (R := ℝ)) htot
  have hdist_r : (hammingDist ((rsHadamardListCode t k_rs M).encode x) f : ℝ) ≤
      (1 / 2 - 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ) := by
    simpa [Qsize, w, BitString.card, two_mul, pow_add, sq] using hdist
  have hreal : (((M + 2) * Qsize ^ 2 : ℕ) : ℝ) ≤
      ((2 * M * ∑ α : TrinomialField t,
        hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] at htot_r ⊢
    have hid : (2 * (M : ℝ)) * ((1 / 2 + 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ)) =
        ((M : ℝ) + 2) * (Qsize ^ 2 : ℝ) := by
      field_simp
    nlinarith
  exact_mod_cast hreal

end Cslib.Kolmogorov.KtNonBlackBox
