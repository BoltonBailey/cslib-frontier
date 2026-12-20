/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.WordCount

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Rows
import Mathlib.Data.List.GetD

/-!
# `HistreeDesc` structure and fixed-width bit-string encoding

Succinct `Histree` descriptions (`Cslib.Complexity.HistreeDesc`), structured encoding
(`Cslib.Complexity.encHistreeDesc`), fixed-width bit-string codec (`Cslib.Complexity.descBitLen`,
`Cslib.Complexity.encodeDesc`, `Cslib.Complexity.decodeDesc`), lexicographic binary-value order,
and polynomial-time codec certificates [Li2024].

## Main definitions

* `Cslib.Complexity.HistreeDesc`, `Cslib.Complexity.encHistreeDesc`,
  `Cslib.Complexity.HistreeDesc.inRange`, `Cslib.Complexity.HistreeDesc.failed`,
  `Cslib.Complexity.HistreeDesc.wellFormed`.
* `Cslib.Complexity.descBitLen`, `Cslib.Complexity.encodeDesc`, `Cslib.Complexity.decodeDesc`.

## Main results

* `Cslib.Complexity.binaryValue_lt_of_prefix_false_true`,
  `Cslib.Complexity.wordLt_iff_binaryValue_lt`.
* `Cslib.Complexity.length_encodeDesc`, `Cslib.Complexity.decodeDesc_encodeDesc_append`,
  `Cslib.Complexity.decodeDesc_append_of_le`.
* `Cslib.Complexity.computableInPolyTime_histreeDesc_wellFormed`,
  `Cslib.Complexity.computableInPolyTime_descBitLen`,
  `Cslib.Complexity.computableInPolyTime_decodeDesc`.

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Lexicographic and binary-value helpers -/

/-- Equal-length bit strings differing first at `i` (`u[i] = false`, `v[i] = true`) satisfy
`binaryValue u < binaryValue v`. -/
theorem binaryValue_lt_of_prefix_false_true {u v : List Bool} (hlen : u.length = v.length)
    {i : ℕ} (hi : i < u.length)
    (hpref : ∀ j < i, u.getD j false = v.getD j false)
    (hu : u.getD i false = false) (hv : v.getD i false = true) :
    BitString.binaryValue u < BitString.binaryValue v := by
  have htake : u.take i = v.take i := List.ext_getElem (by simp [hlen]) fun j hj₁ _ => by
    have hji : j < i := (List.length_take ▸ hj₁).trans_le (Nat.min_le_left _ _)
    simpa only [List.getElem_take, ← List.getD_eq_getElem _ false (hji.trans hi),
      ← List.getD_eq_getElem _ false (hlen ▸ hji.trans hi)] using hpref j hji
  have hsplit (w : List Bool) (hw : i < w.length) (b : Bool) (hb : w.getD i false = b) :
      w = w.take i ++ b :: w.drop (i + 1) := by
    rw [← hb, List.getD_eq_getElem _ false hw, ← List.drop_eq_getElem_cons hw,
      List.take_append_drop]
  rw [hsplit u hi false hu, hsplit v (hlen ▸ hi) true hv, htake,
    BitString.binaryValue_append, BitString.binaryValue_append,
    BitString.binaryValue_cons, BitString.binaryValue_cons]
  have hlt := BitString.binaryValue_lt_two_pow (u.drop (i + 1))
  simp only [List.length_cons, List.length_drop, hlen, Bool.toNat_false, Bool.toNat_true] at hlt ⊢
  omega

/-- On equal-length words, `BitString.wordLt` agrees with `<` on `BitString.binaryValue`. -/
theorem wordLt_iff_binaryValue_lt {u v : List Bool} (hlen : u.length = v.length) :
    BitString.wordLt u v = true ↔ BitString.binaryValue u < BitString.binaryValue v := by
  simp only [BitString.wordLt, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine ⟨fun ⟨i, hi, hpref, hu, hv⟩ => binaryValue_lt_of_prefix_false_true hlen hi hpref hu hv,
    fun hlt => ?_⟩
  have hex : ∃ i, i < u.length ∧ u.getD i false ≠ v.getD i false := by
    by_contra hall
    push Not at hall
    exact Nat.lt_irrefl _ ((List.ext_getElem hlen fun i hi₁ hi₂ => by
      simpa only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using hall i hi₁) ▸
      hlt)
  classical
  let i := Nat.find hex
  obtain ⟨hi, hdiff⟩ := Nat.find_spec hex
  have hpref : ∀ j < i, u.getD j false = v.getD j false := fun j hj =>
    of_not_not fun h => Nat.find_min hex hj ⟨hj.trans hi, h⟩
  cases hu : u.getD i false <;> cases hv : v.getD i false
  · exact absurd (hu.trans hv.symm) hdiff
  · exact ⟨i, hi, hpref, hu, hv⟩
  · have := binaryValue_lt_of_prefix_false_true hlen.symm (hlen ▸ hi)
      (fun j hj => (hpref j hj).symm) hv hu
    omega
  · exact absurd (hu.trans hv.symm) hdiff

/-! ### `HistreeDesc` and fixed-width bit-string encoding -/

/-- Succinct description of `Histree(C, f)` on a perfect binary tree of height `d` with `N`-bit
labels [Li2024]:
- when `isFailed = false`, full post-order traversal reached the root `[]` with `N`-bit label
  `rootSeed`;
- when `isFailed = true`, `uPath` (`|uPath| < d`) is the post-order-first node whose children's
  labels `vL ++ vR` lie outside `Range(C)`, and `leftSeeds` stores the `N`-bit labels of the
  proper left siblings `{uPath.take k ++ [false] | uPath[k] = true}` in order of increasing `k`. -/
structure HistreeDesc where
  /-- Whether the post-order traversal halted at an out-of-range node. -/
  isFailed : Bool
  /-- Root seed when `isFailed = false` (empty when `isFailed = true`). -/
  rootSeed : List Bool
  /-- Post-order-first failing internal node path when `isFailed = true`. -/
  uPath : List Bool
  /-- Labels of proper left siblings along `uPath`. -/
  leftSeeds : List (List Bool)
  /-- Label of left child `uPath ++ [false]`. -/
  vL : List Bool
  /-- Label of right child `uPath ++ [true]`. -/
  vR : List Bool
  deriving DecidableEq

/-- Framed structured encoding of `HistreeDesc`. -/
enc_structure encHistreeDesc : HistreeDesc where
  isFailed : encBool,
  rootSeed : encBits,
  uPath : encBits,
  leftSeeds : (encList encBits),
  vL : encBits,
  vR : encBits

namespace HistreeDesc

/-- Canonical constructor for an `.inRange` description with root seed `r`. -/
@[expose] def inRange (r : List Bool) : HistreeDesc := ⟨false, r, [], [], [], []⟩

/-- Canonical constructor for a `.failed` description at node `u`. -/
@[expose] def failed (u : List Bool) (ls : List (List Bool)) (vL vR : List Bool) : HistreeDesc :=
  ⟨true, [], u, ls, vL, vR⟩

/-- Well-formedness check for a `HistreeDesc` of label width `N` and tree height `d`. -/
@[expose] def wellFormed (N d : ℕ) (D : HistreeDesc) : Bool :=
  if !D.isFailed then
    decide (D.rootSeed.length = N) && D.uPath.isEmpty && D.leftSeeds.isEmpty &&
      D.vL.isEmpty && D.vR.isEmpty
  else
    D.rootSeed.isEmpty && decide (D.uPath.length < d) &&
      decide (D.leftSeeds.length = D.uPath.count true) &&
      D.leftSeeds.all (fun s => decide (s.length = N)) &&
      decide (D.vL.length = N) && decide (D.vR.length = N)

/-- Unpacked characterization of `wellFormed` for an in-range description (`isFailed = false`). -/
theorem wellFormed_iff_of_isFailed_false {N d : ℕ} {D : HistreeDesc} (hf : D.isFailed = false) :
    D.wellFormed N d = true ↔
      D.rootSeed.length = N ∧ D.uPath = [] ∧ D.leftSeeds = [] ∧ D.vL = [] ∧ D.vR = [] := by
  simp [wellFormed, hf, and_assoc]

/-- Unpacked characterization of `wellFormed` for a failed description (`isFailed = true`). -/
theorem wellFormed_iff_of_isFailed_true {N d : ℕ} {D : HistreeDesc} (hf : D.isFailed = true) :
    D.wellFormed N d = true ↔
      D.rootSeed = [] ∧ D.uPath.length < d ∧ D.leftSeeds.length = D.uPath.count true ∧
        (∀ s ∈ D.leftSeeds, s.length = N) ∧ D.vL.length = N ∧ D.vR.length = N := by
  simp [wellFormed, hf, and_assoc]

/-- Every stored left-sibling seed has length bounded by the encoded description length. -/
theorem length_getD_leftSeeds_le_enc (D : HistreeDesc) (i : ℕ) :
    (D.leftSeeds.getD i []).length ≤ (encHistreeDesc D).length := by
  refine le_trans ?_ (encHistreeDesc_leftSeeds_length_le D)
  by_cases hidx : i < D.leftSeeds.length
  · rw [List.getD_eq_getElem _ _ hidx]
    exact SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
      D.leftSeeds _ (List.getElem_mem hidx)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
    simp

end HistreeDesc

/-- Fixed bit-string length for encoding a `HistreeDesc` of label width `N` and height `d`:
1 tag bit, `N` root-seed bits, `d` unary `uPath`-length bits, `d` path bits, `d * N` left-seed
bits, `N` left-child bits, and `N` right-child bits. -/
@[expose] def descBitLen (N d : ℕ) : ℕ :=
  1 + N + d + d + d * N + N + N

private def padFalse (n : ℕ) (xs : List Bool) : List Bool :=
  xs ++ List.replicate (n - xs.length) false

private theorem length_padFalse {n : ℕ} {xs : List Bool} (h : xs.length ≤ n) :
    (padFalse n xs).length = n := by
  simp [padFalse, Nat.add_sub_of_le h]

/-- Fixed-width bit-string encoding of a well-formed `HistreeDesc` for parameters `(N, d)`. -/
def encodeDesc (N d : ℕ) (D : HistreeDesc) : List Bool :=
  [D.isFailed] ++ padFalse N D.rootSeed ++ padFalse d (List.replicate D.uPath.length true) ++
    padFalse d D.uPath ++ padFalse (d * N) D.leftSeeds.flatten ++
    padFalse N D.vL ++ padFalse N D.vR

/-- Total decoder reading a `HistreeDesc` for parameters `(N, d)` from any bit string. -/
def decodeDesc (N d : ℕ) (w : List Bool) : HistreeDesc :=
  let isFailed := w.getD 0 false
  if !isFailed then
    HistreeDesc.inRange ((w.drop 1).take N)
  else
    let uLen := ((w.drop (1 + N)).take d).count true
    let uPath := ((w.drop (1 + N + d)).take d).take uLen
    let leftSeeds := BitString.listRows (uPath.count true) N (w.drop (1 + N + d + d))
    let vL := (w.drop (1 + N + d + d + d * N)).take N
    let vR := (w.drop (1 + N + d + d + d * N + N)).take N
    HistreeDesc.failed uPath leftSeeds vL vR

private theorem length_flatten_eq_of_forall {N : ℕ} {ls : List (List Bool)}
    (h : ∀ s ∈ ls, s.length = N) : ls.flatten.length = ls.length * N := by
  have hmap : ls.map List.length = List.replicate ls.length N :=
    List.eq_replicate_iff.2 ⟨by simp, fun _ hm =>
      let ⟨s, hs, heq⟩ := List.mem_map.1 hm
      heq ▸ h s hs⟩
  rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]

private theorem drop_add_left_eq {a b : List Bool} {n m : ℕ} (ha : a.length = n) :
    (a ++ b).drop (n + m) = b.drop m := by
  rw [← List.drop_drop, List.drop_left' ha]

/-- Every well-formed `HistreeDesc` encodes to `descBitLen N d` bits. -/
theorem length_encodeDesc {N d : ℕ} {D : HistreeDesc} (hD : D.wellFormed N d = true) :
    (encodeDesc N d D).length = descBitLen N d := by
  unfold encodeDesc descBitLen
  cases hf : D.isFailed
  · obtain ⟨hr, hu, hls, hvL, hvR⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_false hf).1 hD
    simp only [hu, hls, hvL, hvR, hr.le, List.length_append, List.length_singleton,
      List.length_nil, List.length_replicate, List.flatten_nil, length_padFalse, Nat.zero_le]
  · obtain ⟨hr, hu, hls_len, hls_all, hvL, hvR⟩ :=
      (HistreeDesc.wellFormed_iff_of_isFailed_true hf).1 hD
    have hflat_le : D.leftSeeds.flatten.length ≤ d * N := by
      rw [length_flatten_eq_of_forall hls_all, hls_len]
      exact Nat.mul_le_mul_right N (List.count_le_length.trans hu.le)
    simp only [hr, hu.le, hflat_le, hvL.le, hvR.le, List.length_append, List.length_singleton,
      List.length_nil, List.length_replicate, length_padFalse, Nat.zero_le]

/-- Round-trip decoding: `decodeDesc N d` recovers any well-formed `D` from
`encodeDesc N d D ++ extra`. -/
theorem decodeDesc_encodeDesc_append {N d : ℕ} {D : HistreeDesc}
    (hD : D.wellFormed N d = true) (extra : List Bool) :
    decodeDesc N d (encodeDesc N d D ++ extra) = D := by
  cases D with
  | mk isFailed rootSeed uPath leftSeeds vL vR =>
    cases isFailed
    · obtain ⟨hr, rfl, rfl, rfl, rfl⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_false rfl).1 hD
      simp only [decodeDesc, encodeDesc, padFalse, List.append_assoc, List.cons_append,
        List.nil_append, List.getD_cons_zero, Bool.not_false, ↓reduceIte, List.drop_succ_cons,
        List.drop_zero, hr, Nat.sub_self, List.replicate_zero, List.take_left' hr,
        HistreeDesc.inRange]
    · obtain ⟨rfl, hu, hls_len, hls_all, hvL, hvR⟩ :=
        (HistreeDesc.wellFormed_iff_of_isFailed_true rfl).1 hD
      have hflat : leftSeeds.flatten.length = leftSeeds.length * N :=
        length_flatten_eq_of_forall hls_all
      have hflat_le : leftSeeds.flatten.length ≤ d * N :=
        hflat ▸ hls_len ▸ Nat.mul_le_mul_right N (List.count_le_length.trans hu.le)
      have hb0 : ([true] : List Bool).length = 1 := rfl
      have hb1 := length_padFalse (xs := []) (Nat.zero_le N)
      have hb2 := length_padFalse (xs := List.replicate uPath.length true) (by simp [hu.le] : _ ≤ d)
      have hb3 := length_padFalse (n := d) hu.le
      have hb4 := length_padFalse hflat_le
      have hb5 := length_padFalse hvL.le
      have hb6 := length_padFalse hvR.le
      unfold decodeDesc encodeDesc
      dsimp only
      simp only [List.append_assoc, Nat.add_assoc, drop_add_left_eq hb0, drop_add_left_eq hb1,
        drop_add_left_eq hb2, drop_add_left_eq hb3, drop_add_left_eq hb4, List.drop_left' hb1,
        List.drop_left' hb2, List.drop_left' hb3, List.drop_left' hb4, List.drop_left' hb5,
        List.take_left' hb2, List.take_left' hb3, List.take_left' hb5, List.take_left' hb6]
      simp only [List.singleton_append, List.getD_cons_zero, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      have huLen : (padFalse d (List.replicate uPath.length true)).count true = uPath.length := by
        simp [padFalse, List.count_replicate]
      have huPath : (padFalse d uPath).take uPath.length = uPath := by simp [padFalse]
      have hls : BitString.listRows (uPath.count true) N
          (padFalse (d * N) leftSeeds.flatten ++
            (padFalse N vL ++ (padFalse N vR ++ extra))) = leftSeeds := by
        rw [← hls_len, ← BitString.listRows_take]
        simp only [padFalse, List.append_assoc]
        rw [List.take_left' hflat]
        exact BitString.listRows_flatten leftSeeds hls_all
      rw [huLen, huPath, hls]
      simp [padFalse, hvL, hvR, HistreeDesc.failed]

/-- `decodeDesc N d` reads at most the first `descBitLen N d` bits of its input word. -/
theorem decodeDesc_append_of_le {N d : ℕ} {u : List Bool}
    (hu : descBitLen N d ≤ u.length) (extra : List Bool) :
    decodeDesc N d (u ++ extra) = decodeDesc N d u := by
  unfold descBitLen at hu
  unfold decodeDesc
  have htake_drop (a b : ℕ) (hab : a + b ≤ u.length) :
      ((u ++ extra).drop a).take b = (u.drop a).take b := by
    have hb : b ≤ (u.drop a).length := by
      simp only [List.length_drop]
      omega
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length hb]
  dsimp only
  rw [List.getD_append _ _ _ _ (by omega : 0 < u.length)]
  split_ifs
  · rw [htake_drop 1 N (by omega)]
  · rw [htake_drop (1 + N) d (by omega), htake_drop (1 + N + d) d (by omega),
      htake_drop (1 + N + d + d + d * N) N (by omega),
      htake_drop (1 + N + d + d + d * N + N) N (by omega)]
    congr 1
    set uPath := ((u.drop (1 + N + d)).take d).take (((u.drop (1 + N)).take d).count true)
    have hmul : uPath.count true * N ≤ d * N :=
      Nat.mul_le_mul_right N (List.count_le_length.trans (by simp [uPath] : uPath.length ≤ d))
    rw [← BitString.listRows_take, ← BitString.listRows_take (word := u.drop _),
      htake_drop (1 + N + d + d) (uPath.count true * N) (by omega)]

/-! ### Polynomial-time certificates for description encoding -/

/-- `HistreeDesc.wellFormed N d D` is computable in polynomial time (with `N, d` in unary). -/
@[fun_prop]
theorem computableInPolyTime_histreeDesc_wellFormed {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ} {D : γ → HistreeDesc}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => (D a).wellFormed (N a) (d a)) encIn encBool := by
  unfold HistreeDesc.wellFormed
  fun_prop

/-- `descBitLen N d` is computable in polynomial time (with `N, d` in unary). -/
@[fun_prop]
theorem computableInPolyTime_descBitLen {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => descBitLen (N a) (d a)) encIn encUnary := by
  unfold descBitLen
  fun_prop

/-- `decodeDesc N d w` is computable in polynomial time (with `N, d` in unary). -/
@[fun_prop]
theorem computableInPolyTime_decodeDesc {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ} {w : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeDesc (N a) (d a) (w a)) encIn encHistreeDesc := by
  unfold decodeDesc HistreeDesc.inRange HistreeDesc.failed
  fun_prop

end Cslib.Complexity
