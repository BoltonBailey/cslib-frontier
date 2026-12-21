/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Computability.WordRAM.Time

import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Input Domains, Width Admissibility, and Slab Combinatorics for Unrestricted 3SUM

This module supplies the pure mathematical definitions and combinatorial lemmas shared by the
unrestricted-weight Word-RAM algorithms for Zero-Weight Triangle (`[Chan2008]`) and
Convolution-3SUM (`[VassilevskaWilliamsWilliams2013]`):

1. **Unrestricted input domains and encodings:** `ZeroTriangleInstance`, its flat row-major
   unsigned encoding `ZeroTriangleInstance.encode`, and the width-admissibility predicates
   `ZeroTriangleInstance.Admissible` and `conv3SumAdmissible` imposing no polynomial magnitude
   restriction on signed edge or array weights.
2. **Length-only slab schedule and unsigned shift:** `chanSlabSize` (depending only on matrix
   dimension `t`, never on word width `W`) and `shiftSigned` mapping `[-M, M]` into `[0, 2M]`.
3. **Fisher–Yates permutation decoding and slab-order partition:** the bijection `fyDecode`
   between `Fin n!` and permutations of `List.range n`, and the lexicographic slab-order
   predicate `SlabPermMatches` together with its unique witness theorem.

## Main definitions

* `ZeroTriangleInstance`, `ZeroTriangleInstance.encode`, `ZeroTriangleInstance.Admissible`:
  unrestricted-weight tripartite Zero-Weight Triangle instances, encoding, and width admissibility.
* `conv3SumAdmissible`: unrestricted-weight width admissibility for Convolution-3SUM.
* `chanSlabSize`: length-only discrete slab-size schedule.
* `shiftSigned`: non-negative shift `z ↦ z + M` on `[-M, M]`.
* `fyStep`, `fyDecodeLoop`, `fyDecode`: Fisher–Yates factorial-number-system permutation decoder.
* `SlabPermMatches`: strict lexicographic ordering of a slab's values under a permutation `π`.

## Main results

* `ZeroTriangleInstance.inputFits_of_admissible`, `inputAdmissible_zeroTriangle`: every
  Zero-Weight Triangle instance fits at every admissible width and admits some fitting width.
* `inputFits_of_conv3SumAdmissible`, `inputAdmissible_conv3Sum`: analogous fitting and
  admissibility guarantees for arbitrary signed integer lists.
* `chanSlabSize_work_le`: the product `d! · (⌈log₂(2t)⌉ + 2)^d · 2^d` stays bounded by `t + 2`.
* `existsUnique_fyDecode_slabPermMatches`: every weight vector matches a unique Fisher–Yates
  permutation index `< d!`.

## Implementation notes

`shiftSigned` maps signed values with `|z| ≤ M` into `[0, 2M]` so that all comparisons and
difference keys run using standard unsigned Word-RAM arithmetic without width queries. Pure
matrix/encoding helpers (`encodeMatrix`, `shiftSigned`, `fyStep`, `fyDecodeLoop`, `fyDecode`,
`SlabPermMatches`) are `@[expose]` so downstream execution modules can unfold them directly.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM

/-! ## Input Domains, Encodings, and Unrestricted Width Admissibility -/

/-- An unrestricted-weight Zero-Weight Triangle instance: `t` vertices per part and three
`t × t` signed integer edge-weight matrices, with no polynomial magnitude restriction. -/
structure ZeroTriangleInstance where
  /-- Number of vertices in each of the three parts `A`, `B`, `C`. -/
  t : ℕ
  /-- Edge weights between parts `A` and `B`. -/
  wAB : Fin t → Fin t → ℤ
  /-- Edge weights between parts `B` and `C`. -/
  wBC : Fin t → Fin t → ℤ
  /-- Edge weights between parts `A` and `C`. -/
  wAC : Fin t → Fin t → ℤ

/-- Row-major flat unsigned encoding of a `t × t` signed integer matrix using `Signed.encode`. -/
@[expose] def encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ) : List ℕ :=
  (List.finRange t).flatMap fun a =>
    (List.finRange t).map fun b => Signed.encode (M a b)

/-- Flat unsigned Word-RAM encoding of a `ZeroTriangleInstance`: `t` followed by row-major
`Signed.encode` entries of `wAB`, `wBC`, and `wAC` (length `1 + 3 * t * t`). -/
@[expose] def ZeroTriangleInstance.encode (I : ZeroTriangleInstance) : List ℕ :=
  I.t :: (encodeMatrix I.wAB ++ encodeMatrix I.wBC ++ encodeMatrix I.wAC)

/-- Unrestricted-weight width admissibility for Zero-Weight Triangle: physical word width
`W ≥ 6 * ⌈log₂(t + 2)⌉` and each weight satisfies `z.natAbs < 2 ^ (W - 4)`. -/
@[expose] def ZeroTriangleInstance.Admissible (I : ZeroTriangleInstance) (W : ℕ) : Prop :=
  6 * Nat.clog 2 (I.t + 2) ≤ W ∧
    ∀ a b : Fin I.t,
      (I.wAB a b).natAbs < 2 ^ (W - 4) ∧
      (I.wBC a b).natAbs < 2 ^ (W - 4) ∧
      (I.wAC a b).natAbs < 2 ^ (W - 4)

/-- Unrestricted-weight width admissibility for Convolution-3SUM over an arbitrary integer list:
`W ≥ max 8 (6 * ⌈log₂(n + 2)⌉)` and every entry satisfies `z.natAbs < 2 ^ (W - 6)`. -/
@[expose] def conv3SumAdmissible (input : List ℤ) (W : ℕ) : Prop :=
  max 8 (6 * Nat.clog 2 (input.length + 2)) ≤ W ∧
    ∀ z ∈ input, z.natAbs < 2 ^ (W - 6)

private def maxAbsList : List ℤ → ℕ
  | [] => 0
  | z :: zs => max z.natAbs (maxAbsList zs)

private theorem le_maxAbsList : ∀ {xs : List ℤ} {z : ℤ}, z ∈ xs → z.natAbs ≤ maxAbsList xs
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => (le_maxAbsList h).trans (le_max_right _ _)

/-- The flat row-major encoding of a `t × t` matrix has length `t * t`. -/
theorem length_encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ) :
    (encodeMatrix M).length = t * t := by
  simp [encodeMatrix, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Entry `a * t + b` of `encodeMatrix M` is `Signed.encode (M a b)`. -/
theorem getElem_encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ)
    (a b : Fin t) (h : a.val * t + b.val < (encodeMatrix M).length) :
    (encodeMatrix M)[a.val * t + b.val]'h = Signed.encode (M a b) := by
  have hq := List.getElem?_flatMap_mul_add (List.finRange t)
    (fun r => (List.finRange t).map (Signed.encode <| M r ·)) t (by simp)
    (by simpa only [List.length_finRange] using a.isLt) b.isLt
  rw [show (List.finRange t).flatMap (fun r => (List.finRange t).map (Signed.encode <| M r ·)) =
      encodeMatrix M from rfl,
    List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by simp [b.isLt])] at hq
  simpa using hq

/-- Membership characterization for `encodeMatrix M`. -/
theorem mem_encodeMatrix_iff {t : ℕ} {M : Fin t → Fin t → ℤ} {v : ℕ} :
    v ∈ encodeMatrix M ↔ ∃ a b : Fin t, Signed.encode (M a b) = v := by
  simp only [encodeMatrix, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]

/-- Power-of-two upper bound `(t + 2)^k ≤ 2^(k * ⌈log₂(t + 2)⌉)`. -/
theorem two_pow_mul_clog_ge (k t : ℕ) :
    (t + 2) ^ k ≤ 2 ^ (k * Nat.clog 2 (t + 2)) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two (t + 2)) k

private theorem fits_signed_encode_of_lt_two_pow_sub {z : ℤ} {W k : ℕ}
    (hk : 1 ≤ k) (hkW : k ≤ W) (hm : z.natAbs < 2 ^ (W - k)) : Fits W (Signed.encode z) := by
  have := Signed.encode_le_two_mul_add_one (Nat.le_sub_one_of_lt hm)
  have hpow : 2 * 2 ^ (W - k) ≤ 2 ^ W := by
    simpa only [pow_succ'] using
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : W - k + 1 ≤ W)
  have := Nat.two_pow_pos (W - k)
  exact show Signed.encode z < 2 ^ W by omega

/-- Linear combinations `c * m + d` fit in `W` bits when `m < 2^(W - k)` and `c + d ≤ 2^k`. -/
theorem fits_of_mul_add_le_pow {W k m c d : ℕ}
    (hk : k ≤ W) (hc : 0 < c) (hm : m < 2 ^ (W - k)) (hcd : c + d ≤ 2 ^ k) :
    Fits W (c * m + d) := by
  have hpos : 1 ≤ 2 ^ (W - k) := Nat.one_le_two_pow
  have hpow : 2 ^ k * 2 ^ (W - k) = 2 ^ W := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h3 : (c + d) * 2 ^ (W - k) ≤ 2 ^ W := hpow ▸ Nat.mul_le_mul_right _ hcd
  exact show c * m + d < 2 ^ W by nlinarith

private theorem natAbs_lt_two_pow_of_le_maxAbs {M W k : ℕ} {z : ℤ}
    (hW : Nat.log 2 (M + 1) + (k + 1) ≤ W) (hz : z.natAbs ≤ M) :
    z.natAbs < 2 ^ (W - k) :=
  (Nat.lt_succ_of_le hz).trans ((Nat.lt_pow_succ_log_self Nat.one_lt_two (M + 1)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Every `ZeroTriangleInstance` fits at any admissible width `W`. -/
theorem ZeroTriangleInstance.inputFits_of_admissible {I : ZeroTriangleInstance} {W : ℕ}
    (hW : I.Admissible W) : InputFits W I.encode := by
  obtain ⟨hW6, hbd⟩ := hW
  have hclog : 1 ≤ Nat.clog 2 (I.t + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have hpow3 : (I.t + 2) ^ 3 ≤ 2 ^ W :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)).trans
      ((two_pow_mul_clog_ge 6 I.t).trans (Nat.pow_le_pow_right (by decide) hW6))
  have hcub : 1 + 3 * (I.t * I.t) < (I.t + 2) ^ 3 := by
    have : (I.t + 2) ^ 3 = I.t * I.t * I.t + 6 * (I.t * I.t) + 12 * I.t + 8 := by ring
    omega
  refine ⟨by
      simp only [Fits, ZeroTriangleInstance.encode, List.length_cons, List.length_append,
        length_encodeMatrix]
      omega,
    fun v hv => ?_⟩
  simp only [ZeroTriangleInstance.encode, List.mem_cons, List.mem_append,
    mem_encodeMatrix_iff] at hv
  rcases hv with rfl | ((⟨a, b, rfl⟩ | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩)
  · exact show I.t < 2 ^ W by nlinarith
  · exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hbd a b).1
  · exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hbd a b).2.1
  · exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hbd a b).2.2

/-- Every `ZeroTriangleInstance` has an admissible fitting word width (unrestricted universe). -/
theorem inputAdmissible_zeroTriangle :
    InputAdmissible (fun _ (I : ZeroTriangleInstance) => I.encode)
      ZeroTriangleInstance.Admissible := fun I => by
  let flatM : List ℤ :=
    (List.finRange I.t).flatMap fun a =>
      (List.finRange I.t).flatMap fun b => [I.wAB a b, I.wBC a b, I.wAC a b]
  let W := max (6 * Nat.clog 2 (I.t + 2)) (Nat.log 2 (maxAbsList flatM + 1) + 5)
  have hAd : I.Admissible W := ⟨le_max_left _ _, fun a b => by
    have h (z : ℤ) (hz : z ∈ ([I.wAB a b, I.wBC a b, I.wAC a b] : List ℤ)) :
        z.natAbs < 2 ^ (W - 4) :=
      natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList (by
        simp only [flatM, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨a, b, hz⟩))
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩⟩
  exact ⟨W, hAd, I.inputFits_of_admissible hAd⟩

/-- Every list of integers fits at any `conv3SumAdmissible` width `W`. -/
theorem inputFits_of_conv3SumAdmissible {input : List ℤ} {W : ℕ}
    (hW : conv3SumAdmissible input W) : InputFits W (input.map Signed.encode) := by
  have hpow : (input.length + 2) ^ 2 ≤ 2 ^ W :=
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)).trans
      ((two_pow_mul_clog_ge 6 input.length).trans
        (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans hW.1)))
  refine ⟨show (input.map Signed.encode).length < 2 ^ W by simp only [List.length_map]; nlinarith,
    fun v hv => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
  have h8 : 8 ≤ W := (le_max_left _ _).trans hW.1
  exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hW.2 z hz)

/-- Every list of integers has a `conv3SumAdmissible` fitting width (unrestricted universe). -/
theorem inputAdmissible_conv3Sum :
    InputAdmissible (fun _ (input : List ℤ) => input.map Signed.encode) conv3SumAdmissible :=
  fun input =>
    let W := max (max 8 (6 * Nat.clog 2 (input.length + 2))) (Nat.log 2 (maxAbsList input + 1) + 7)
    have hAd : conv3SumAdmissible input W :=
      ⟨le_max_left _ _, fun _ hz =>
        natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList hz)⟩
    ⟨W, hAd, inputFits_of_conv3SumAdmissible hAd⟩

/-! ## Length-Only Discrete Parameter Schedule and Unsigned Shift -/

/-- `[Chan2008]` slab size `d(t) = max 1 (⌊log₂(t + 2)⌋ / (3 * ⌊log₂(⌊log₂(t + 2)⌋ + 2)⌋))`,
depending strictly on the matrix dimension `t` (never on physical word width `W`). -/
@[expose] def chanSlabSize (t : ℕ) : ℕ :=
  let b := Nat.log 2 (t + 2)
  max 1 (b / (3 * Nat.log 2 (b + 2)))

/-- Unsigned shift `z ↦ z + M` mapping signed integers with `z.natAbs ≤ M` into `[0, 2 * M]`. -/
@[expose] def shiftSigned (M : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then M - z.natAbs else M + z.natAbs

/-- Coercing `shiftSigned M z` back to `ℤ` recovers `z + M` whenever `z.natAbs ≤ M`. -/
theorem shiftSigned_coe {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    (shiftSigned M z : ℤ) = z + (M : ℤ) := by
  unfold shiftSigned
  split_ifs <;> omega

/-- `shiftSigned M z` is bounded above by `2 * M` whenever `z.natAbs ≤ M`. -/
theorem shiftSigned_le_two_mul {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    shiftSigned M z ≤ 2 * M := by
  unfold shiftSigned
  split_ifs <;> omega

/-- Three shifted signed weights sum to `3 * M` iff the underlying signed weights sum to `0`. -/
theorem shiftSigned_sum_three_iff {M : ℕ} {a b c : ℤ}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M) :
    shiftSigned M a + shiftSigned M b + shiftSigned M c = 3 * M ↔ a + b + c = 0 := by
  grind [shiftSigned_coe]

/-- The slab size `chanSlabSize t` is always at least `1`. -/
theorem chanSlabSize_pos (t : ℕ) : 1 ≤ chanSlabSize t :=
  le_max_left 1 _

/-- When `chanSlabSize t ≥ 2`, the dominance-search work product
`d! * (⌈log₂(2t)⌉ + 2)^d * 2^d` is bounded by `t + 2`. -/
theorem chanSlabSize_work_le {t : ℕ} (hd2 : 2 ≤ chanSlabSize t) :
    (chanSlabSize t).factorial * (Nat.clog 2 (2 * t) + 2) ^ chanSlabSize t *
      2 ^ chanSlabSize t ≤ t + 2 := by
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  set d := chanSlabSize t
  set L := Nat.clog 2 (2 * t)
  have hd_eq : d = b / (3 * ll) := by
    have : d = max 1 (b / (3 * ll)) := rfl
    omega
  have hb2_lt : b + 2 < 2 ^ (ll + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (b + 2)
  have hll4 : 4 ≤ ll := by
    by_contra hlt
    rcases (by omega : ll = 0 ∨ ll = 1 ∨ ll = 2 ∨ ll = 3) with h | h | h | h <;>
      rw [h] at hd_eq hb2_lt <;> norm_num at hd_eq hb2_lt <;> omega
  have hmul_b : d * (3 * ll) ≤ b := by
    simpa only [hd_eq, Nat.mul_comm] using Nat.mul_div_le b (3 * ll)
  have hL_le : L ≤ b + 2 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by
    have : t + 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (t + 2)
    rw [pow_succ']
    omega)
  have hL2_le : L + 2 ≤ 2 ^ (ll + 2) := by
    rw [pow_succ']
    have : 24 ≤ b := by nlinarith
    omega
  have hd_le : d ≤ 2 ^ (ll + 1) := (hd_eq ▸ Nat.div_le_self b (3 * ll)).trans (by omega)
  calc d.factorial * (L + 2) ^ d * 2 ^ d
      ≤ (2 ^ (ll + 1)) ^ d * (2 ^ (ll + 2)) ^ d * 2 ^ d := by
        gcongr
        exact (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hd_le d)
    _ = 2 ^ (d * (2 * ll + 4)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ t + 2 := Nat.pow_log_le_self 2 (by omega)

/-! ## Fisher–Yates Factorial Decoding Bijection -/

/-- One swap-and-pop Fisher–Yates step: extracts entry `q` and moves the last entry into slot `q`,
shrinking the remaining pool by one. -/
@[expose] def fyStep (pool : List ℕ) (q : ℕ) : ℕ × List ℕ :=
  let v := pool.getD q 0
  let last := pool.getD (pool.length - 1) 0
  let p' := (pool.set q last).take (pool.length - 1)
  (v, p')

/-- Recursive Fisher–Yates permutation decoder over a mutable pool of size `k`. -/
@[expose] def fyDecodeLoop : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, pool, rem =>
    let q := rem % (k + 1)
    let (v, pool') := fyStep pool q
    v :: fyDecodeLoop k pool' (rem / (k + 1))

/-- Decodes a factorial-system index `idx` into a permutation of `List.range n`. -/
@[expose] def fyDecode (n idx : ℕ) : List ℕ :=
  fyDecodeLoop n (List.range n) idx

/-- Each valid `fyStep` preserves the multiset of elements and shrinks the pool length by one. -/
theorem fyStep_perm {pool : List ℕ} {q : ℕ} (hq : q < pool.length) :
    ((fyStep pool q).1 :: (fyStep pool q).2).Perm pool ∧
      (fyStep pool q).2.length = pool.length - 1 := by
  rcases List.eq_nil_or_concat pool with rfl | ⟨pref, last, rfl⟩
  · simp at hq
  · simp only [fyStep, List.concat_eq_append, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.length_take, List.length_set, Nat.min_eq_left (Nat.le_succ _),
      and_true] at hq ⊢
    have hlast : (pref ++ [last]).getD pref.length 0 = last := by simp
    rw [hlast]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
        Option.getD_some, List.set_append_left _ _ hlt, List.take_left' (by simp),
        List.set_eq_take_cons_drop _ hlt]
      conv_rhs => rw [← List.take_append_drop q pref, List.drop_eq_getElem_cons hlt]
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    · rw [hlast, List.set_append_right _ _ le_rfl]
      simp only [Nat.sub_self, List.set_cons_zero, List.take_left]
      exact (List.perm_append_singleton last pref).symm

private theorem fyDecodeLoop_perm : ∀ (k : ℕ) (pool : List ℕ) (rem : ℕ),
    pool.length = k → (fyDecodeLoop k pool rem).Perm pool
  | 0, [], _, _ => .refl _
  | 0, _ :: _, _, h => by simp at h
  | k + 1, pool, rem, hlen => by
    obtain ⟨hperm, hlen'⟩ := fyStep_perm (pool := pool) (q := rem % (k + 1))
      (by simpa only [hlen] using Nat.mod_lt rem (Nat.succ_pos k))
    exact (List.Perm.cons _ (fyDecodeLoop_perm k _ _ (hlen'.trans (by omega)))).trans hperm

private theorem fyDecodeLoop_injective : ∀ (k : ℕ) (pool : List ℕ),
    pool.length = k → pool.Nodup →
    ∀ r₁ r₂ : ℕ, r₁ < k.factorial → r₂ < k.factorial →
      fyDecodeLoop k pool r₁ = fyDecodeLoop k pool r₂ → r₁ = r₂
  | 0, _, _, _, _, _, hr₁, hr₂, _ => by
    simp only [Nat.factorial_zero] at hr₁ hr₂
    omega
  | k + 1, pool, hlen, hnd, r₁, r₂, hr₁, hr₂, heq => by
    obtain ⟨hv_eq, htl_eq⟩ := List.cons.inj heq
    have hq₁ : r₁ % (k + 1) < pool.length := hlen.symm ▸ Nat.mod_lt r₁ (Nat.succ_pos k)
    have hq₂ : r₂ % (k + 1) < pool.length := hlen.symm ▸ Nat.mod_lt r₂ (Nat.succ_pos k)
    simp only [List.getD_eq_getElem?_getD, hq₁, hq₂, getElem?_pos, Option.getD_some] at hv_eq
    have hmod := (List.Nodup.getElem_inj_iff hnd).mp hv_eq
    rw [hmod] at htl_eq
    obtain ⟨hperm, hlen'⟩ := fyStep_perm hq₂
    have hdiv := fyDecodeLoop_injective k _ (hlen'.trans (by omega))
      (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd)).2 _ _
      (Nat.div_lt_of_lt_mul (Nat.factorial_succ k ▸ hr₁))
      (Nat.div_lt_of_lt_mul (Nat.factorial_succ k ▸ hr₂)) htl_eq
    rw [← Nat.div_add_mod r₁ (k + 1), ← Nat.div_add_mod r₂ (k + 1), hdiv, hmod]

/-- `fyDecode n idx` is always a permutation of `List.range n`. -/
theorem fyDecode_perm (n idx : ℕ) : (fyDecode n idx).Perm (List.range n) :=
  fyDecodeLoop_perm n (List.range n) idx List.length_range

private theorem fyDecode_surjective {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) :
    ∃ idx < n.factorial, fyDecode n idx = p :=
  let rec go : ∀ k pool p, pool.length = k → p.Perm pool →
      ∃ idx < k.factorial, fyDecodeLoop k pool idx = p
    | 0, pool, p, hlen, hp => by
      obtain rfl : pool = [] := List.eq_nil_of_length_eq_zero hlen
      exact ⟨0, Nat.one_pos, by simp [fyDecodeLoop, (List.Perm.nil_eq hp.symm).symm]⟩
    | k + 1, _, [], hlen, hp => absurd hp.length_eq (by simp [hlen])
    | k + 1, pool, hd :: tl, hlen, hp => by
      obtain ⟨q, hq, hpool_q⟩ := List.getElem_of_mem (hp.subset List.mem_cons_self)
      obtain ⟨hperm, hlen'⟩ := fyStep_perm hq
      have hv : (fyStep pool q).1 = hd := by
        simp [fyStep, List.getD_eq_getElem?_getD, hq, hpool_q]
      obtain ⟨rem, hrem, hrec⟩ := go k _ tl (hlen'.trans (by omega))
        ((List.perm_cons hd).mp (hp.trans (hv ▸ hperm).symm))
      refine ⟨(k + 1) * rem + q, by rw [Nat.factorial_succ]; nlinarith, ?_⟩
      simp only [fyDecodeLoop, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : q < k + 1),
        Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt (by omega : q < k + 1),
        Nat.add_zero, hv, hrec]
  go n (List.range n) p List.length_range hp

/-! ## Exact Lexicographic Partition Across Slab Permutations -/

/-- A permutation `π` of length `d` matches a value vector `v` when adjacent entries along `π`
are strictly increasing in `(v (π[r]), π[r])`. -/
@[expose] def SlabPermMatches (d : ℕ) (v : ℕ → ℤ) (π : List ℕ) : Prop :=
  ∀ r : ℕ, r + 1 < d →
    v (π.getD r 0) < v (π.getD (r + 1) 0) ∨
      (v (π.getD r 0) = v (π.getD (r + 1) 0) ∧ π.getD r 0 < π.getD (r + 1) 0)

/-- Expresses `SlabPermMatches` for `wAB + wBC` as a family of `d - 1` unsigned dominance
inequalities separating `wAB` on the left from `wBC` on the right. -/
theorem slabPermMatches_iff_shifted {d M : ℕ} {wAB wBC : ℕ → ℤ} {π : List ℕ}
    (hπ_len : π.length = d) (hπ_nd : π.Nodup)
    (hAB : ∀ k, (wAB k).natAbs ≤ M) (hBC : ∀ k, (wBC k).natAbs ≤ M) :
    SlabPermMatches d (fun k => wAB k + wBC k) π ↔
      ∀ r : ℕ, r + 1 < d →
        shiftSigned M (wAB (π.getD r 0)) + (2 * M - shiftSigned M (wAB (π.getD (r + 1) 0))) +
          (if π.getD (r + 1) 0 < π.getD r 0 then 1 else 0) ≤
          shiftSigned M (wBC (π.getD (r + 1) 0)) +
            (2 * M - shiftSigned M (wBC (π.getD r 0))) := by
  refine forall₂_congr fun r hr => ?_
  have hne : π.getD r 0 ≠ π.getD (r + 1) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < π.length),
      List.getElem?_eq_getElem (by omega : r + 1 < π.length), Option.getD_some,
      ne_eq, List.Nodup.getElem_inj_iff hπ_nd]
    omega
  grind [shiftSigned_coe, shiftSigned_le_two_mul]

/-- Every value vector `v` on `Fin d` matches a unique Fisher–Yates permutation index `< d!`. -/
theorem existsUnique_fyDecode_slabPermMatches (d : ℕ) (v : ℕ → ℤ) :
    ∃! idx : ℕ, idx < d.factorial ∧ SlabPermMatches d v (fyDecode d idx) := by
  let leKey : ℕ → ℕ → Bool := fun i j => decide (v i < v j ∨ v i = v j ∧ i ≤ j)
  let p := (List.range d).mergeSort leKey
  have hp_perm : p.Perm (List.range d) := List.mergeSort_perm (List.range d) leKey
  have hp_len : p.length = d := hp_perm.length_eq.trans List.length_range
  have hp_strict : p.Pairwise (fun a b => v a < v b ∨ v a = v b ∧ a < b) :=
    ((List.pairwise_mergeSort (le := leKey) (by grind) (by grind) (List.range d)).and
      (hp_perm.nodup_iff.mpr List.nodup_range)).imp fun h => by
        simp only [leKey, decide_eq_true_eq] at h
        omega
  have hp_match : SlabPermMatches d v p := fun r hr => by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < p.length),
      List.getElem?_eq_getElem (by omega : r + 1 < p.length)] using
      List.pairwise_iff_getElem.mp hp_strict r (r + 1) (by omega) (by omega) (by omega)
  obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := fyDecode_surjective hp_perm
  refine ⟨idx₀, ⟨hidx₀_lt, hidx₀_eq.symm ▸ hp_match⟩, ?_⟩
  rintro idx ⟨hidx_lt, hmatch⟩
  apply fyDecodeLoop_injective d (List.range d) List.length_range List.nodup_range _ _
    hidx_lt hidx₀_lt
  change fyDecode d idx = fyDecode d idx₀
  rw [hidx₀_eq]
  have hq_perm : (fyDecode d idx).Perm (List.range d) := fyDecode_perm d idx
  have hq_len : (fyDecode d idx).length = d := hq_perm.length_eq.trans List.length_range
  have : IsTrans ℕ (fun a b => v a < v b ∨ v a = v b ∧ a < b) := ⟨fun _ _ _ _ _ => by omega⟩
  have hq_strict : (fyDecode d idx).Pairwise (fun a b => v a < v b ∨ v a = v b ∧ a < b) :=
    List.IsChain.pairwise (l := fyDecode d idx) (List.isChain_iff_getElem.mpr fun i hi => by
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < (fyDecode d idx).length),
        List.getElem?_eq_getElem hi] using hmatch i (by omega))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ => by omega)
    hq_strict hp_strict (hq_perm.trans hp_perm.symm)

/-- A matching permutation sorts `v` in non-decreasing order. -/
theorem slabPermMatches_mono {d : ℕ} {v : ℕ → ℤ} {π : List ℕ}
    (hm : SlabPermMatches d v π) {i j : ℕ} (hij : i ≤ j) (hj : j < d) :
    v (π.getD i 0) ≤ v (π.getD j 0) := by
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih => grind [hm k hj]

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
