/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen

/-!
# Bit-Vector Keys, Stable LSB Radix Sort, Mask Enumeration, and Streaming Histogram Passes

Core definitions, algebraic specifications, and `streamEmit` bridges for multi-tape list primitives.

## Main definitions

* `Turing.MultiTapeTM.evalBits`, `.padBits`: little-endian `b`-bit value and fixed-width padding.
* `Turing.MultiTapeTM.radixPass`, `.radixStep`, `.radixSortLSB`: stable LSB radix sort.
* `Turing.MultiTapeTM.maskStep`, `.allMasks`: doubling enumeration of `{0, 1} ^ n`.
* `Turing.MultiTapeTM.countEmitted`: streaming count emission on sorted `(key, sentinel)` streams.
* `Turing.MultiTapeTM.odds`: odd-indexed subsequence of `List ℕ` (companion to `streamEvens`).

## Main results

* `Turing.MultiTapeTM.radixSortLSB_eq`, `.perm_radixSortLSB`,
  `.radixSortLSB_interleaved_even_odd`, `.radixSortLSB_reassemble_zipIdx`,
  `.radixSortLSB_range_split`: bucket-order, permutation, interleaving, and reassembly laws.
* `Turing.MultiTapeTM.allMasks_eq`: `allMasks n` enumerates `lowBits n 0, …, lowBits n (2 ^ n - 1)`.
* `Turing.MultiTapeTM.countEmitted_radixSortLSB_hits`, `.countEmitted_streamEmit`,
  `.evens_streamEmit`: histogram and alternating stride-2 streaming specifications.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.BitString Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Small arithmetic, list, and encoding helpers -/

/-- Filtering `List.range N` by a predicate true only at `k < N` returns `[k]`. -/
theorem list_range_filter_unique {N k : ℕ} (hk : k < N) (p : ℕ → Bool)
    (ht : p k = true) (hf : ∀ j < N, j ≠ k → p j = false) :
    (List.range N).filter p = [k] := by
  rw [List.filter_congr (q := (· == k)) fun j hj => by
        by_cases hjk : j = k <;> simp_all [List.mem_range.mp hj],
    List.filter_beq, List.count_range, ite_eq_left hk]
  rfl

/-- Truncate a `List.range M` `flatMap` to `N ≤ M` when every tail block `i ∈ [N, M)` is empty. -/
theorem flatMap_range_drop_tail {α : Type*} {N M : ℕ} (hNM : N ≤ M) (f : ℕ → List α)
    (htail : ∀ i, N ≤ i → i < M → f i = []) :
    (List.range M).flatMap f = (List.range N).flatMap f := by
  conv_lhs =>
    rw [show M = N + (M - N) by omega, List.range_add, List.flatMap_append, List.flatMap_map]
  rw [(List.flatMap_eq_nil_iff (l := List.range (M - N))).mpr fun d hd =>
        htail (N + d) (Nat.le_add_right _ _) (Nat.add_lt_of_lt_sub' (List.mem_range.mp hd)),
    List.append_nil]

/-- If `L.map key` is a permutation of `List.range M`, filtering `L` by `key x == k` for `k < M`
returns a singleton `[a]` with `a ∈ L` and `key a = k`. -/
theorem perm_filter_eq_singleton {α : Type*} {L : List α} {key : α → ℕ} {M : ℕ}
    (hperm : (L.map key).Perm (List.range M)) {k : ℕ} (hk : k < M) :
    ∃ a ∈ L, L.filter (fun x => key x == k) = [a] ∧ key a = k := by
  have hlen : (L.filter (fun x => key x == k)).length = 1 := by
    have h := (hperm.filter (· == k)).length_eq
    rw [List.filter_map, List.length_map,
      list_range_filter_unique hk (· == k) (by simp) (fun _ _ hj => by simp [hj])] at h
    exact h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have hmem := List.mem_filter.mp (ha ▸ List.mem_singleton_self a)
  exact ⟨a, hmem.1, ha, eq_of_beq hmem.2⟩

/-- Elements of `(List.range R).flatMap f` are sorted non-decreasingly by `key` when every block
`f v` consists solely of elements with `key = v`. -/
theorem flatMap_range_key_mono {α : Type*} (R : ℕ) (f : ℕ → List α) (key : α → ℕ)
    (hf : ∀ v < R, ∀ a ∈ f v, key a = v) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < ((List.range R).flatMap f).length),
      key (((List.range R).flatMap f)[i]'(lt_of_le_of_lt hij hj)) ≤
        key (((List.range R).flatMap f)[j]'hj) := by
  have hpw : ((List.range R).flatMap f).Pairwise (fun x y => key x ≤ key y) :=
    List.pairwise_flatMap.mpr ⟨fun v hv => List.pairwise_iff_forall_sublist.mpr fun {a b} hab => by
      rw [hf v (List.mem_range.mp hv) a (hab.subset (by simp)),
        hf v (List.mem_range.mp hv) b (hab.subset (by simp))],
      List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx y hy => by
        simp only [List.getElem_range] at hx hy
        rw [hf i (by simpa using hi) x hx, hf j (by simpa using hj) y hy]
        exact hij.le⟩
  intro i j hij hj
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j _ hj hlt

/-- Mapping a pair-indexed function `f (idx / B) (idx % B)` over `List.range (A * B)` equals a
nested `flatMap`/`map` over `List.range A` and `List.range B`. -/
theorem map_range_mul_eq_flatMap {α : Type*} (A B : ℕ) (f : ℕ → ℕ → α) :
    (List.range (A * B)).map (fun idx => f (idx / B) (idx % B)) =
      (List.range A).flatMap fun i => (List.range B).map (f i) := by
  rw [← List.flatMap_range_mul, List.map_flatMap]
  refine List.flatMap_congr fun i _ => List.map_map.trans <| List.map_congr_left fun j hj => by
    have hj' := List.mem_range.mp hj
    simp [Nat.mul_add_div_of_lt i hj', Nat.mod_eq_of_lt hj']

/-- Filtering `(List.range N).flatMap f` by `p` collapses to `(f k).filter p` (or `[]` if `N ≤ k`)
when every other block `i ≠ k` has no `p`-matching elements. -/
theorem filter_flatMap_range_eq {α : Type*} (N : ℕ) (f : ℕ → List α) (p : α → Bool)
    (k : ℕ) (hother : ∀ i < N, i ≠ k → (f i).filter p = []) :
    ((List.range N).flatMap f).filter p = if k < N then (f k).filter p else [] := by
  rw [List.filter_flatMap, List.flatMap_eq_if_mem_of_eq_nil List.nodup_range _ k
    fun i hi hne => hother i (List.mem_range.mp hi) hne]
  simp [List.mem_range]

/-- Every Boolean encoding has length at most `2`. -/
theorem encBool_length_le_two (b : Bool) : (encBool b).length ≤ 2 := by
  cases b <;> enc_len

/-- Shifting a base by `k ≥ 1` before raising to power `d ≤ D` costs at most `k ^ d`. -/
theorem pow_shift_le {x k d D : ℕ} (hk : 1 ≤ k) (hd : d ≤ D) :
    (x + k) ^ d ≤ k ^ d * (x + 1) ^ D :=
  ((Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.le_mul_of_pos_left x hk) k).trans_eq
    (Nat.mul_succ k x).symm) d).trans_eq (Nat.mul_pow _ _ _)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd))

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-! ### 2. Bit-vector key evaluation and stable LSB radix sort -/

/-- Integer value of the first `b` bits of `bs` (least-significant bit first, right-padded with
`false`). -/
@[expose] def evalBits : ℕ → List Bool → ℕ
  | 0, _ => 0
  | b + 1, bs => evalBits b bs + if bs.getD b false then 2 ^ b else 0

/-- `evalBits b bs` is strictly below `2 ^ b`. -/
theorem evalBits_lt (b : ℕ) (bs : List Bool) : evalBits b bs < 2 ^ b := by
  induction b with
  | zero => simp [evalBits]
  | succ b ih =>
    rw [evalBits, pow_succ]
    split_ifs <;> omega

/-- Bit `i` of `evalBits b bs` equals `bs.getD i false` when `i < b` and `false` otherwise. -/
theorem testBit_evalBits (b : ℕ) (bs : List Bool) (i : ℕ) :
    (evalBits b bs).testBit i = (decide (i < b) && bs.getD i false) := by
  induction b with
  | zero => simp [evalBits]
  | succ b ih =>
    rcases Nat.lt_trichotomy i b with h | rfl | h
    · rw [evalBits]
      cases bs.getD b false <;>
        simp [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih, h, Nat.lt_succ_of_lt h]
    · rw [evalBits]
      cases bs.getD i false <;> simp [Nat.add_comm, Nat.testBit_two_pow_add_eq, ih]
    · rw [Nat.testBit_lt_two_pow ((evalBits_lt (b + 1) bs).trans_le
        (Nat.pow_le_pow_right (by decide) h))]
      simp [show ¬ i < b + 1 by omega]

private theorem evalBits_eq_of_testBit {b k : ℕ} {bs : List Bool} (hk : k < 2 ^ b)
    (h : ∀ i < b, bs.getD i false = k.testBit i) : evalBits b bs = k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits]
  by_cases hi : i < b
  · simp only [hi, decide_true, Bool.true_and, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- `evalBits b (Nat.bits k) = k` whenever `k < 2 ^ b`. -/
theorem evalBits_bits (b k : ℕ) (hk : k < 2 ^ b) : evalBits b (Nat.bits k) = k :=
  evalBits_eq_of_testBit hk fun i _ => BinarySub.bits_getD k i

/-- Truncate or zero-pad a bit string on the right to exact length `bt`. -/
@[expose] def padBits (bt : ℕ) (bs : List Bool) : List Bool :=
  bs.take bt ++ List.replicate (bt - bs.length) false

/-- `padBits bt bs` always has length `bt`. -/
theorem length_padBits (bt : ℕ) (bs : List Bool) : (padBits bt bs).length = bt := by
  simp [padBits]
  omega

/-- Evaluating `bt` LSB bits of `padBits bt (Nat.bits t)` recovers `t` when `t < 2 ^ bt`. -/
theorem evalBits_padBits_bits (bt t : ℕ) (ht : t < 2 ^ bt) :
    evalBits bt (padBits bt (Nat.bits t)) = t := by
  refine evalBits_eq_of_testBit ht fun i hi => ?_
  rw [padBits, List.take_of_length_le ((Nat.size_eq_bits_len t) ▸ Nat.size_le.mpr ht)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with hlt
  · rw [← List.getD_eq_getElem?_getD, BinarySub.bits_getD]
  · rw [List.getElem?_replicate]
    split_ifs <;> simp [Nat.testBit_lt_two_pow ((Nat.lt_size_self t).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.size_eq_bits_len t) ▸ Nat.le_of_not_lt hlt)))]

/-- Polynomial-time computability of `padBits` with unary target length. -/
theorem padBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encProd encUnary encBits) encBits :=
  bitsAppend (bitsTakeWithInput (snd encUnary encBits) (fst encUnary encBits))
    ((bitsReplicate false).comp
      (unary_sub.comp ((fst encUnary encBits).prod ((length encBool).comp (snd encUnary encBits)))))

/-- Two bit-vectors of exact length `b` with equal `evalBits b` values are equal. -/
theorem evalBits_of_len_eq {b : ℕ} {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length = b) (h2 : bs₂.length = b) (heq : evalBits b bs₁ = evalBits b bs₂) :
    bs₁ = bs₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun i hi1 hi2 => ?_
  have ht := congrArg (fun n => n.testBit i) heq
  simpa [testBit_evalBits, show i < b by omega, List.getD_eq_getElem?_getD, hi1, hi2] using ht

/-- `evalBits n (lowBits n k) = k` whenever `k < 2 ^ n`. -/
theorem evalBits_lowBits (n k : ℕ) (hk : k < 2 ^ n) : evalBits n (lowBits n k) = k :=
  evalBits_eq_of_testBit hk fun i hi => by simp [lowBits, List.getD_eq_getElem?_getD, hi]

/-- Prepending bit `t` to `bs` shifts `evalBits b bs` up by one bit (`2 * evalBits b bs + t.toNat`).
-/
theorem evalBits_cons (b : ℕ) (t : Bool) (bs : List Bool) :
    evalBits (b + 1) (t :: bs) = 2 * evalBits b bs + t.toNat := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits, show 2 * evalBits b bs + t.toNat = 2 ^ 1 * evalBits b bs + t.toNat from rfl,
    Nat.testBit_two_pow_mul_add _ (by cases t <;> decide)]
  cases i with
  | zero => cases t <;> simp
  | succ i => simp [testBit_evalBits]

/-- Concatenating a length-`a` low bit-vector `u` with `v` evaluates to
`evalBits a u + 2 ^ a * evalBits b v`. -/
theorem evalBits_append {a : ℕ} (b : ℕ) {u : List Bool} (hu : u.length = a) (v : List Bool) :
    evalBits (a + b) (u ++ v) = evalBits a u + 2 ^ a * evalBits b v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits, Nat.add_comm (evalBits a u),
    Nat.testBit_two_pow_mul_add _ (evalBits_lt a u), testBit_evalBits, testBit_evalBits]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, hu]
  split_ifs with hlt
  · simp [hlt, show i < a + b by omega]
  · simp [show (i - a < b) ↔ i < a + b by omega]

/-- Single stable counting pass of LSB radix sort on bit position `i`. -/
@[expose] def radixPass {α : Type*} (i : ℕ) (L : List (List Bool × α)) :
    List (List Bool × α) :=
  L.filter (fun p => !p.1.getD i false) ++ L.filter (fun p => p.1.getD i false)

/-- One iterated step of LSB radix sort: advance bit index `q.1` and partition `q.2` on bit
`q.1`. -/
@[expose] def radixStep {α : Type*} (q : ℕ × List (List Bool × α)) :
    ℕ × List (List Bool × α) :=
  (q.1 + 1, radixPass q.1 q.2)

/-- Stable LSB radix sort on the first `b` key bits of `L : List (List Bool × α)`. -/
@[expose] def radixSortLSB {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    List (List Bool × α) :=
  (radixStep^[b] (0, L)).2

/-- Iterating `radixStep` `k` times advances the bit index by `k`. -/
theorem fst_iterate_radixStep {α : Type*} (i k : ℕ) (L : List (List Bool × α)) :
    (radixStep^[k] (i, L)).1 = i + k := by
  induction k generalizing i L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, radixStep, ih]
    omega

/-- Inductive step of `radixSortLSB`. -/
theorem radixSortLSB_succ {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    radixSortLSB (b + 1) L = radixPass b (radixSortLSB b L) := by
  rw [radixSortLSB, Function.iterate_succ_apply']
  simp only [radixStep, fst_iterate_radixStep, Nat.zero_add, radixSortLSB]

/-- Bucket-order specification of stable LSB radix sort over `b` bit positions. -/
theorem radixSortLSB_eq {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    radixSortLSB b L =
      (List.range (2 ^ b)).flatMap fun k => L.filter (fun p => evalBits b p.1 == k) := by
  induction b with
  | zero => simp [radixSortLSB, evalBits]
  | succ b ih =>
    rw [radixSortLSB_succ, ih, radixPass, pow_succ, Nat.mul_two, List.range_add,
      List.flatMap_append, List.flatMap_map]
    simp only [List.filter_flatMap, List.filter_filter]
    congr 1 <;> refine List.flatMap_congr fun k hk => List.filter_congr fun p _ => ?_
    · have := List.mem_range.1 hk
      rw [evalBits]
      cases p.1.getD b false <;> simp [show evalBits b p.1 + 2 ^ b ≠ k by omega]
    · have := List.mem_range.1 hk
      have := evalBits_lt b p.1
      rw [evalBits]
      cases p.1.getD b false <;>
        simp [Nat.add_comm (2 ^ b) k, show evalBits b p.1 ≠ k + 2 ^ b by omega]

/-- A single `radixPass` is a permutation of its input list. -/
theorem perm_radixPass {α : Type*} (i : ℕ) (L : List (List Bool × α)) :
    (radixPass i L).Perm L :=
  List.perm_append_comm.trans (List.filter_append_perm (fun p => p.1.getD i false) L)

/-- Iterating `radixStep` preserves the list up to permutation. -/
theorem perm_radixStep {α : Type*} (k i : ℕ) (L : List (List Bool × α)) :
    (radixStep^[k] (i, L)).2.Perm L := by
  induction k generalizing i L with
  | zero => exact List.Perm.refl L
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _ _).trans (perm_radixPass i L)

/-- `radixSortLSB b L` is a permutation of `L`. -/
theorem perm_radixSortLSB {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    (radixSortLSB b L).Perm L :=
  perm_radixStep b 0 L

/-- `radixPass` preserves list length. -/
theorem length_radixPass {α : Type*} (i : ℕ) (L : List (List Bool × α)) :
    (radixPass i L).length = L.length :=
  (perm_radixPass i L).length_eq

/-- Iterating `radixStep` preserves list length. -/
theorem length_radixStep {α : Type*} (k i : ℕ) (L : List (List Bool × α)) :
    (radixStep^[k] (i, L)).2.length = L.length :=
  (perm_radixStep k i L).length_eq

/-- `radixPass` preserves membership. -/
theorem mem_radixPass_iff {α : Type*} {i : ℕ} {L : List (List Bool × α)}
    {p : List Bool × α} : p ∈ radixPass i L ↔ p ∈ L :=
  (perm_radixPass i L).mem_iff

/-- Iterating `radixStep` preserves membership. -/
theorem mem_radixStep_iff {α : Type*} {k i : ℕ} {L : List (List Bool × α)}
    {p : List Bool × α} : p ∈ (radixStep^[k] (i, L)).2 ↔ p ∈ L :=
  (perm_radixStep k i L).mem_iff

/-- Interleaved even/odd bucket decomposition of `radixSortLSB b (L₁ ++ L₂)`: when every element
of `L₁` has even `b`-bit key `2 * k₁ p` and every element of `L₂` has odd `b`-bit key
`2 * k₂ p + 1`, sorting `L₁ ++ L₂` yields buckets `0, …, 2 ^ (b - 1) - 1`, each containing the
matching `L₁` elements followed by the matching `L₂` elements. -/
theorem radixSortLSB_interleaved_even_odd {α : Type*} (b : ℕ)
    (L₁ L₂ : List (List Bool × α)) (k₁ k₂ : List Bool × α → ℕ)
    (h₁ : ∀ p ∈ L₁, evalBits b p.1 = 2 * k₁ p)
    (h₂ : ∀ p ∈ L₂, evalBits b p.1 = 2 * k₂ p + 1) :
    radixSortLSB b (L₁ ++ L₂) =
      (List.range (2 ^ (b - 1))).flatMap fun i =>
        L₁.filter (fun p => k₁ p == i) ++ L₂.filter (fun p => k₂ p == i) := by
  cases b with
  | zero =>
    have hL₂ : L₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      have := h₂ p hp
      simp [evalBits] at this
    subst hL₂
    simpa [radixSortLSB] using (List.filter_eq_self.mpr fun p hp => by
      have := h₁ p hp
      rw [evalBits] at this
      simp [show k₁ p = 0 by omega]).symm
  | succ b =>
    have hrange : List.range (2 * 2 ^ b) =
        (List.range (2 ^ b)).flatMap fun i => [2 * i, 2 * i + 1] := by
      rw [Nat.mul_comm, ← List.flatMap_range_mul]
      exact List.flatMap_congr fun i _ => by simp [List.range_succ, Nat.mul_comm]
    have hpar {L : List (List Bool × α)} {k : List Bool × α → ℕ} {c : ℕ} (hc : c < 2)
        (hL : ∀ p ∈ L, evalBits (b + 1) p.1 = 2 * k p + c) (j : ℕ) :
        L.filter (fun p => evalBits (b + 1) p.1 == j) =
          if j % 2 = c then L.filter (fun p => k p == j / 2) else [] := by
      split_ifs with hm
      · exact List.filter_congr fun p hp => by grind [hL p hp]
      · exact List.filter_eq_nil_iff.mpr fun p hp => by grind [hL p hp]
    rw [radixSortLSB_eq, pow_succ', hrange, List.flatMap_assoc, Nat.add_sub_cancel]
    refine List.flatMap_congr fun i _ => ?_
    simp [hpar (by decide : 0 < 2) h₁, hpar (by decide : 1 < 2) h₂,
      show (2 * i) / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]

/-- Reassembling position-tagged answers via LSB radix sort: if `xs` is bucketed by `key : α → ℕ`
over `0, …, R - 1` (with `key x < R` for all `x ∈ xs`) and each bucket entry `(x, pos)` is mapped
to `(Nat.bits pos, val i)`, then LSB radix sorting on `b` bits (with `xs.length ≤ 2 ^ b`) and
taking `Prod.snd` recovers `xs.map (fun x => val (key x))`. -/
theorem radixSortLSB_reassemble_zipIdx {α β : Type*}
    (xs : List α) (key : α → ℕ) (val : ℕ → β) (R b : ℕ)
    (hR : ∀ x ∈ xs, key x < R) (hb : xs.length ≤ 2 ^ b) :
    (radixSortLSB b ((List.range R).flatMap fun i =>
      (xs.zipIdx.filter fun p => key p.1 == i).map fun p => (Nat.bits p.2, val i))).map Prod.snd =
    xs.map fun x => val (key x) := by
  let answered := (List.range R).flatMap fun i =>
    (xs.zipIdx.filter fun p => key p.1 == i).map fun p => (Nat.bits p.2, val i)
  have hinner (pos i : ℕ) : ((xs.zipIdx.filter fun p => key p.1 == i).map
      fun p => (Nat.bits p.2, val i)).filter (fun r => evalBits b r.1 == pos) =
      if hpos : pos < xs.length then
        if key (xs[pos]'hpos) = i then [(Nat.bits pos, val i)] else []
      else [] := by
    rw [List.filter_map, List.filter_comm,
      show xs.zipIdx.filter ((fun r : List Bool × β => evalBits b r.1 == pos) ∘
          fun p => (Nat.bits p.2, val i)) =
          if hpos : pos < xs.length then [(xs[pos]'hpos, pos)] else [] from
        (List.filter_congr fun p hp => by
          have hlt : p.2 < xs.length := by simpa using List.snd_lt_of_mem_zipIdx hp
          exact congrArg (· == pos) (evalBits_bits b p.2 (hlt.trans_le hb))).trans
          (List.zipIdx_filter_snd_beq xs pos)]
    split_ifs <;> simp_all
  have hfilt (pos : ℕ) : answered.filter (fun r => evalBits b r.1 == pos) =
      if hpos : pos < xs.length then [(Nat.bits pos, val (key (xs[pos]'hpos)))] else [] := by
    by_cases hpos : pos < xs.length
    · rw [dite_eq_left hpos, filter_flatMap_range_eq R _ _ (key (xs[pos]'hpos)) fun i _ hne => by
        rw [hinner, dite_eq_left hpos, ite_eq_right (Ne.symm hne)],
        ite_eq_left (hR _ (List.getElem_mem hpos)), hinner, dite_eq_left hpos, ite_eq_left rfl]
    · rw [dite_eq_right hpos, List.filter_flatMap]
      exact List.flatMap_eq_nil_iff.mpr fun _ _ => by rw [hinner, dite_eq_right hpos]
  change (radixSortLSB b answered).map Prod.snd = _
  rw [radixSortLSB_eq, flatMap_range_drop_tail hb _ fun pos hlo _ => by
      rw [hfilt, dite_eq_right (by omega)], List.map_flatMap,
    show List.range xs.length = (List.finRange xs.length).map Fin.val from
      List.ext_getElem (by simp) fun _ _ _ => by simp,
    List.flatMap_map,
    List.flatMap_congr (g := fun j : Fin xs.length => [val (key xs[j.val])]) fun j _ => by
      rw [hfilt j.val, dite_eq_left j.isLt, List.map_singleton],
    ← List.map_eq_flatMap]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp

/-- Grouping `radixSortLSB (b₁ + b₂) L` by the upper `b₂`-bit group index `< N ≤ 2 ^ b₂` and inner
`b₁`-bit value. -/
theorem radixSortLSB_range_split {α : Type*} (b₁ b₂ N : ℕ) (hN : N ≤ 2 ^ b₂)
    (L : List (List Bool × α)) (hhi : ∀ p ∈ L, evalBits (b₁ + b₂) p.1 / 2 ^ b₁ < N) :
    radixSortLSB (b₁ + b₂) L =
      (List.range N).flatMap fun g =>
        (List.range (2 ^ b₁)).flatMap fun v =>
          L.filter fun p => evalBits (b₁ + b₂) p.1 == g * 2 ^ b₁ + v := by
  rw [radixSortLSB_eq, pow_add, Nat.mul_comm (2 ^ b₁), ← List.flatMap_range_mul,
    List.flatMap_assoc]
  simp_rw [List.flatMap_map]
  refine flatMap_range_drop_tail hN _ fun g hg _ => List.flatMap_eq_nil_iff.mpr fun v hv =>
    List.filter_eq_nil_iff.mpr fun p hp => by
      simp only [beq_iff_eq]
      intro heq
      have hdiv := hhi p hp
      rw [heq, Nat.mul_add_div_of_lt g (List.mem_range.mp hv)] at hdiv
      omega

/-! ### 3. Mask enumeration (`allMasks` via `Cslib.BitString.lowBits`) -/

/-- One doubling step of mask enumeration: append `false` to every prefix, then `true`. -/
@[expose] def maskStep (M : List (List Bool)) : List (List Bool) :=
  M.map (· ++ [false]) ++ M.map (· ++ [true])

/-- All `2 ^ n` bit-vectors of length `n` in LSB-first order
`lowBits n 0, …, lowBits n (2 ^ n - 1)`. -/
@[expose] def allMasks (n : ℕ) : List (List Bool) :=
  maskStep^[n] [[]]

/-- Appending `false` to `lowBits n k` (for `k < 2 ^ n`) gives `lowBits (n + 1) k`. -/
theorem lowBits_add_two_pow_false {n k : ℕ} (hk : k < 2 ^ n) :
    lowBits (n + 1) k = lowBits n k ++ [false] := by
  simp only [lowBits, List.range_succ, List.map_append, List.map_singleton]
  exact congrArg (lowBits n k ++ ·) (congrArg List.singleton (Nat.testBit_lt_two_pow hk))

/-- Appending `true` to `lowBits n k` (for `k < 2 ^ n`) gives `lowBits (n + 1) (k + 2 ^ n)`. -/
theorem lowBits_add_two_pow_true {n k : ℕ} (hk : k < 2 ^ n) :
    lowBits (n + 1) (k + 2 ^ n) = lowBits n k ++ [true] := by
  simp only [lowBits, List.range_succ, List.map_append, List.map_singleton, Nat.add_comm k (2 ^ n)]
  congr 1
  · exact List.map_congr_left fun i hi => Nat.testBit_two_pow_add_gt (List.mem_range.mp hi) k
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]

/-- `allMasks n` equals `(List.range (2 ^ n)).map (lowBits n)`. -/
theorem allMasks_eq (n : ℕ) :
    allMasks n = (List.range (2 ^ n)).map (lowBits n) := by
  induction n with
  | zero => simp [allMasks, lowBits]
  | succ n ih =>
    rw [allMasks, Function.iterate_succ_apply', ← allMasks, ih, maskStep, pow_succ, Nat.mul_two,
      List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·)
      (List.map_congr_left fun _ hk => (lowBits_add_two_pow_false (List.mem_range.1 hk)).symm)
      (List.map_congr_left fun k hk => by
        simpa [Nat.add_comm] using (lowBits_add_two_pow_true (List.mem_range.1 hk)).symm)

/-- `allMasks n` has length `2 ^ n`. -/
theorem length_allMasks (n : ℕ) : (allMasks n).length = 2 ^ n := by
  rw [allMasks_eq, List.length_map, List.length_range]

/-! ### 4. Tagged histogram emission (`countEmitted`) and even/odd deinterleaving -/

/-- A constant transition `fun p => p.1` leaves `streamState` unchanged. -/
theorem streamState_const {α σ : Type*} (s : σ) (xs : List α) (j : ℕ) :
    streamState s (fun p : σ × α => p.1) xs j = s := by
  simp only [streamState, List.foldl_fixed]

/-- Streaming counter over a sorted tagged `(key, isSentinel)` list: increments `cnt` on `false`
data items and emits `cnt` (resetting to `0`) at each `true` bucket sentinel. -/
@[expose] def countEmitted : ℕ → List (List Bool × Bool) → List ℕ
  | _, [] => []
  | cnt, p :: rest => if p.2 then cnt :: countEmitted 0 rest else countEmitted (cnt + 1) rest

/-- Prepending `false`-tagged items adds their count to the running counter of `countEmitted`. -/
theorem countEmitted_append (c : ℕ) (l₁ l₂ : List (List Bool × Bool))
    (hl₁ : ∀ p ∈ l₁, p.2 = false) :
    countEmitted c (l₁ ++ l₂) = countEmitted (c + l₁.length) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, countEmitted, hl₁ a (List.mem_cons_self ..), Bool.false_eq_true,
      ↓reduceIte, List.length_cons, ih (c + 1) fun p hp => hl₁ p (List.mem_cons_of_mem _ hp)]
    congr 1
    omega

/-- Running `countEmitted 0` on concatenated buckets each terminated by a single `true` sentinel
emits the number of `false` items in each bucket. -/
theorem countEmitted_flatMap_eq (buckets : List (List (List Bool × Bool)))
    (hb : ∀ l ∈ buckets, ∃ l₀ : List (List Bool × Bool), ∃ m : List Bool,
      (∀ p ∈ l₀, p.2 = false) ∧ l = l₀ ++ [(m, true)]) :
    countEmitted 0 (buckets.flatMap id) =
      buckets.map (fun l => (l.filter (fun p => !p.2)).length) := by
  induction buckets with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨l₀, m, hl₀, rfl⟩ := hb l (List.mem_cons_self ..)
    rw [List.flatMap_cons, id_eq, List.append_assoc, countEmitted_append 0 l₀ _ hl₀,
      Nat.zero_add, List.singleton_append, countEmitted, ite_eq_left rfl,
      ih fun l' hl' => hb l' (List.mem_cons_of_mem _ hl'), List.map_cons]
    congr 1
    rw [List.filter_append, List.filter_eq_self.2 fun p hp => by simp [hl₀ p hp]]
    simp

/-- Counting tagged `false` hits into a length-`2 ^ b` histogram via `radixSortLSB` with one `true`
sentinel per `b`-bit mask. -/
theorem countEmitted_radixSortLSB_hits (b : ℕ) (hits : List (List Bool × Bool))
    (hfalse : ∀ q ∈ hits, q.2 = false) :
    countEmitted 0 (radixSortLSB b (hits ++ (allMasks b).map (·, true))) =
      (List.range (2 ^ b)).map fun k => (hits.filter fun q => evalBits b q.1 == k).length := by
  have hsent {k : ℕ} (hk : k < 2 ^ b) :
      ((allMasks b).map (·, true)).filter (fun q => evalBits b q.1 == k) =
        [(lowBits b k, true)] := by
    rw [allMasks_eq, List.map_map, List.filter_map]
    simp [Function.comp_def, list_range_filter_unique hk (fun i => evalBits b (lowBits b i) == k)
      (by simp [evalBits_lowBits b k hk])
      (fun i hi hne => by simp [evalBits_lowBits b i hi, hne])]
  rw [radixSortLSB_eq]
  have hce := countEmitted_flatMap_eq ((List.range (2 ^ b)).map fun k =>
      (hits ++ (allMasks b).map (·, true)).filter fun q => evalBits b q.1 == k) fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact ⟨hits.filter (fun q => evalBits b q.1 == k), lowBits b k,
      fun q hq => hfalse q (List.mem_filter.mp hq).1,
      by rw [List.filter_append, hsent (List.mem_range.mp hk)]⟩
  rw [List.flatMap_map, List.map_map] at hce
  refine hce.trans (List.map_congr_left fun k hk => ?_)
  simp only [Function.comp_apply, List.filter_append, hsent (List.mem_range.mp hk),
    List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
    List.append_nil, List.filter_filter]
  exact congrArg List.length (List.filter_congr fun q hq => by simp [hfalse q hq])

/-- `countEmitted` as a `streamEmit` pass. -/
theorem countEmitted_streamEmit (c : ℕ) (L : List (List Bool × Bool)) :
    encList encNat (countEmitted c L) =
      streamEmit (fun (cnt, (_, isSent)) => if isSent then 0 else cnt + 1)
        (fun (cnt, (_, isSent)) => encList encNat (if isSent then [cnt] else [])) c L := by
  induction L generalizing c with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨bs, isSent⟩
    rw [countEmitted, streamEmit]
    cases isSent <;> simp only [Bool.false_eq_true, ↓reduceIte, encList_cons, encList_nil,
      List.nil_append, List.append_nil, ih]

/-- Intermediate counter state of `countEmitted` never exceeds `c + L.length`. -/
theorem streamState_count_le (c : ℕ) (L : List (List Bool × Bool)) (j : ℕ) :
    streamState c (fun (cnt, (_, isSent)) => if isSent then 0 else cnt + 1) L j ≤
      c + L.length := by
  have htake : ∀ (xs : List (List Bool × Bool)) (s : ℕ),
      xs.foldl (fun st p => if p.2 then 0 else st + 1) s ≤ s + xs.length := by
    intro xs s
    induction xs generalizing s with
    | nil => simp
    | cons a t ih =>
      cases h : a.2 <;> simp only [List.foldl_cons, List.length_cons, h, Bool.false_eq_true,
        ↓reduceIte]
      · exact (ih (s + 1)).trans (by omega)
      · exact (ih 0).trans (by omega)
  exact (htake (L.take j) c).trans (Nat.add_le_add_left (List.take_sublist j L).length_le c)

/-- Output length and entry upper bounds for `countEmitted c L`. -/
theorem countEmitted_bounds (c : ℕ) (L : List (List Bool × Bool)) :
    (countEmitted c L).length ≤ L.length ∧ ∀ v ∈ countEmitted c L, v ≤ c + L.length := by
  induction L generalizing c with
  | nil => simp [countEmitted]
  | cons p t ih =>
    cases hb : p.2
    · obtain ⟨h1, h2⟩ := ih (c + 1)
      simp only [countEmitted, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact ⟨by omega, fun v hv => (h2 v hv).trans (by omega)⟩
    · obtain ⟨h1, h2⟩ := ih 0
      simp only [countEmitted, hb, ↓reduceIte, List.length_cons]
      exact ⟨by omega, fun v hv => (List.mem_cons.mp hv).elim (fun _ => by omega)
        fun ht => (h2 v ht).trans (by omega)⟩

/-- Odd-indexed entries `[L[1], L[3], …]` of a list of naturals. -/
@[expose] def odds : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: odds rest

/-- Two-step structural induction on `List ℕ`. -/
theorem list_two_step_ind {P : List ℕ → Prop} (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y rest, P rest → P (x :: y :: rest)) (L : List ℕ) : P L := by
  match L with
  | [] => exact h0
  | [x] => exact h1 x
  | x :: y :: rest => exact h2 x y rest (list_two_step_ind h0 h1 h2 rest)

/-- `odds L` equals `streamEvens` applied to the tail of `L`. -/
theorem odds_eq_tail_evens (L : List ℕ) :
    odds L = match L with | [] => [] | _ :: rest => streamEvens rest := by
  induction L using list_two_step_ind with
  | h0 => rfl
  | h1 _ => rfl
  | h2 x y rest ih =>
    cases rest with
    | nil => rfl
    | cons z zs => simpa only [odds, streamEvens] using congrArg (y :: ·) ih

private theorem length_streamEvens (L : List ℕ) : (streamEvens L).length = (L.length + 1) / 2 := by
  induction L using list_two_step_ind with
  | h0 => rfl
  | h1 _ => simp [streamEvens]
  | h2 _ _ _ ih =>
    simp only [streamEvens, List.length_cons, ih]
    omega

/-- `streamEvens L` has length `m` when `L.length = 2 * m`. -/
theorem length_evens_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (streamEvens L).length = m := by
  rw [length_streamEvens, h]
  omega

/-- `odds L` has length `m` when `L.length = 2 * m`. -/
theorem length_odds_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (odds L).length = m := by
  cases L with
  | nil => simp [odds, show m = 0 by simpa using h.symm]
  | cons _ rest =>
    rw [odds_eq_tail_evens, length_streamEvens]
    simp only [List.length_cons] at h
    omega

/-- Indexing into `streamEvens L` reads index `2 * k` of `L`. -/
theorem getElem_evens {L : List ℕ} (k : ℕ) (hk : k < (streamEvens L).length) :
    ∃ h : 2 * k < L.length, (streamEvens L)[k] = L[2 * k]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 => simp [streamEvens] at hk
  | h1 x =>
    cases k with
    | zero => simp [streamEvens]
    | succ _ => simp [streamEvens] at hk
  | h2 x y rest ih =>
    cases k with
    | zero => simp [streamEvens]
    | succ k =>
      obtain ⟨hl, he⟩ := ih k (by simpa [streamEvens] using hk)
      exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ hl), by simpa [streamEvens, Nat.mul_add] using he⟩

/-- Indexing into `odds L` reads index `2 * k + 1` of `L`. -/
theorem getElem_odds {L : List ℕ} (k : ℕ) (hk : k < (odds L).length) :
    ∃ h : 2 * k + 1 < L.length, (odds L)[k] = L[2 * k + 1]'h := by
  cases L with
  | nil => simp [odds] at hk
  | cons x rest =>
    obtain ⟨hl, he⟩ := getElem_evens k (by simpa [odds_eq_tail_evens] using hk)
    exact ⟨Nat.succ_lt_succ hl, by simp only [odds_eq_tail_evens, he, List.getElem_cons_succ]⟩

/-- `streamEvens` (for `b = true`) and `odds` (for `b = false`) as a single alternating
`streamEmit`. -/
theorem evens_streamEmit (b : Bool) (L : List ℕ) :
    encList encNat (if b then streamEvens L else odds L) =
      streamEmit (fun q : Bool × ℕ => !q.1)
        (fun q => encList encNat (if q.1 then [q.2] else [])) b L := by
  induction L using list_two_step_ind generalizing b with
  | h0 => cases b <;> rfl
  | h1 x => cases b <;> simp [streamEvens, odds, streamEmit]
  | h2 x y rest ih =>
    have h := ih b
    cases b <;> simpa [streamEmit, streamEvens, odds] using h

end Turing.MultiTapeTM
