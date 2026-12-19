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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen

/-!
# Shared Streaming List Passes, LSB Radix Sort, Mask Enumeration, and Even/Odd Deinterleaving

This module packages reusable native `MultiTapeTM` (`ComputableInOWithOutput`) list-processing
primitives
shared by exponential-savings circuit evaluation and batched list algorithms (including
`BigO.StreamBatch` and `SymAnd.Evaluate`):

* **Bit-vector keys & stable LSB radix sort** (`evalBits`, `radixPass`, `radixStep`,
  `radixSortLSB`, `radixSortLSB_eq`, `perm_radixSortLSB`, `radixSortLSB_interleaved_even_odd`,
  `radixSortLSB_reassemble_zipIdx`, `computableInO_radixPass`, `computableInO_radixSortLSB`):
  stable least-significant-bit-first radix sort on `(List Bool × α)` over `b` bit positions in
  `O(b · N · poly(M))` time and `O(N · M + poly(M))` space, together with its even/odd
  interleaving and `zipIdx`-reassembly laws.
* **Streaming flatMap combinators** (`computableInO_streamFlatMapWith`,
  `computableInO_pair_const_id`): clean `ComputableInOWithOutput` wrappers over `StreamPasses`.
* **Polynomial-box envelope calculus** (`linearPolyBox`, `computableInO_prod_box`,
  `computableInO_append_box`, `computableInO_comp_polyBox`, `computableInO_streamMap_box`,
  `computableInO_radixSortLSB_box`): composable `base + (len + 1) * (width + 1) ^ d` bounds for
  multi-stage streaming and radix-sort pipelines.
* **Mask enumeration** (`maskStep`, `allMasks`, `allMasks_eq`, `computableInO_allMasks`):
  enumerates all `2 ^ n` bit-vectors of length `n` (`Cslib.BitString.lowBits n k`) in
  `O(2 ^ n · poly(n))` time and space.
* **Tagged histogram counting & even/odd deinterleaving** (`countEmitted`, `odds`,
  `list_two_step_ind`, `evens_streamEmit`): streaming multiplicity counting on sorted tagged keys
  and even/odd stride-2 lemmas over `streamEvens` and `odds` for Yates / cyclic-rotation
  butterflies.
* **Batched index/key gather** (`gatherByKey`, `gatherByKey_eq`, `length_gatherByKey`,
  `mem_gatherByKey`, `computableInO_gatherByKey`, `gatherByIndex`, `gatherByIndex_eq`,
  `length_gatherByIndex`, `mem_gatherByIndex`, `computableInO_gatherByIndex`): quasi-linear batched
  lookup via tag-sorted `radixSortLSB` (`2 * idx` for data, `2 * idx + 1` for queries) and
  streaming scan, with unconditional length, membership, and empty-input interface laws.

## Main definitions

* `Turing.MultiTapeTM.evalBits`: little-endian `b`-bit integer value of a `List Bool`.
* `Turing.MultiTapeTM.radixPass`, `.radixStep`, `.radixSortLSB`: stable LSB radix sort.
* `Turing.MultiTapeTM.maskStep`, `.allMasks`: doubling enumeration of `{0, 1} ^ n`.
* `Turing.MultiTapeTM.countEmitted`: streaming count emission on sorted `(key, sentinel)` streams.
* `Turing.MultiTapeTM.odds`: odd-indexed subsequence of `List ℕ` (companion to `streamEvens`).
* `Turing.MultiTapeTM.linearPolyBox`: linear-times-polynomial complexity envelope.
* `Turing.MultiTapeTM.gatherByKey`, `.gatherByIndex`: batched lookup via tagged LSB radix sort.

## Main results

* `Turing.MultiTapeTM.radixSortLSB_eq`, `.perm_radixSortLSB`,
  `.radixSortLSB_interleaved_even_odd`, `.radixSortLSB_reassemble_zipIdx`: bucket-order,
  permutation, even/odd interleaving, and `zipIdx`-reassembly laws for `radixSortLSB`.
* `Turing.MultiTapeTM.computableInO_streamFlatMapWith`: streaming parameterized `flatMap` bound.
* `Turing.MultiTapeTM.computableInO_radixPass`, `.computableInO_radixSortLSB`: native
  `MultiTapeTM` LSB radix-sort complexity bounds.
* `Turing.MultiTapeTM.allMasks_eq`, `.computableInO_allMasks`: correctness and `O(2 ^ n · poly(n))`
  enumeration of all `n`-bit masks.
* `Turing.MultiTapeTM.gatherByKey_eq`, `.gatherByIndex_eq`, `.computableInO_gatherByKey`,
  `.computableInO_gatherByIndex`: correctness and quasi-linear native `MultiTapeTM` complexity of
  batched gather.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.BitString Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Small arithmetic, list, and encoding helpers -/

/-- Filtering `List.range N` by a predicate true only at `k < N` returns `[k]`. -/
theorem list_range_filter_unique {N k : ℕ} (hk : k < N) (p : ℕ → Bool)
    (ht : p k = true) (hf : ∀ j < N, j ≠ k → p j = false) :
    (List.range N).filter p = [k] := by
  have hcongr : (List.range N).filter p = (List.range N).filter (· == k) :=
    List.filter_congr fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp [ht]
      · simp [hf j (List.mem_range.mp hj) hjk, hjk]
  rw [hcongr, List.filter_beq, List.count_range, ite_eq_left hk]
  rfl

/-- Truncate a `List.range M` `flatMap` to `N ≤ M` when every tail block `i ∈ [N, M)` is empty. -/
theorem flatMap_range_drop_tail {α : Type*} {N M : ℕ} (hNM : N ≤ M) (f : ℕ → List α)
    (htail : ∀ i, N ≤ i → i < M → f i = []) :
    (List.range M).flatMap f = (List.range N).flatMap f := by
  conv_lhs => rw [show M = N + (M - N) by omega, List.range_add, List.flatMap_append]
  have hnil : ((List.range (M - N)).map (N + ·)).flatMap f = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hi
    exact htail (N + d) (Nat.le_add_right _ _) (by have := List.mem_range.mp hd; omega)
  rw [hnil, List.append_nil]

/-- If `L.map key` is a permutation of `List.range M`, filtering `L` by `key x == k` for `k < M`
returns a singleton `[a]` with `a ∈ L` and `key a = k`. -/
theorem perm_filter_eq_singleton {α : Type*} {L : List α} {key : α → ℕ} {M : ℕ}
    (hperm : (L.map key).Perm (List.range M)) {k : ℕ} (hk : k < M) :
    ∃ a ∈ L, L.filter (fun x => key x == k) = [a] ∧ key a = k := by
  have hlen : (L.filter (fun x => key x == k)).length = 1 := by
    have hmap : (L.filter (fun x => key x == k)).map key = (L.map key).filter (· == k) := by
      rw [List.filter_map]; rfl
    rw [← List.length_map (f := key), hmap, (hperm.filter (· == k)).length_eq,
      list_range_filter_unique hk (· == k) (by simp) (fun j _ hj => by simp [hj])]
    rfl
  rcases hfilt : L.filter (fun x => key x == k) with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [hfilt] at hlen
  · have hmem := List.mem_filter.mp (hfilt ▸ List.mem_singleton_self a)
    exact ⟨a, hmem.1, rfl, by simpa only [beq_iff_eq] using hmem.2⟩
  · simp [hfilt] at hlen

/-- Elements of `(List.range R).flatMap f` are sorted non-decreasingly by `key` when every block
`f v` consists solely of elements with `key = v`. -/
theorem flatMap_range_key_mono {α : Type*} (R : ℕ) (f : ℕ → List α) (key : α → ℕ)
    (hf : ∀ v < R, ∀ a ∈ f v, key a = v) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < ((List.range R).flatMap f).length),
      key (((List.range R).flatMap f)[i]'(lt_of_le_of_lt hij hj)) ≤
        key (((List.range R).flatMap f)[j]'hj) := by
  induction R with
  | zero => intro _ _ _ hj; simp at hj
  | succ R ih =>
    intro i j hij hj
    set L₁ := (List.range R).flatMap f
    have hsplit : (List.range (R + 1)).flatMap f = L₁ ++ f R := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hj' : j < (L₁ ++ f R).length := hsplit ▸ hj
    rw [List.getElem_of_eq hsplit (lt_of_le_of_lt hij hj), List.getElem_of_eq hsplit hj]
    by_cases hjL : j < L₁.length
    · rw [List.getElem_append_left (lt_of_le_of_lt hij hjL), List.getElem_append_left hjL]
      exact ih (fun v hv => hf v (Nat.lt_succ_of_lt hv)) hij hjL
    · rw [List.getElem_append_right (Nat.le_of_not_lt hjL)]
      have hkj : key ((f R)[j - L₁.length]'(by rw [List.length_append] at hj'; omega)) = R :=
        hf R (Nat.lt_succ_self R) _ (List.getElem_mem _)
      rw [hkj]
      by_cases hiL : i < L₁.length
      · rw [List.getElem_append_left hiL]
        obtain ⟨v, hv, ha⟩ := List.mem_flatMap.mp (List.getElem_mem hiL)
        have hv' := List.mem_range.mp hv
        rw [hf v (Nat.lt_succ_of_lt hv') _ ha]
        exact hv'.le
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiL)]
        exact (hf R (Nat.lt_succ_self R) _ (List.getElem_mem _)).le

/-- Mapping a pair-indexed function `f (idx / B) (idx % B)` over `List.range (A * B)` equals a
nested `flatMap`/`map` over `List.range A` and `List.range B`. -/
theorem map_range_mul_eq_flatMap {α : Type*} (A B : ℕ) (f : ℕ → ℕ → α) :
    (List.range (A * B)).map (fun idx => f (idx / B) (idx % B)) =
      (List.range A).flatMap fun i => (List.range B).map (f i) := by
  rw [← List.flatMap_range_mul, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  simp only [Function.comp_apply, Nat.mul_add_div_of_lt i hj', Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hj']

/-- Filtering `(List.range N).flatMap f` by `p` collapses to `(f k).filter p` (or `[]` if `N ≤ k`)
when every other block `i ≠ k` has no `p`-matching elements. -/
theorem filter_flatMap_range_eq {α : Type*} (N : ℕ) (f : ℕ → List α) (p : α → Bool)
    (k : ℕ) (hother : ∀ i < N, i ≠ k → (f i).filter p = []) :
    ((List.range N).flatMap f).filter p = if k < N then (f k).filter p else [] := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
      ih fun i hi => hother i (Nat.lt_succ_of_lt hi)]
    by_cases hk : k < N
    · simp only [hk, Nat.lt_succ_of_lt hk, ↓reduceIte, hother N (Nat.lt_succ_self N) (by omega),
        List.append_nil]
    · by_cases heq : k = N
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, List.nil_append]
      · simp only [hk, show ¬ k < N + 1 by omega, ↓reduceIte,
          hother N (Nat.lt_succ_self N) (by omega), List.nil_append]

/-- Every Boolean encoding has length at most `2`. -/
theorem encBool_length_le_two (b : Bool) : (encBool b).length ≤ 2 := by
  cases b <;> enc_len

/-- Shifting a base by `k ≥ 1` before raising to power `d ≤ D` costs at most `k ^ d`. -/
theorem pow_shift_le {x k d D : ℕ} (hk : 1 ≤ k) (hd : d ≤ D) :
    (x + k) ^ d ≤ k ^ d * (x + 1) ^ D := by
  calc (x + k) ^ d ≤ (k * (x + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = k ^ d * (x + 1) ^ d := Nat.mul_pow _ _ _
    _ ≤ k ^ d * (x + 1) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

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
    rw [evalBits]
    cases hbit : bs.getD b false
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hi : i < b
      · simp [hi, show i < b + 1 by omega]
      · rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 hi) with rfl | hgt
        · simp only [decide_eq_true (Nat.lt_succ_self b), Bool.true_and]
          simpa [List.getD_eq_getElem?_getD] using hbit
        · simp [show ¬ i < b by omega, show ¬ i < b + 1 by omega]
    · simp only [↓reduceIte]
      rcases lt_trichotomy i b with hlt | rfl | hgt
      · have hmod : 2 ^ b = 2 ^ i * 2 ^ (b - i) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
        have heven : (2 ^ (b - i)) % 2 = 0 := by
          rw [← Nat.sub_add_cancel (by omega : 0 < b - i), pow_succ]; omega
        rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
        rw [hmod, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mod, heven,
          Nat.add_zero, Nat.mod_mod]
        simp only [decide_eq_true (by omega : i < b + 1), Bool.true_and]
        simpa [hlt] using ih
      · have hdiv : (evalBits i bs + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (evalBits_lt i bs)]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        simpa [List.getD_eq_getElem?_getD] using hbit.symm
      · have hlt' : evalBits b bs + 2 ^ b < 2 ^ i := by
          have := evalBits_lt b bs
          calc evalBits b bs + 2 ^ b < 2 ^ (b + 1) := by rw [pow_succ]; omega
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
        rw [Nat.testBit_lt_two_pow hlt']
        simp [show ¬ i < b + 1 by omega]

/-- `evalBits b (Nat.bits k) = k` whenever `k < 2 ^ b`. -/
theorem evalBits_bits (b k : ℕ) (hk : k < 2 ^ b) : evalBits b (Nat.bits k) = k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits, BinarySub.bits_getD]
  by_cases hi : i < b
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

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
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits, padBits,
    List.take_of_length_le ((Nat.size_eq_bits_len t) ▸ Nat.size_le.mpr ht)]
  by_cases hi : i < bt
  · simp only [hi, decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs with hlt
    · rw [← List.getD_eq_getElem?_getD, BinarySub.bits_getD]
    · have hge : t.size ≤ i := (Nat.size_eq_bits_len t) ▸ Nat.le_of_not_lt hlt
      have hfalse : t.testBit i = false :=
        Nat.testBit_lt_two_pow
          ((Nat.lt_size_self t).trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [List.getElem?_replicate]
      split_ifs <;> simp [hfalse]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Polynomial-time computability of `padBits` with unary target length. -/
theorem padBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encProd encUnary encBits) encBits := by
  open ComputableInPolyTime in
  have hbt := fst encUnary encBits
  have hbs := snd encUnary encBits
  exact bitsAppend (bitsTakeWithInput hbs hbt)
    ((bitsReplicate false).comp (unary_sub.comp (hbt.prod ((length encBool).comp hbs))))

/-- Two bit-vectors of exact length `b` with equal `evalBits b` values are equal. -/
theorem evalBits_of_len_eq {b : ℕ} {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length = b) (h2 : bs₂.length = b) (heq : evalBits b bs₁ = evalBits b bs₂) :
    bs₁ = bs₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun i hi1 hi2 => ?_
  have ht := congrArg (fun n => n.testBit i) heq
  simp only [testBit_evalBits, show i < b by omega, decide_true, Bool.true_and,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at ht
  exact ht

/-- `evalBits n (lowBits n k) = k` whenever `k < 2 ^ n`. -/
theorem evalBits_lowBits (n k : ℕ) (hk : k < 2 ^ n) : evalBits n (lowBits n k) = k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits]
  by_cases hi : i < n
  · simp [hi, lowBits, List.getD_eq_getElem?_getD]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Prepending bit `t` to `bs` shifts `evalBits b bs` up by one bit (`2 * evalBits b bs + t.toNat`).
-/
theorem evalBits_cons (b : ℕ) (t : Bool) (bs : List Bool) :
    evalBits (b + 1) (t :: bs) = 2 * evalBits b bs + t.toNat := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits]
  cases i with
  | zero =>
    simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, List.getD_cons_zero, Nat.testBit_zero]
    cases t <;> simp
  | succ i =>
    have hdiv : (2 * evalBits b bs + t.toNat).testBit (i + 1) = (evalBits b bs).testBit i := by
      rw [← Nat.testBit_div_two]
      congr 1
      cases t <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [hdiv, testBit_evalBits]
    simp only [Nat.succ_lt_succ_iff, List.getD_cons_succ]

/-- Concatenating a length-`a` low bit-vector `u` with `v` evaluates to
`evalBits a u + 2 ^ a * evalBits b v`. -/
theorem evalBits_append {a : ℕ} (b : ℕ) {u : List Bool} (hu : u.length = a) (v : List Bool) :
    evalBits (a + b) (u ++ v) = evalBits a u + 2 ^ a * evalBits b v := by
  induction a generalizing u with
  | zero =>
    cases u with
    | nil => simp [evalBits]
    | cons _ _ => simp at hu
  | succ a ih =>
    cases u with
    | nil => simp at hu
    | cons t us =>
      have hus : us.length = a := by simpa using hu
      rw [List.cons_append, show a + 1 + b = (a + b) + 1 by omega, evalBits_cons,
        evalBits_cons, ih hus, pow_succ']
      ring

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
  | succ k ih => rw [Function.iterate_succ_apply, radixStep, ih]; omega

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
    · have hk_lt : k < 2 ^ b := List.mem_range.1 hk
      rw [evalBits]
      cases hbit : p.1.getD b false
      · simp
      · have hne : evalBits b p.1 + 2 ^ b ≠ k := by omega
        simp [hne]
    · have hk_lt : k < 2 ^ b := List.mem_range.1 hk
      rw [evalBits]
      cases hbit : p.1.getD b false
      · have hne : evalBits b p.1 ≠ 2 ^ b + k := by have := evalBits_lt b p.1; omega
        simp [hne]
      · simp [Nat.add_comm (2 ^ b) k]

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
    rw [Function.iterate_succ_apply, radixStep]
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

private theorem range_two_mul_eq_flatMap (N : ℕ) :
    List.range (2 * N) = (List.range N).flatMap fun i => [2 * i, 2 * i + 1] := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rfl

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
      have := h₂ p hp; simp [evalBits] at this
    subst hL₂
    simp only [radixSortLSB, Function.iterate_zero, id_eq, List.append_nil, Nat.zero_sub, pow_zero,
      List.range_one, List.flatMap_singleton, List.filter_nil]
    symm
    exact List.filter_eq_self.mpr fun p hp => by
      have := h₁ p hp; simp only [evalBits] at this; simp [show k₁ p = 0 by omega]
  | succ b =>
    rw [radixSortLSB_eq, pow_succ', range_two_mul_eq_flatMap, List.flatMap_assoc,
      Nat.add_sub_cancel]
    refine List.flatMap_congr fun i _ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    have h1_even : L₁.filter (fun p => evalBits (b + 1) p.1 == 2 * i) =
        L₁.filter (fun p => k₁ p == i) :=
      List.filter_congr fun p hp => by
        rw [h₁ p hp, Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    have h1_odd : L₁.filter (fun p => evalBits (b + 1) p.1 == 2 * i + 1) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by
        rw [h₁ p hp]; simp only [beq_iff_eq]; omega
    have h2_even : L₂.filter (fun p => evalBits (b + 1) p.1 == 2 * i) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by
        rw [h₂ p hp]; simp only [beq_iff_eq]; omega
    have h2_odd : L₂.filter (fun p => evalBits (b + 1) p.1 == 2 * i + 1) =
        L₂.filter (fun p => k₂ p == i) :=
      List.filter_congr fun p hp => by
        rw [h₂ p hp, Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    rw [h1_even, h1_odd, h2_even, h2_odd, List.append_nil, List.nil_append]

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
  have hfilt : ∀ pos, answered.filter (fun r => evalBits b r.1 == pos) =
      if hpos : pos < xs.length then [(Nat.bits pos, val (key (xs[pos]'hpos)))] else [] := by
    intro pos
    dsimp only [answered]
    rw [List.filter_flatMap]
    have hinner : ∀ i, ((xs.zipIdx.filter fun p => key p.1 == i).map
        fun p => (Nat.bits p.2, val i)).filter (fun r => evalBits b r.1 == pos) =
        if hpos : pos < xs.length then
          if key (xs[pos]'hpos) = i then [(Nat.bits pos, val i)] else []
        else [] := by
      intro i
      rw [List.filter_map, List.filter_comm]
      have hzip : xs.zipIdx.filter (fun p => evalBits b (Nat.bits p.2) == pos) =
          if hpos : pos < xs.length then [(xs[pos]'hpos, pos)] else [] := by
        rw [← List.zipIdx_filter_snd_beq]
        refine List.filter_congr fun p hp => ?_
        have hlt : p.2 < xs.length := by simpa using List.snd_lt_of_mem_zipIdx hp
        rw [evalBits_bits b p.2 (hlt.trans_le hb)]
      change ((xs.zipIdx.filter fun p => evalBits b (Nat.bits p.2) == pos).filter
        fun p => key p.1 == i).map (fun p => (Nat.bits p.2, val i)) = _
      rw [hzip]
      by_cases hpos : pos < xs.length
      · simp only [hpos, ↓reduceDIte, List.filter_cons, List.filter_nil, beq_iff_eq]
        split_ifs <;> simp
      · simp [hpos]
    simp_rw [hinner]
    by_cases hpos : pos < xs.length
    · simp only [hpos, ↓reduceDIte]
      rw [List.flatMap_eq_if_mem_of_eq_nil List.nodup_range _ (key (xs[pos]'hpos))
          (fun i _ hne => ite_eq_right (Ne.symm hne)),
        ite_eq_left (List.mem_range.mpr (hR _ (List.getElem_mem hpos))), ite_eq_left rfl]
    · simp only [hpos, ↓reduceDIte]
      exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  change (radixSortLSB b answered).map Prod.snd = _
  rw [radixSortLSB_eq]
  have hsplit : List.range (2 ^ b) =
      List.range xs.length ++ (List.range (2 ^ b - xs.length)).map (xs.length + ·) := by
    conv_lhs => rw [show 2 ^ b = xs.length + (2 ^ b - xs.length) by omega, List.range_add]
  rw [hsplit, List.flatMap_append]
  have htail : ((List.range (2 ^ b - xs.length)).map (xs.length + ·)).flatMap
      (fun pos => answered.filter fun r => evalBits b r.1 == pos) = [] :=
    List.flatMap_eq_nil_iff.mpr fun pos hpos => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hpos
      rw [hfilt, dite_eq_right (by omega)]
  rw [htail, List.append_nil, List.map_flatMap]
  have hhead : (List.range xs.length).flatMap (fun pos =>
      (answered.filter fun r => evalBits b r.1 == pos).map Prod.snd) =
      (List.finRange xs.length).map fun j => val (key xs[j.val]) := by
    have hfr : List.range xs.length = (List.finRange xs.length).map Fin.val :=
      List.ext_getElem (by simp) fun j _ _ => by simp
    rw [hfr, List.flatMap_map, List.map_eq_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [hfilt j.val, dite_eq_left j.isLt, List.map_singleton]
  rw [hhead]
  exact List.ext_getElem (by simp) fun j _ _ => by simp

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
  refine flatMap_range_drop_tail hN _ fun g hg _ => ?_
  rw [List.flatMap_eq_nil_iff]
  intro v hv
  have hv' := List.mem_range.mp hv
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [beq_iff_eq]
  intro heq
  have hdiv := hhi p hp
  rw [heq, Nat.mul_add_div_of_lt g hv'] at hdiv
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
  congr 1
  exact congrArg List.singleton (Nat.testBit_lt_two_pow hk)

/-- Appending `true` to `lowBits n k` (for `k < 2 ^ n`) gives `lowBits (n + 1) (k + 2 ^ n)`. -/
theorem lowBits_add_two_pow_true {n k : ℕ} (hk : k < 2 ^ n) :
    lowBits (n + 1) (k + 2 ^ n) = lowBits n k ++ [true] := by
  simp only [lowBits, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hin : i < n := List.mem_range.1 hi
    have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin.le]
    have hpos : 0 < n - i := by omega
    have heven : (2 ^ (n - i)) % 2 = 0 := by rw [← Nat.sub_add_cancel hpos, pow_succ]; omega
    simp [Nat.testBit_eq_decide_div_mod_eq, hpow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mod, heven]
  · have hdiv : (k + 2 ^ n) / 2 ^ n = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hk]
    simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]

/-- `allMasks n` equals `(List.range (2 ^ n)).map (lowBits n)`. -/
theorem allMasks_eq (n : ℕ) :
    allMasks n = (List.range (2 ^ n)).map (lowBits n) := by
  induction n with
  | zero => simp [allMasks, lowBits]
  | succ n ih =>
    rw [allMasks, Function.iterate_succ_apply', ← allMasks, ih, maskStep, pow_succ, Nat.mul_two,
      List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      exact (lowBits_add_two_pow_false (List.mem_range.1 hk)).symm
    · refine List.map_congr_left fun k hk => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.add_comm (2 ^ n) k]
      exact (lowBits_add_two_pow_true (List.mem_range.1 hk)).symm

/-- `allMasks n` has length `2 ^ n`. -/
theorem length_allMasks (n : ℕ) : (allMasks n).length = 2 ^ n := by
  rw [allMasks_eq, List.length_map, List.length_range]

/-! ### 4. Tagged histogram emission (`countEmitted`) and even/odd deinterleaving -/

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
    have ha : a.2 = false := hl₁ a (List.mem_cons_self ..)
    have ht := ih (c + 1) fun p hp => hl₁ p (List.mem_cons_of_mem _ hp)
    simp only [List.cons_append, countEmitted, ha, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    rw [ht]
    ring_nf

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
    have hrest := ih fun l' hl' => hb l' (List.mem_cons_of_mem _ hl')
    rw [List.flatMap_cons, id_eq, List.append_assoc, countEmitted_append 0 l₀ _ hl₀,
      Nat.zero_add, List.singleton_append, countEmitted, ite_eq_left rfl, hrest]
    congr 1
    have hf : (l₀ ++ [(m, true)]).filter (fun p => !p.2) = l₀ := by
      rw [List.filter_append]
      have h1 : l₀.filter (fun p => !p.2) = l₀ :=
        List.filter_eq_self.2 fun p hp => by simp [hl₀ p hp]
      simp [h1]
    change l₀.length = ((l₀ ++ [(m, true)]).filter (fun p => !p.2)).length
    rw [hf]

/-- Counting tagged `false` hits into a length-`2 ^ b` histogram via `radixSortLSB` with one `true`
sentinel per `b`-bit mask. -/
theorem countEmitted_radixSortLSB_hits (b : ℕ) (hits : List (List Bool × Bool))
    (hfalse : ∀ q ∈ hits, q.2 = false) :
    countEmitted 0 (radixSortLSB b (hits ++ (allMasks b).map (·, true))) =
      (List.range (2 ^ b)).map fun k => (hits.filter fun q => evalBits b q.1 == k).length := by
  rw [radixSortLSB_eq]
  have hfm : (List.range (2 ^ b)).flatMap
      (fun k => (hits ++ (allMasks b).map (·, true)).filter fun q => evalBits b q.1 == k) =
      ((List.range (2 ^ b)).map fun k =>
        (hits ++ (allMasks b).map (·, true)).filter fun q => evalBits b q.1 == k).flatMap id := by
    rw [List.flatMap_map]; rfl
  have hsent (k : ℕ) (hk : k < 2 ^ b) :
      ((allMasks b).map (·, true)).filter (fun q => evalBits b q.1 == k) =
        [(lowBits b k, true)] := by
    rw [allMasks_eq, List.map_map, List.filter_map]
    have hfilt : (List.range (2 ^ b)).filter (fun i => evalBits b (lowBits b i) == k) = [k] :=
      list_range_filter_unique hk _
        (by rw [evalBits_lowBits b k hk]; simp)
        (fun i hi hne => by rw [evalBits_lowBits b i hi]; simp [hne])
    simp only [Function.comp_def, hfilt, List.map_cons, List.map_nil]
  rw [hfm, countEmitted_flatMap_eq]
  · rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    simp only [Function.comp_apply, List.filter_append, hsent k hk', List.filter_cons,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil,
      List.filter_filter]
    congr 1
    exact List.filter_congr fun q hq => by rw [hfalse q hq]; rfl
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    have hk' := List.mem_range.mp hk
    refine ⟨hits.filter (fun q => evalBits b q.1 == k), lowBits b k, fun q hq => ?_, ?_⟩
    · exact hfalse q (List.mem_filter.mp hq).1
    · rw [List.filter_append, hsent k hk']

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
  have htake : ∀ xs : List (List Bool × Bool), ∀ s : ℕ,
      xs.foldl (fun st p => if p.2 then 0 else st + 1) s ≤ s + xs.length := by
    intro xs s
    induction xs generalizing s with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases a.2
      · simp only [Bool.false_eq_true, ↓reduceIte]; have := ih (s + 1); omega
      · simp only [↓reduceIte]; have := ih 0; omega
  exact (htake (L.take j) c).trans (by rw [List.length_take]; omega)

/-- Output length and entry upper bounds for `countEmitted c L`. -/
theorem countEmitted_bounds (c : ℕ) (L : List (List Bool × Bool)) :
    (countEmitted c L).length ≤ L.length ∧ ∀ v ∈ countEmitted c L, v ≤ c + L.length := by
  induction L generalizing c with
  | nil => simp [countEmitted]
  | cons p t ih =>
    rcases p with ⟨bs, b⟩
    cases b
    · obtain ⟨h1, h2⟩ := ih (c + 1)
      simp only [countEmitted, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact ⟨by omega, fun v hv => (h2 v hv).trans (by omega)⟩
    · obtain ⟨h1, h2⟩ := ih 0
      simp only [countEmitted, ↓reduceIte, List.length_cons]
      refine ⟨by omega, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | ht
      · omega
      · exact (h2 v ht).trans (by omega)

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

/-- `streamEvens L` has length `m` when `L.length = 2 * m`. -/
theorem length_evens_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (streamEvens L).length = m := by
  induction L using list_two_step_ind generalizing m with
  | h0 => simp at h; simp [streamEvens, h]
  | h1 x => simp at h; omega
  | h2 x y rest ih =>
    rcases m with _ | m
    · simp at h
    · simp only [List.length_cons] at h
      simp only [streamEvens, List.length_cons]
      have := ih (m := m) (by omega)
      omega

/-- `odds L` has length `m` when `L.length = 2 * m`. -/
theorem length_odds_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (odds L).length = m := by
  induction L using list_two_step_ind generalizing m with
  | h0 => simp at h; simp [odds, h]
  | h1 x => simp at h; omega
  | h2 x y rest ih =>
    rcases m with _ | m
    · simp at h
    · simp only [List.length_cons] at h
      simp only [odds, List.length_cons]
      have := ih (m := m) (by omega)
      omega

/-- Indexing into `streamEvens L` reads index `2 * k` of `L`. -/
theorem getElem_evens {L : List ℕ} (k : ℕ) (hk : k < (streamEvens L).length) :
    ∃ h : 2 * k < L.length, (streamEvens L)[k] = L[2 * k]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 => simp [streamEvens] at hk
  | h1 x =>
    simp only [streamEvens, List.length_singleton] at hk
    have : k = 0 := by omega
    subst this
    simp [streamEvens]
  | h2 x y rest ih =>
    rcases k with _ | k
    · simp [streamEvens]
    · simp only [streamEvens, List.length_cons, Nat.add_lt_add_iff_right] at hk
      obtain ⟨hl, he⟩ := ih k hk
      exact ⟨by simp; omega, by simpa [streamEvens, Nat.mul_add] using he⟩

/-- Indexing into `odds L` reads index `2 * k + 1` of `L`. -/
theorem getElem_odds {L : List ℕ} (k : ℕ) (hk : k < (odds L).length) :
    ∃ h : 2 * k + 1 < L.length, (odds L)[k] = L[2 * k + 1]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 => simp [odds] at hk
  | h1 x => simp [odds] at hk
  | h2 x y rest ih =>
    rcases k with _ | k
    · simp [odds]
    · simp only [odds, List.length_cons, Nat.add_lt_add_iff_right] at hk
      obtain ⟨hl, he⟩ := ih k hk
      exact ⟨by simp; omega, by simpa [odds, Nat.mul_add, Nat.add_assoc] using he⟩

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
    cases b
    · have h1 := ih false
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, streamEmit,
        encList_nil, List.nil_append, encList_cons, List.append_nil, odds] at h1 ⊢
      rw [h1]
    · have h1 := ih true
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, streamEmit,
        encList_nil, List.nil_append, encList_cons, List.append_nil, streamEvens] at h1 ⊢
      rw [h1]

/-! ### 5. Streaming `ComputableInOWithOutput` combinators and LSB radix-sort complexity -/

/-- Framed state-and-stream encoding `encProd encS (encList encA)` for streaming list passes. -/
abbrev encStateStream {σ α : Type} (encS : σ ↪ List Bool) (encA : α ↪ List Bool) :
    (σ × List α) ↪ List Bool :=
  encProd encS (encList encA)

/-- Pairing a constant state with a list runs in linear `ComputableInOWithOutput` time and space. -/
theorem computableInO_pair_const_id {α σ : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} (s : σ) :
    ComputableInOWithOutput (fun L : List α => (s, L)) (encList encA) (encStateStream encS encA)
      (fun L => (encList encA L).length) (fun L => (encList encA L).length) :=
  ((ComputableInOWithOutput.constZero s).prod (ComputableInOWithOutput.id')).weaken (by bigO)
    (by bigO)

/-- A constant transition `fun p => p.1` leaves `streamState` unchanged. -/
theorem streamState_const {α σ : Type*} (s : σ) (xs : List α) (j : ℕ) :
    streamState s (fun p : σ × α => p.1) xs j = s := by
  simp only [streamState, List.foldl_fixed]

private theorem streamFlatMapWith_streamEmit {π α β : Type} (encB : β ↪ List Bool)
    (f : π × α → List β) (p : π) (L : List α) :
    encList encB (L.flatMap fun a => f (p, a)) =
      streamEmit (fun q : π × α => q.1) (fun q => encList encB (f q)) p L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, encList_append, streamEmit, ih]

/-- Streaming parameterized `flatMap` over a list in time and space linear in `L.length` times a
polynomial in the parameter and max element length. -/
theorem computableInO_streamFlatMapWith {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : π × α → List β) (hf : ComputableInPolyTime f (encProd encP encA) (encList encB)) :
    ∃ d, ComputableInOWithOutput (fun q : π × List α => q.2.flatMap fun a => f (q.1, a))
      (encStateStream encP encA) (encList encB)
      (fun q => (encStateStream encP encA q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encStateStream encP encA q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : π × α => q.1) (encProd encP encA) encP := by
    fun_prop
  obtain ⟨d_out, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c_out, hc_out⟩ := hdeg.inO.length_le
  have hlen_aux : ∀ (p : π) (M : ℕ) (l : List α), (∀ a ∈ l, (encA a).length ≤ M) →
      (encList encB (l.flatMap fun a => f (p, a))).length ≤
        l.length * (2 * c_out * 3 ^ d_out * ((encP p).length + M + 1) ^ d_out) := by
    intro p M l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : (encA a).length ≤ M := hl a (List.mem_cons_self ..)
      have ht := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hpair : (encProd encP encA (p, a)).length + 1 ≤ 3 * ((encP p).length + M + 1) := by
        enc_len
      have hpow : ((encProd encP encA (p, a)).length + 1) ^ d_out ≤
          3 ^ d_out * ((encP p).length + M + 1) ^ d_out :=
        (Nat.pow_le_pow_left hpair d_out).trans_eq (Nat.mul_pow _ _ _)
      have h1 : 1 ≤ 3 ^ d_out * ((encP p).length + M + 1) ^ d_out :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
      have hf_le : (encList encB (f (p, a))).length ≤
          2 * c_out * 3 ^ d_out * ((encP p).length + M + 1) ^ d_out := by
        have := hc_out (p, a); nlinarith
      rw [List.flatMap_cons, encList_append, List.length_append, List.length_cons]
      nlinarith
  let W (q : π × List α) := (encP q.1).length + listMax (fun a => (encA a).length) q.2
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold (encA := encA) (encS := encP) (encB := encB)
    Prod.fst Prod.snd (fun _ => rfl) hnext hf
    (g := fun q : π × List α => q.2.flatMap fun a => f (q.1, a))
    (fun q => streamFlatMapWith_streamEmit encB f q.1 q.2)
    (lMax := W) (B := fun q => (q.2.length + 1) * (W q + 1) ^ d_out) 1
    (fun q j _ => by
      change (encP (streamState q.1 (fun r : π × α => r.1) q.2 j)).length ≤ _
      rw [streamState_const]; dsimp only [W]; omega)
    (fun q j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      dsimp only [W]; omega)
    ⟨2 * c_out * 3 ^ d_out, fun q => by
      have h1 := hlen_aux q.1 (listMax (fun a => (encA a).length) q.2) q.2
        fun a ha => le_listMax (f := fun a => (encA a).length) ha
      calc _ ≤ (q.2.length + 1) * (2 * c_out * 3 ^ d_out * (W q + 1) ^ d_out) :=
            h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
        _ = (2 * c_out * 3 ^ d_out) * ((q.2.length + 1) * (W q + 1) ^ d_out) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)⟩
  let D := max d d_out
  refine ⟨D, hsf.weaken ?_ ?_⟩
  · exact BigOLe.of_le fun q => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d d_out))) _
  · exact BigOLe.add
      (BigOLe.of_le fun q => ((Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d d_out)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _))
      (BigOLe.of_le fun q => (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d d_out))).trans (Nat.le_add_left _ _))

/-- Encoding of a list of `(keyBits, payload)` pairs for `radixPass` and `radixSortLSB`:
`encList` over `encProd encBits encα` (length-delimited bitstring key followed by payload). -/
abbrev encRadixList {α : Type} (encα : α ↪ List Bool) : List (List Bool × α) ↪ List Bool :=
  encList (encProd encBits encα)

/-- Native `MultiTapeTM` complexity of a single LSB `radixPass`. -/
theorem computableInO_radixPass {α : Type} (encα : α ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List (List Bool × α) => radixPass q.1 q.2)
      (encProd encNat (encRadixList encα)) (encRadixList encα)
      (fun q => (encRadixList encα q.2).length +
        (q.2.length + 1) * ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d)
      (fun q => (encRadixList encα q.2).length +
        ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d) := by
  let encElem := encProd encBits encα
  have hbranch (bTarget : Bool) : ∃ d, ComputableInOWithOutput
      (fun q : ℕ × List (List Bool × α) => q.2.filter fun p => p.1.getD q.1 false == bTarget)
      (encProd encNat (encList encElem)) (encList encElem)
      (fun q => (encList encElem q.2).length + (q.2.length + 1) * ((encNat q.1).length +
        listMax (fun p => (encElem p).length) q.2 + 1) ^ d)
      (fun q => (encList encElem q.2).length + ((encNat q.1).length +
        listMax (fun p => (encElem p).length) q.2 + 1) ^ d) := by
    have htest : ComputableInPolyTime
        (fun p : ℕ × (List Bool × α) => p.2.1.getD (min p.2.1.length p.1) false == bTarget)
        (encProd encNat encElem) encBool := by
      have hkey : ComputableInPolyTime (fun p : ℕ × (List Bool × α) => p.2.1)
          (encProd encNat encElem) encBits := by fun_prop
      have hidx : ComputableInPolyTime (fun p : ℕ × (List Bool × α) => min p.2.1.length p.1)
          (encProd encNat encElem) encUnary :=
        binary_min_unary' ((length encBool).comp hkey) (by fun_prop)
      exact (bitsGetDWithInput hkey hidx false).beq (const bTarget)
    have htest_eq : (fun p : ℕ × (List Bool × α) => p.2.1.getD p.1 false == bTarget) =
        (fun p : ℕ × (List Bool × α) => p.2.1.getD (min p.2.1.length p.1) false == bTarget) := by
      funext ⟨i, bs, _⟩
      by_cases hi : i < bs.length
      · rw [Nat.min_eq_right hi.le]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : bs.length ≤ i),
          Nat.min_eq_left (by omega : bs.length ≤ i)]
    rw [← htest_eq] at htest
    exact ComputableInOWithOutput.streamFilterWith htest
  obtain ⟨d0, h0⟩ := hbranch false
  obtain ⟨d1, h1⟩ := hbranch true
  refine ⟨max d0 d1, (h0.append h1 fun q => by
    rw [radixPass, encList_append]
    exact congrArg (fun l => encList encElem l ++ _)
      (List.filter_congr fun p _ => by cases p.1.getD q.1 false <;> rfl)).weaken
    ⟨2, fun q => ?_⟩ ⟨2, fun q => ?_⟩⟩ <;>
  · dsimp only
    have hle0 := Nat.pow_le_pow_right
      (by omega : 1 ≤ (encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1)
      (le_max_left d0 d1)
    have hle1 := Nat.pow_le_pow_right
      (by omega : 1 ≤ (encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1)
      (le_max_right d0 d1)
    dsimp only [encElem] at hle0 hle1 ⊢
    nlinarith

/-- Native `MultiTapeTM` complexity of `b`-pass stable LSB radix sort `radixSortLSB`. -/
theorem computableInO_radixSortLSB {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {L : γ → List (List Bool × α)} {Tb Sb TL SL : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (hL : ComputableInOWithOutput L encIn (encRadixList encα) TL SL)
    {M : γ → ℕ}
    (hM : ∀ x, ∀ p ∈ L x, (encProd encBits encα p).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => radixSortLSB (b x) (L x))
      encIn (encRadixList encα)
      (fun x => (encIn x).length + Tb x + TL x + (b x + 1) *
        (((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d + 1))
      (fun x => Sb x + SL x + ((L x).length + 1) * (M x + 1) +
        ((encNat (b x)).length + M x + 1) ^ d) := by
  let encElem := encProd encBits encα
  let encState := encProd encNat (encList encElem)
  obtain ⟨dp, hp⟩ := computableInO_radixPass encα
  let d := max dp 2
  have hstep : ComputableInOWithOutput (radixStep (α := α)) encState encState
      (fun q => (encList encElem q.2).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d)
      (fun q => (encList encElem q.2).length +
        ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d) := by
    have hcomp :=
      (ComputableInOWithOutput.natSucc.comp
      (ComputableInOWithOutput.fst encNat (encList encElem))).prod hp
    refine hcomp.weaken ⟨4, ?_⟩ ⟨4, ?_⟩ <;> intro q
    all_goals
      dsimp only [encElem, encState, encRadixList]
      rw [length_encProd]
      set W := (encNat q.1).length + listMax (fun p => (encProd encBits encα p).length) q.2 + 1
      have hdp : W ^ dp ≤ W ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dp 2)
      have h2 : ((encNat q.1).length + 1) ^ 2 ≤ W ^ d :=
        (Nat.pow_le_pow_left (by omega) 2).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dp 2))
      have h1 : (encNat q.1).length ≤ W ^ d :=
        (by nlinarith : (encNat q.1).length ≤ ((encNat q.1).length + 1) ^ 2).trans h2
    · have hm := Nat.mul_le_mul_left (q.2.length + 1) hdp
      have hmul : W ^ d ≤ (q.2.length + 1) * W ^ d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · omega
  have hinit : ComputableInOWithOutput (fun x => ((0 : ℕ), L x)) encIn encState
      (fun x => (encIn x).length + TL x) (fun x => SL x) :=
    ((ComputableInOWithOutput.constZero (encIn := encIn) (encMid := encNat) (0 : ℕ)).prod hL).weaken
      ⟨2, fun _ => by dsimp only; omega⟩ ⟨1, fun _ => by dsimp only; omega⟩
  have hiter_parts (x : γ) (k : ℕ) (hk : k ≤ b x) :
      (encNat (radixStep^[k] (0, L x)).1).length ≤ (encNat (b x)).length ∧
      (encList encElem (radixStep^[k] (0, L x)).2).length ≤ (L x).length * (2 * M x + 1) ∧
      ((encNat (radixStep^[k] (0, L x)).1).length +
          listMax (fun p => (encElem p).length) (radixStep^[k] (0, L x)).2 + 1) ^ d ≤
        ((encNat (b x)).length + M x + 1) ^ d := by
    have hperm := perm_radixStep k 0 (L x)
    have hk1 : (encNat (radixStep^[k] (0, L x)).1).length ≤ (encNat (b x)).length := by
      rw [fst_iterate_radixStep, Nat.zero_add]; exact length_encNat_mono hk
    have hmem : ∀ p ∈ (radixStep^[k] (0, L x)).2, (encElem p).length ≤ M x :=
      fun p hp => hM x p (hperm.subset hp)
    exact ⟨hk1, (length_encList_le encElem _ hmem).trans (by rw [hperm.length_eq]),
      Nat.pow_le_pow_left (by have := listMax_le hmem; omega) d⟩
  have hit := ComputableInOWithOutput.iterate hb hinit hstep
    (R := fun x => (L x).length * (2 * M x + 1) +
      ((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d)
    (Q := fun x => (L x).length * (2 * M x + 1) + ((encNat (b x)).length + M x + 1) ^ d)
    (B := fun x => 2 * (encNat (b x)).length + (L x).length * (2 * M x + 1) + 1)
    (fun x k hk => by
      obtain ⟨_, hlen2, hpow⟩ := hiter_parts x k hk
      have hmul := Nat.mul_le_mul_left ((L x).length + 1) hpow
      rw [(perm_radixStep k 0 (L x)).length_eq]
      omega)
    (fun x k hk => by obtain ⟨_, hlen2, hpow⟩ := hiter_parts x k hk; omega)
    (fun x k hk => by obtain ⟨h1, h2, _⟩ := hiter_parts x k hk; enc_len [encState, encRadixList])
  refine ⟨d, (ComputableInOWithOutput.snd' hit).weaken ⟨9, fun x => ?_⟩ ⟨4, fun x => ?_⟩⟩
  · set q := (encNat (b x)).length + M x + 1
    have hd2 : 2 ≤ d := le_max_right dp 2
    have hq1 : q ≤ q ^ d := Nat.le_self_pow (by omega) q
    have h2 : ((encNat (b x)).length + 1) ^ 2 ≤ q ^ d :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd2)
    have hmul : q ^ d ≤ ((L x).length + 1) * q ^ d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hM2 : (L x).length * (2 * M x + 1) ≤ 2 * (((L x).length + 1) * q ^ d) :=
      (Nat.mul_le_mul (by omega : (L x).length ≤ (L x).length + 1)
        (by omega : 2 * M x + 1 ≤ 2 * q ^ d)).trans_eq (by ring)
    have hinner : (L x).length * (2 * M x + 1) + ((L x).length + 1) * q ^ d +
        (2 * (encNat (b x)).length + (L x).length * (2 * M x + 1) + 1) +
        ((encNat (b x)).length + 1) ^ 2 ≤
        8 * (((L x).length + 1) * q ^ d + 1) := by omega
    have hprod := Nat.mul_le_mul_left (b x + 1) hinner
    have h8 : (b x + 1) * (8 * (((L x).length + 1) * q ^ d + 1)) =
        8 * ((b x + 1) * (((L x).length + 1) * q ^ d + 1)) := by ring
    dsimp only [q] at hprod h8 ⊢
    omega
  · set q := (encNat (b x)).length + M x + 1
    have h1 : (encNat (b x)).length ≤ q ^ d :=
      (by omega : (encNat (b x)).length ≤ q).trans
        (Nat.le_self_pow (by have := le_max_right dp 2; omega) q)
    have h2 : (L x).length * (2 * M x + 1) ≤ 2 * (((L x).length + 1) * (M x + 1)) :=
      (Nat.mul_le_mul (by omega : (L x).length ≤ (L x).length + 1)
        (by omega : 2 * M x + 1 ≤ 2 * (M x + 1))).trans_eq (by ring)
    dsimp only [q] at h1 ⊢
    omega

/-- Enumerating `allMasks n` from binary `n : ℕ` runs in `O(2 ^ n * (n + 1) ^ d)` time and
space on native `MultiTapeTM`. -/
theorem computableInO_allMasks :
    ∃ d, ComputableInOWithOutput allMasks encNat (encList encBits)
      (fun n => 2 ^ n * (n + 1) ^ d) (fun n => 2 ^ n * (n + 1) ^ d) := by
  have hsnoc (b : Bool) : ComputableInPolyTime (fun bs : List Bool => bs ++ [b]) encBits encBits :=
    bitsAppend (id' (encIn := encBits)) (const [b])
  obtain ⟨d0, hm0⟩ := ComputableInOWithOutput.streamMap (hsnoc false)
  obtain ⟨d1, hm1⟩ := ComputableInOWithOutput.streamMap (hsnoc true)
  let d := max d0 d1
  have hstep : ComputableInOWithOutput maskStep (encList encBits) (encList encBits)
      (fun M => (encList encBits M).length + (M.length + 1) * (listMax List.length M + 1) ^ d)
      (fun M => (encList encBits M).length + (M.length + 1) * (listMax List.length M + 1) ^ d) := by
    refine ((ComputableInOWithOutput.of_linear (ComputableInDegree.listAppend encBits)).comp_linear
      (hm0.prod hm1)).weaken ⟨2, fun M => ?_⟩ ⟨2, fun M => ?_⟩ <;>
    · dsimp only [d]
      have hlm : listMax (fun a : List Bool => (encBits a).length) M = listMax List.length M := rfl
      rw [hlm]
      have hp0 := Nat.mul_le_mul_left (M.length + 1)
        (Nat.pow_le_pow_right (by omega : 0 < listMax List.length M + 1) (le_max_left d0 d1))
      have hp1 := Nat.mul_le_mul_left (M.length + 1)
        (Nat.pow_le_pow_right (by omega : 0 < listMax List.length M + 1) (le_max_right d0 d1))
      omega
  have hlen_k : ∀ k : ℕ, ∀ bs ∈ allMasks k, bs.length = k := fun k bs hbs => by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨j, _, rfl⟩ := hbs
    exact length_lowBits k j
  have henc_k : ∀ k : ℕ, (encList encBits (allMasks k)).length ≤ 2 ^ k * (2 * k + 1) := fun k => by
    calc (encList encBits (allMasks k)).length
        ≤ (allMasks k).length * (2 * k + 1) :=
          length_encList_le encBits _ (b := k) fun bs hbs => by
            simpa [encBits_apply] using (hlen_k k bs hbs).le
      _ = 2 ^ k * (2 * k + 1) := by rw [length_allMasks]
  have hiter_b (n k : ℕ) (hk : k ≤ n) :
      (encList encBits (allMasks k)).length +
        ((allMasks k).length + 1) * (listMax List.length (allMasks k) + 1) ^ d ≤
      2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d := by
    have hlen := henc_k k
    have hm : listMax List.length (allMasks k) ≤ n :=
      listMax_le fun bs hbs => (hlen_k k bs hbs).le.trans hk
    have h2k : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
    have h1 : 2 ^ k * (2 * k + 1) ≤ 2 ^ n * (2 * n + 1) := Nat.mul_le_mul h2k (by omega)
    have h2 := Nat.mul_le_mul (by omega : 2 ^ k + 1 ≤ 2 ^ n + 1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) d)
    rw [length_allMasks]
    omega
  have hit :=
    ComputableInOWithOutput.iterate
    (ComputableInOWithOutput.id' : ComputableInOWithOutput id encNat encNat _ _)
    (ComputableInOWithOutput.const ([[]] : List (List Bool))) hstep
    (R := fun n => 2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d)
    (Q := fun n => 2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d)
    (B := fun n => 2 ^ n * (2 * n + 1))
    hiter_b hiter_b
    (fun n k hk => (henc_k k).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (by omega)))
  refine ⟨d + 4, hit.weaken ⟨16, fun n => ?_⟩ ⟨16, fun n => ?_⟩⟩ <;>
  · dsimp only
    have hlen_n := (length_encNat_le_self n).trans (Nat.le_succ n)
    have h6 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hpow2 : ((encNat n).length + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 :=
      (Nat.pow_le_pow_left (by omega : (encNat n).length + 1 ≤ 2 * (n + 1)) 2).trans_eq (by ring)
    have hmul : (2 ^ n + 1) * (n + 1) ^ d ≤ 2 * (2 ^ n * (n + 1) ^ d) :=
      (Nat.mul_le_mul_right _ (by omega : 2 ^ n + 1 ≤ 2 * 2 ^ n)).trans_eq (by ring)
    have hp1 : n + 1 ≤ (n + 1) ^ (d + 3) :=
      (pow_one _).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 3) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hp3 : (n + 1) ^ d ≤ (n + 1) ^ (d + 3) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h2x : 2 ^ n * (2 * n + 1) ≤ 2 * (2 ^ n * (n + 1) ^ (d + 3)) :=
      (Nat.mul_le_mul_left _ (by omega : 2 * n + 1 ≤ 2 * (n + 1) ^ (d + 3))).trans_eq (by ring)
    have hpow_d := Nat.mul_le_mul_left (2 ^ n) hp3
    have hpow_sq : (n + 1) ^ 2 ≤ 2 ^ n * (n + 1) ^ (d + 3) :=
      hp2.trans (Nat.le_mul_of_pos_left _ h6)
    have hinner : 2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d +
          2 ^ n * (2 * n + 1) + ((encNat n).length + 1) ^ 2 ≤
        10 * (2 ^ n * (n + 1) ^ (d + 3)) := by omega
    have hstep1 : (n + 1) * (2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d +
          2 ^ n * (2 * n + 1) + ((encNat n).length + 1) ^ 2) ≤
        10 * (2 ^ n * (n + 1) ^ (d + 4)) :=
      (Nat.mul_le_mul_left _ hinner).trans_eq (by ring)
    have hle1 := Nat.le_mul_of_pos_left (2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d +
      2 ^ n * (2 * n + 1) + ((encNat n).length + 1) ^ 2) (Nat.succ_pos n)
    have hkm : 2 ^ n * (n + 1) ^ (d + 3) ≤ 2 ^ n * (n + 1) ^ (d + 4) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hn_le : (encNat n).length ≤ 2 ^ n * (n + 1) ^ (d + 4) :=
      (hlen_n.trans (hp1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans
        (Nat.le_mul_of_pos_left _ h6)
    omega

/-! ### 6. Shared `linearPolyBox` complexity-envelope calculus -/

/-- Linear-times-polynomial complexity envelope `base + (len + 1) * (width + 1) ^ d`. -/
@[expose] def linearPolyBox (base len width d : ℕ) : ℕ :=
  base + (len + 1) * (width + 1) ^ d

/-- Monotonicity of `linearPolyBox` in all four arguments. -/
theorem linearPolyBox_mono {e₁ e₂ n₁ n₂ w₁ w₂ d₁ d₂ : ℕ}
    (he : e₁ ≤ e₂) (hn : n₁ ≤ n₂) (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) :
    linearPolyBox e₁ n₁ w₁ d₁ ≤ linearPolyBox e₂ n₂ w₂ d₂ :=
  Nat.add_le_add he (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) d₁).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))

/-- The base term lies inside `linearPolyBox`. -/
theorem BigOLe.linearPolyBox_base {ι : Type*} {e N W : ι → ℕ} {d : ℕ} :
    e ≼ fun x => linearPolyBox (e x) (N x) (W x) d :=
  BigOLe.of_le fun _ => Nat.le_add_right _ _

/-- A product `m * u ^ d₁` with `m ≼ N` and `u ≼ W` lies in `linearPolyBox e N W d₂` for
`d₁ ≤ d₂`. -/
theorem BigOLe.mul_pow_linearPolyBox {ι : Type*} {e N W m u : ι → ℕ} {d₁ d₂ : ℕ}
    (hm : m ≼ N) (hu : u ≼ W) (hd : d₁ ≤ d₂) :
    (fun x => m x * u x ^ d₁) ≼ fun x => linearPolyBox (e x) (N x) (W x) d₂ := by
  obtain ⟨c₁, hc₁⟩ := hm
  obtain ⟨c₂, hc₂⟩ := hu
  refine ⟨c₁ * c₂ ^ d₁, fun x => ?_⟩
  have hp : u x ^ d₁ ≤ c₂ ^ d₁ * (W x + 1) ^ d₂ :=
    (Nat.pow_le_pow_left (hc₂ x) d₁).trans
      ((Nat.mul_pow c₂ (W x + 1) d₁).le.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))
  calc m x * u x ^ d₁ ≤ (c₁ * (N x + 1)) * (c₂ ^ d₁ * (W x + 1) ^ d₂) :=
        Nat.mul_le_mul (hc₁ x) hp
    _ = (c₁ * c₂ ^ d₁) * ((N x + 1) * (W x + 1) ^ d₂) := by ring
    _ ≤ (c₁ * c₂ ^ d₁) * (linearPolyBox (e x) (N x) (W x) d₂ + 1) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_succ _))

/-- A power `u ^ d₁` with `u ≼ W` lies in `linearPolyBox e N W d₂` for `d₁ ≤ d₂`. -/
theorem BigOLe.pow_linearPolyBox {ι : Type*} {e N W u : ι → ℕ} {d₁ d₂ : ℕ}
    (hu : u ≼ W) (hd : d₁ ≤ d₂) :
    (fun x => u x ^ d₁) ≼ fun x => linearPolyBox (e x) (N x) (W x) d₂ := by
  simpa only [Nat.one_mul] using
    BigOLe.mul_pow_linearPolyBox (e := e) (m := fun _ => 1) (N := N)
      (BigOLe.const 1 N) hu hd

/-- A product `m * u` with `m ≼ N` and `u ≼ W` lies in `linearPolyBox e N W d` for `1 ≤ d`. -/
theorem BigOLe.mul_linearPolyBox {ι : Type*} {e N W m u : ι → ℕ} {d : ℕ}
    (hm : m ≼ N) (hu : u ≼ W) (hd : 1 ≤ d) :
    (fun x => m x * u x) ≼ fun x => linearPolyBox (e x) (N x) (W x) d := by
  simpa only [pow_one] using BigOLe.mul_pow_linearPolyBox (e := e) hm hu hd

/-- A width bound `u ≼ W` lies in `linearPolyBox e N W d` for `1 ≤ d`. -/
theorem BigOLe.width_linearPolyBox {ι : Type*} {e N W u : ι → ℕ} {d : ℕ}
    (hu : u ≼ W) (hd : 1 ≤ d) :
    u ≼ fun x => linearPolyBox (e x) (N x) (W x) d := by
  simpa only [pow_one] using BigOLe.pow_linearPolyBox (e := e) (N := N) hu hd

/-- Encoded length of a list whose length is `O(N + 1)` and whose elements have encoded length
`O(W + 1)` lies in `linearPolyBox e N W d` for `1 ≤ d`. -/
theorem BigOLe.encList_linearPolyBox {ι α : Type} (enc : α ↪ List Bool)
    {e N W : ι → ℕ} {L : ι → List α} {d : ℕ}
    (hl : (fun x => (L x).length) ≼ N)
    (hm : ∃ c, ∀ x, ∀ a ∈ L x, (enc a).length ≤ c * (W x + 1)) (hd : 1 ≤ d) :
    (fun x => (encList enc (L x)).length) ≼ fun x => linearPolyBox (e x) (N x) (W x) d := by
  obtain ⟨c, hc⟩ := hm
  have hstep : (fun x => (encList enc (L x)).length) ≼
      fun x => (L x).length * (2 * (c * (W x + 1)) + 1) :=
    BigOLe.of_le fun x => length_encList_le enc (L x) (hc x)
  exact hstep.trans (BigOLe.mul_linearPolyBox hl
    ⟨2 * c + 1, fun x => by
      have : 2 * (c * (W x + 1)) + 1 ≤ 2 * c * (W x + 1) + (W x + 1) := by
        have := Nat.succ_pos (W x); nlinarith
      nlinarith⟩ hd)

/-- Monotonicity of `linearPolyBox` in its polynomial exponent under `≼`. -/
theorem linearPolyBox_exp_le {ι : Type*} {E N W : ι → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (fun q => linearPolyBox (E q) (N q) (W q) d₁) ≼
      fun q => linearPolyBox (E q) (N q) (W q) d₂ :=
  BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd

private theorem BigOLe.le_linearPolyBox_base {ι : Type*} {f E N W : ι → ℕ} {d : ℕ}
    (hf : ∀ q, f q ≤ E q) :
    f ≼ fun q => linearPolyBox (E q) (N q) (W q) d :=
  BigOLe.of_le fun q => (hf q).trans (Nat.le_add_right _ _)

/-- A uniform linear bound on list entries yields `listMax f (L q) ≼ W`. -/
theorem BigOLe.listMax_of_mem_le {ι α : Type*} {L : ι → List α} {f : α → ℕ}
    {W : ι → ℕ} {c : ℕ} (hmem : ∀ q, ∀ a ∈ L q, f a ≤ c * (W q + 1)) :
    (fun q => listMax f (L q)) ≼ W :=
  ⟨c, fun q => listMax_le (hmem q)⟩

/-- Left-folding `max` with initial value `m` over `l` equals `max m (listMax f l)`. -/
theorem foldl_max_eq_listMax {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ) :
    l.foldl (fun acc a => max acc (f a)) m = max m (listMax f l) := by
  induction l generalizing m with
  | nil => simp [listMax]
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, listMax]
    exact Nat.max_assoc m (f a) (listMax f rest)

private theorem BigOLe.listMax_succ_of_mem_le {ι α : Type*} {L : ι → List α} {f : α → ℕ}
    {W : ι → ℕ} {c : ℕ} (hmem : ∀ q, ∀ a ∈ L q, f a ≤ c * (W q + 1)) :
    (fun q => listMax f (L q) + 1) ≼ W :=
  (BigOLe.listMax_of_mem_le hmem).add (BigOLe.const 1 W)

private theorem encList_length_le_mul_succ {β : Type} (enc : β ↪ List Bool) {L : List β}
    {len m c B : ℕ} (hlen : L.length ≤ len) (hmem : ∀ r ∈ L, (enc r).length ≤ m)
    (hmul : 2 * m + 1 ≤ c * B) :
    (encList enc L).length ≤ c * ((len + 1) * B + 1) := by
  calc (encList enc L).length
      ≤ L.length * (2 * m + 1) := length_encList_le enc L hmem
    _ ≤ len * (c * B) := Nat.mul_le_mul hlen hmul
    _ ≤ (len + 1) * (c * B) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = c * ((len + 1) * B) := by ring
    _ ≤ c * ((len + 1) * B + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Pairing two `linearPolyBox`-bounded computations keeps their box envelope at `max d₁ d₂`. -/
theorem computableInO_prod_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ d₂ : ℕ} {f : ι → α} {g : ι → β}
    (hf : ComputableInOWithOutput f encIn encA
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hg : ComputableInOWithOutput g encIn encB
      (fun q => linearPolyBox (ET q) (N q) (W q) d₂)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₂)) :
    ComputableInOWithOutput (fun q => (f q, g q)) encIn (encProd encA encB)
      (fun q => linearPolyBox (ET q) (N q) (W q) (max d₁ d₂))
      (fun q => linearPolyBox (ES q) (N q) (W q) (max d₁ d₂)) :=
  (hf.prod hg).weaken
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))

/-- Appending two `linearPolyBox`-bounded list computations keeps their box envelope at
`max d₁ d₂`. -/
theorem computableInO_append_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ d₂ : ℕ} {f g : ι → List α}
    (hf : ComputableInOWithOutput f encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hg : ComputableInOWithOutput g encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) d₂)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₂)) :
    ComputableInOWithOutput (fun q => f q ++ g q) encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) (max d₁ d₂))
      (fun q => linearPolyBox (ES q) (N q) (W q) (max d₁ d₂)) :=
  (hf.append hg fun q => by rw [encList_append]).weaken
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))

/-- Post-composing a `linearPolyBox`-bounded computation with a polynomial-time function on a
width-bounded intermediate output stays inside `linearPolyBox`. -/
theorem computableInO_comp_polyBox {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ d₂ : ℕ} {g : ι → α} {h : α → γ}
    (hg : ComputableInOWithOutput g encIn encA
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hh : ComputableInOWithOutput h encA encOut
      (fun a => ((encA a).length + 1) ^ d₂)
      (fun a => ((encA a).length + 1) ^ d₂))
    (hbound : (fun q => (encA (g q)).length + 1) ≼ W) :
    ComputableInOWithOutput (fun q => h (g q)) encIn encOut
      (fun q => linearPolyBox (ET q) (N q) (W q) (max (max d₁ d₂) 1))
      (fun q => linearPolyBox (ES q) (N q) (W q) (max (max d₁ d₂) 1)) := by
  let D := max (max d₁ d₂) 1
  have h1 (E : ι → ℕ) :=
    linearPolyBox_exp_le (E := E) (N := N) (W := W) (by omega : d₁ ≤ D)
  have h2 (E : ι → ℕ) :=
    BigOLe.pow_linearPolyBox (e := E) (N := N) hbound (by omega : d₂ ≤ D)
  exact (hh.comp hg).weaken ((h1 ET).add (h2 ET)) ((h1 ES).add (h2 ES))

/-- Post-composing a `linearPolyBox`-bounded list producer with a streaming `List.map` stays inside
`linearPolyBox`. -/
theorem computableInO_streamMap_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {ET ES N W : ι → ℕ} {dL : ℕ} {LFn : ι → List α} {f : α → β}
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) dL)
      (fun q => linearPolyBox (ES q) (N q) (W q) dL))
    (hf : ComputableInPolyTime f encA encB)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ a ∈ LFn q, (encA a).length ≤ c * (W q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => (LFn q).map f) encIn (encList encB)
      (fun q => linearPolyBox (ET q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨dm, hm_raw⟩ := ComputableInOWithOutput.streamMap hf
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max dL dm) 1
  have hstep (E : ι → ℕ) : (fun q => linearPolyBox (E q) (N q) (W q) dL +
      ((encList encA (LFn q)).length +
        ((LFn q).length + 1) * (listMax (fun a => (encA a).length) (LFn q) + 1) ^ dm)) ≼
      fun q => linearPolyBox (E q) (N q) (W q) D :=
    (linearPolyBox_exp_le (by omega)).add
      ((BigOLe.encList_linearPolyBox encA hL_len ⟨c, hc⟩ (by omega)).add
        (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N))
          (BigOLe.listMax_succ_of_mem_le hc) (by omega)))
  exact ⟨D, (hm_raw.comp hL).weaken (hstep ET) (hstep ES)⟩

private abbrev scaledPolyBox (base scale len width d : ℕ) : ℕ :=
  base + (scale + 1) * ((len + 1) * (width + 1) ^ d + 1)

private theorem scaledPolyBox_mono {e₁ e₂ k₁ k₂ n₁ n₂ w₁ w₂ d₁ d₂ : ℕ}
    (he : e₁ ≤ e₂) (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) :
    scaledPolyBox e₁ k₁ n₁ w₁ d₁ ≤ scaledPolyBox e₂ k₂ n₂ w₂ d₂ :=
  Nat.add_le_add he (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
      ((Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) d₁).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hd))) 1))

private theorem scaledPolyBox_exp_le {ι : Type*} {E K N W : ι → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (fun q => scaledPolyBox (E q) (K q) (N q) (W q) d₁) ≼
      fun q => scaledPolyBox (E q) (K q) (N q) (W q) d₂ :=
  BigOLe.of_le fun _ => scaledPolyBox_mono le_rfl le_rfl le_rfl le_rfl hd

private theorem linearPolyBox_le_scaledPolyBox (e k n w d : ℕ) :
    linearPolyBox e n w d ≤ scaledPolyBox e k n w d :=
  Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) e

private theorem BigOLe.to_scaledPolyBox {ι : Type*} {u E K N W : ι → ℕ} {d : ℕ}
    (hu : u ≼ fun q => linearPolyBox (E q) (N q) (W q) d) :
    u ≼ fun q => scaledPolyBox (E q) (K q) (N q) (W q) d :=
  hu.trans (BigOLe.of_le fun q => linearPolyBox_le_scaledPolyBox _ (K q) _ _ _)

private theorem ComputableInOWithOutput.to_scaledPolyBox {ι β : Type}
    {encIn : ι ↪ List Bool} {encOut : β ↪ List Bool}
    {ET ES K N W : ι → ℕ} {d : ℕ} {f : ι → β}
    (hf : ComputableInOWithOutput f encIn encOut
      (fun q => linearPolyBox (ET q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d)) :
    ComputableInOWithOutput f encIn encOut
      (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) :=
  hf.weaken (BigOLe.of_le fun q => linearPolyBox_le_scaledPolyBox _ (K q) _ _ _) (BigOLe.refl _)

private theorem BigOLe.streamIdx_bounds_box {ι α : Type} (encα : α ↪ List Bool)
    {E N W : ι → ℕ} {L : ι → List α} {d₁ D : ℕ}
    (hL_len : ∀ x, (L x).length ≤ N x) (hL_sz : ∀ x, (L x).length.size ≤ W x)
    (hL_mem : ∀ x, ∀ a ∈ L x, (encα a).length ≤ W x) (hd : d₁ ≤ D) (hD1 : 1 ≤ D) :
    (fun x => (encList encα (L x)).length +
      ((L x).length + 1) *
        ((L x).length.size + listMax (fun a => (encα a).length) (L x) + 1) ^ d₁) ≼
      (fun x => linearPolyBox (E x) (N x) (W x) D) ∧
    (fun x => (encList encα (L x)).length +
      ((L x).length.size + listMax (fun a => (encα a).length) (L x) + 1) ^ d₁ +
      ((L x).length + 1) *
        ((L x).length.size + listMax (fun a => (encα a).length) (L x) + 1)) ≼
      (fun x => linearPolyBox (E x) (N x) (W x) D) := by
  have henc := BigOLe.encList_linearPolyBox (e := E) (W := W) encα (BigOLe.of_le hL_len)
    ⟨1, fun x a ha => (hL_mem x a ha).trans (by omega)⟩ hD1
  have hu : (fun x => (L x).length.size + listMax (fun a => (encα a).length) (L x) + 1) ≼ W :=
    ((BigOLe.of_le hL_sz).add (BigOLe.of_le fun x => listMax_le (hL_mem x))).add (BigOLe.const 1 W)
  have hn : (fun x => (L x).length + 1) ≼ N := (BigOLe.of_le hL_len).add (BigOLe.const 1 N)
  exact ⟨henc.add (BigOLe.mul_pow_linearPolyBox hn hu hd),
    (henc.add (BigOLe.pow_linearPolyBox hu hd)).add (BigOLe.mul_linearPolyBox hn hu hD1)⟩

private theorem BigOLe.radixSortLSB_streamPost_box {ι α : Type} (encα : α ↪ List Bool)
    {E N W : ι → ℕ} {k : ι → ℕ} {L : ι → List (List Bool × α)} {c d₁ D : ℕ}
    (hL_len : ∀ x, (L x).length ≤ N x)
    (hM : ∀ x, ∀ p ∈ L x, (encProd encBits encα p).length ≤ c * (W x + 1))
    (hd : d₁ ≤ D) (hD1 : 1 ≤ D) :
    let S := fun x => radixSortLSB (k x) (L x)
    (fun x => (encList (encProd encBits encα) (S x)).length +
      ((S x).length + 1) *
        (listMax (fun p => (encProd encBits encα p).length) (S x) + 1) ^ d₁) ≼
      (fun x => linearPolyBox (E x) (N x) (W x) D) ∧
    (fun x => (encList (encProd encBits encα) (S x)).length +
      (listMax (fun p => (encProd encBits encα p).length) (S x) + 1) ^ d₁ +
      ((S x).length + 1) *
        (listMax (fun p => (encProd encBits encα p).length) (S x) + 1)) ≼
      (fun x => linearPolyBox (E x) (N x) (W x) D) := by
  intro S
  have hmem : ∀ x, ∀ p ∈ S x, (encProd encBits encα p).length ≤ c * (W x + 1) :=
    fun x p hp => hM x p ((perm_radixSortLSB _ _).mem_iff.mp hp)
  have hlen : ∀ x, (S x).length ≤ N x := fun x =>
    (perm_radixSortLSB _ _).length_eq.le.trans (hL_len x)
  have henc := BigOLe.encList_linearPolyBox (e := E) (encProd encBits encα)
    (BigOLe.of_le hlen) ⟨c, hmem⟩ hD1
  have hmax := BigOLe.listMax_succ_of_mem_le hmem
  have hn : (fun x => (S x).length + 1) ≼ N := (BigOLe.of_le hlen).add (BigOLe.const 1 N)
  exact ⟨henc.add (BigOLe.mul_pow_linearPolyBox hn hmax hd),
    (henc.add (BigOLe.pow_linearPolyBox hmax hd)).add (BigOLe.mul_linearPolyBox hn hmax hD1)⟩

private theorem computableInO_radixSortLSB_scaledBox {ι α : Type}
    {encIn : ι ↪ List Bool} {encItem : α ↪ List Bool}
    {ET ES K N W : ι → ℕ} {db dL : ℕ}
    {bFn : ι → ℕ} {LFn : ι → List (List Bool × α)}
    (hb : ComputableInOWithOutput bFn encIn encNat
      (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) db)
      (fun q => linearPolyBox (ES q) (N q) (W q) db))
    (hL : ComputableInOWithOutput LFn encIn (encRadixList encItem)
      (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) dL)
      (fun q => linearPolyBox (ES q) (N q) (W q) dL))
    (hEnc : (fun q => (encIn q).length) ≼ ET)
    (hb_K : bFn ≼ K)
    (hb_enc : (fun q => (encNat (bFn q)).length) ≼ W)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ r ∈ LFn q, (encProd encBits encItem r).length ≤ c * (W q + 1)) :
    ∃ d, 1 ≤ d ∧ ComputableInOWithOutput (fun q => radixSortLSB (bFn q) (LFn q))
      encIn (encRadixList encItem)
      (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨cM, hcM⟩ := hL_mem
  obtain ⟨ds, hsort_raw⟩ := computableInO_radixSortLSB hb hL (M := fun q => cM * (W q + 1)) hcM
  let D := max (max db dL) (max ds 1)
  have hD1 : 1 ≤ D := by omega
  have hB1 : (fun q => bFn q + 1) ≼ K := hb_K.add (BigOLe.const 1 K)
  have hL1 : (fun q => (LFn q).length + 1) ≼ N := hL_len.add (BigOLe.const 1 N)
  have hM1 : (fun q => cM * (W q + 1) + 1) ≼ W :=
    ⟨cM + 1, fun q => by have := Nat.succ_pos (W q); nlinarith⟩
  have hU : (fun q => (encNat (bFn q)).length + cM * (W q + 1) + 1) ≼ W := hb_enc.add hM1
  have hT_enc : (fun q => (encIn q).length) ≼
      fun q => scaledPolyBox (ET q) (K q) (N q) (W q) D :=
    hEnc.trans (BigOLe.of_le fun _ => Nat.le_add_right _ _)
  have hmul_term : (fun q => (bFn q + 1) *
      (((LFn q).length + 1) * ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds + 1)) ≼
      fun q => scaledPolyBox (ET q) (K q) (N q) (W q) D := by
    obtain ⟨cB, hcB⟩ := hB1
    obtain ⟨cL, hcL⟩ := hL1
    obtain ⟨cU, hcU⟩ := hU
    refine ⟨cB * (cL * cU ^ ds + 1), fun q => ?_⟩
    have hp : ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds ≤ cU ^ ds * (W q + 1) ^ D :=
      ((Nat.pow_le_pow_left (hcU q) ds).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have hin : ((LFn q).length + 1) * ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds + 1 ≤
        (cL * cU ^ ds + 1) * ((N q + 1) * (W q + 1) ^ D + 1) := by
      have h1 : ((LFn q).length + 1) * ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds ≤
          (cL * cU ^ ds) * ((N q + 1) * (W q + 1) ^ D) :=
        (Nat.mul_le_mul (hcL q) hp).trans_eq (by ring)
      have h2 : (cL * cU ^ ds + 1) * ((N q + 1) * (W q + 1) ^ D + 1) =
          (cL * cU ^ ds) * ((N q + 1) * (W q + 1) ^ D) + cL * cU ^ ds +
            (N q + 1) * (W q + 1) ^ D + 1 := by ring
      omega
    calc _ ≤ (cB * (K q + 1)) * ((cL * cU ^ ds + 1) * ((N q + 1) * (W q + 1) ^ D + 1)) :=
          Nat.mul_le_mul (hcB q) hin
      _ = (cB * (cL * cU ^ ds + 1)) * ((K q + 1) * ((N q + 1) * (W q + 1) ^ D + 1)) := by ring
      _ ≤ (cB * (cL * cU ^ ds + 1)) * (scaledPolyBox (ET q) (K q) (N q) (W q) D + 1) :=
          Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  exact ⟨D, hD1, hsort_raw.weaken
    (((hT_enc.add (scaledPolyBox_exp_le (by omega))).add
      (scaledPolyBox_exp_le (by omega))).add hmul_term)
    ((((linearPolyBox_exp_le (by omega)).add
      (linearPolyBox_exp_le (by omega))).add
      (BigOLe.mul_linearPolyBox hL1 hM1 hD1)).add
      (BigOLe.pow_linearPolyBox (d₁ := ds) hU (by omega)))⟩

/-- `radixSortLSB` on a `linearPolyBox`-bounded list whose key width `bFn` is `O(W + 1)` stays
inside `linearPolyBox`. -/
theorem computableInO_radixSortLSB_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encItem : α ↪ List Bool}
    {ET ES N W : ι → ℕ} {db dL : ℕ}
    {bFn : ι → ℕ} {LFn : ι → List (List Bool × α)}
    (hb : ComputableInOWithOutput bFn encIn encNat
      (fun q => linearPolyBox (ET q) (N q) (W q) db)
      (fun q => linearPolyBox (ES q) (N q) (W q) db))
    (hL : ComputableInOWithOutput LFn encIn (encRadixList encItem)
      (fun q => linearPolyBox (ET q) (N q) (W q) dL)
      (fun q => linearPolyBox (ES q) (N q) (W q) dL))
    (hEnc : (fun q => (encIn q).length) ≼ ET)
    (hb_le : bFn ≼ W)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ r ∈ LFn q, (encProd encBits encItem r).length ≤ c * (W q + 1)) :
    ∃ d, 1 ≤ d ∧ ComputableInOWithOutput (fun q => radixSortLSB (bFn q) (LFn q))
      encIn (encRadixList encItem)
      (fun q => linearPolyBox (ET q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨D, hD1, hsort⟩ := computableInO_radixSortLSB_scaledBox (K := W)
    hb.to_scaledPolyBox hL.to_scaledPolyBox
    hEnc hb_le ((BigOLe.of_le fun q => length_encNat_le_self (bFn q)).trans hb_le) hL_len hL_mem
  refine ⟨D + 1, by omega, hsort.weaken ?_ (linearPolyBox_exp_le (Nat.le_succ D))⟩
  refine ⟨2, fun q => ?_⟩
  have h1 : (W q + 1) * ((N q + 1) * (W q + 1) ^ D) = (N q + 1) * (W q + 1) ^ (D + 1) := by
    rw [pow_succ]; ring
  have h2 : W q + 1 ≤ (N q + 1) * (W q + 1) ^ (D + 1) :=
    (Nat.le_self_pow (by omega) (W q + 1)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  dsimp only [scaledPolyBox, linearPolyBox]
  rw [Nat.mul_add, Nat.mul_one, h1]
  omega

/-! ### 7. Batched index and key gather via tagged LSB radix sort -/

section Gather

/-- Payload carried by each tagged item during `gatherByKey`: distinguishes data entries
(`isQuery = false`, tag `2 * idx`) from query entries (`isQuery = true`, tag `2 * idx + 1`). -/
private structure GatherPayload (α : Type*) where
  isQuery : Bool
  idx : ℕ
  val : α
  pos : ℕ
  deriving DecidableEq

private enc_structure encGatherPayload (α : Type) (encα : α ↪ List Bool) : GatherPayload α where
  isQuery : encBool, idx : encNat, val : encα, pos : encNat

private theorem length_encGatherPayload_le {α : Type} (encα : α ↪ List Bool)
    (p : GatherPayload α) :
    (encGatherPayload α encα p).length ≤
      2 * (encNat p.idx).length + 2 * (encα p.val).length + (encNat p.pos).length + 7 := by
  enc_len [encGatherPayload_apply, encGatherPayloadFields]

/-- Streaming scan state for resolving query items against preceding data items in `gatherByKey`.
-/
private structure GatherScanState (α : Type*) where
  hasVal : Bool
  curIdx : ℕ
  curVal : α
  deriving DecidableEq

private enc_structure encGatherScanState (α : Type) (encα : α ↪ List Bool) :
    GatherScanState α where
  hasVal : encBool, curIdx : encNat, curVal : encα

private theorem length_encGatherScanState_le {α : Type} (encα : α ↪ List Bool)
    (s : GatherScanState α) :
    (encGatherScanState α encα s).length ≤
      2 * (encNat s.curIdx).length + (encα s.curVal).length + 6 := by
  enc_len [encGatherScanState_apply, encGatherScanStateFields]

/-- Tag query indices with odd keys `true :: Nat.bits idx` (`2 * idx + 1`) and their sequential
positions starting at `pos`. -/
private def tagQueriesFrom {α : Type*} (default : α) :
    ℕ → List ℕ → List (List Bool × GatherPayload α)
  | _, [] => []
  | pos, idx :: rest =>
    (true :: Nat.bits idx, ⟨true, idx, default, pos⟩) :: tagQueriesFrom default (pos + 1) rest

/-- Pair each entry of a list with its sequential index starting at `pos`. -/
private def indexEntriesFrom {α : Type*} : ℕ → List α → List (ℕ × α)
  | _, [] => []
  | pos, v :: rest => (pos, v) :: indexEntriesFrom (pos + 1) rest

private def gatherScanNext {α : Type*} (st : GatherScanState α)
    (item : List Bool × GatherPayload α) : GatherScanState α :=
  let p := item.2
  if p.isQuery then st else ⟨true, p.idx, p.val⟩

private def gatherScanEmit {α : Type*} (default : α) (st : GatherScanState α)
    (item : List Bool × GatherPayload α) : List (List Bool × α) :=
  let p := item.2
  if p.isQuery then
    [(Nat.bits p.pos, if st.hasVal && (st.curIdx == p.idx) then st.curVal else default)]
  else
    []

private def gatherScan {α : Type*} (default : α) :
    GatherScanState α → List (List Bool × GatherPayload α) → List (List Bool × α)
  | _, [] => []
  | st, item :: rest =>
    gatherScanEmit default st item ++ gatherScan default (gatherScanNext st item) rest

private def gatherAnswered {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) : List (List Bool × α) :=
  let dataItems : List (List Bool × GatherPayload α) :=
    data.map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
  let queryItems := tagQueriesFrom default 0 queries
  gatherScan default ⟨false, 0, default⟩ (radixSortLSB (b + 1) (dataItems ++ queryItems))

/-- Keyed batched lookup via LSB radix sort (tags `2 * idx` for data, `2 * idx + 1` for queries)
followed by a single streaming scan and position re-sort. When `data` has unique keys `< 2 ^ b`
and every query index is `< 2 ^ b`, returns the looked-up value for each query in query order
(falling back to `default` for missing keys). -/
def gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) : List α :=
  (radixSortLSB queries.length.size (gatherAnswered b default data queries)).map Prod.snd

/-- Indexed array gather via `gatherByKey`: looks up `table.getD idx default` for every
`idx ∈ queries` in quasi-linear native `MultiTapeTM` time when `table.length ≤ 2 ^ b` and every
`idx ∈ queries` satisfies `idx < 2 ^ b`. -/
def gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) : List α :=
  gatherByKey b default (indexEntriesFrom 0 table) queries

/-! #### Unconditional structural, length, and membership laws -/

private theorem tagQueriesFrom_eq_map_zipIdx {α : Type*} (default : α) (pos : ℕ)
    (queries : List ℕ) :
    tagQueriesFrom default pos queries =
      (queries.zipIdx pos).map fun q => (true :: Nat.bits q.1, ⟨true, q.1, default, q.2⟩) := by
  induction queries generalizing pos with
  | nil => rfl
  | cons idx rest ih =>
    simp only [tagQueriesFrom, List.zipIdx_cons, List.map_cons, ih]

private theorem indexEntriesFrom_eq_zipIdx {α : Type*} (pos : ℕ) (table : List α) :
    indexEntriesFrom pos table = (table.zipIdx pos).map Prod.swap := by
  induction table generalizing pos with
  | nil => rfl
  | cons v rest ih =>
    simp only [indexEntriesFrom, List.zipIdx_cons, List.map_cons, Prod.swap_prod_mk, ih]

private theorem gatherScan_mem_bounds {α : Type*} (default : α)
    (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α)) :
    (gatherScan default st₀ l).length ≤ l.length ∧
      ∀ p ∈ gatherScan default st₀ l,
        (∃ item ∈ l, p.1 = Nat.bits item.2.pos) ∧
        (p.2 = default ∨ p.2 = st₀.curVal ∨ ∃ item ∈ l, p.2 = item.2.val) := by
  induction l generalizing st₀ with
  | nil => simp [gatherScan]
  | cons a t ih =>
    obtain ⟨hl, hm⟩ := ih (gatherScanNext st₀ a)
    unfold gatherScan
    cases hq : a.2.isQuery
    · simp only [gatherScanEmit, hq, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.length_cons]
      refine ⟨hl.trans (Nat.le_succ _), fun p hp => ?_⟩
      obtain ⟨⟨it, hit, h1⟩, hv⟩ := hm p hp
      refine ⟨⟨it, List.mem_cons_of_mem _ hit, h1⟩, ?_⟩
      rcases hv with hv_eq | hst | ⟨it', hit', hv_eq⟩
      · exact Or.inl hv_eq
      · simp only [gatherScanNext, hq, Bool.false_eq_true, ↓reduceIte] at hst
        exact Or.inr (Or.inr ⟨a, List.mem_cons_self .., hst⟩)
      · exact Or.inr (Or.inr ⟨it', List.mem_cons_of_mem _ hit', hv_eq⟩)
    · simp only [gatherScanEmit, hq, ↓reduceIte, List.singleton_append, List.length_cons]
      refine ⟨Nat.succ_le_succ hl, fun p hp => ?_⟩
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · refine ⟨⟨a, List.mem_cons_self .., rfl⟩, ?_⟩
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · obtain ⟨⟨it, hit, h1⟩, hv⟩ := hm p hp'
        simp only [gatherScanNext, hq, ↓reduceIte] at hv
        exact ⟨⟨it, List.mem_cons_of_mem _ hit, h1⟩,
          hv.imp id (Or.imp id fun ⟨it', hit', hv_eq⟩ => ⟨it', List.mem_cons_of_mem _ hit', hv_eq⟩)⟩

private theorem length_gatherScan {α : Type*} (default : α) (st : GatherScanState α)
    (items : List (List Bool × GatherPayload α)) :
    (gatherScan default st items).length = items.countP (fun item => item.2.isQuery) := by
  induction items generalizing st with
  | nil => rfl
  | cons item rest ih =>
    rw [gatherScan, List.length_append, ih, List.countP_cons]
    by_cases hq : item.2.isQuery <;> simp [gatherScanEmit, hq, Nat.add_comm]

/-- Unconditionally, `gatherByKey` outputs one answer per query. -/
theorem length_gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) :
    (gatherByKey b default data queries).length = queries.length := by
  unfold gatherByKey gatherAnswered
  rw [List.length_map, (perm_radixSortLSB queries.length.size _).length_eq, length_gatherScan,
    (perm_radixSortLSB (b + 1) _).countP_eq, List.countP_append,
    List.countP_eq_zero.2 fun _ ha => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
      exact Bool.false_ne_true,
    Nat.zero_add, tagQueriesFrom_eq_map_zipIdx, List.countP_map]
  change (queries.zipIdx 0).countP (fun _ => true) = queries.length
  rw [List.countP_eq_length.2 (fun _ _ => rfl), List.length_zipIdx]

/-- Unconditionally, `gatherByIndex` outputs one answer per query. -/
theorem length_gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) :
    (gatherByIndex b default table queries).length = queries.length := by
  rw [gatherByIndex, length_gatherByKey]

/-- On an empty query list, `gatherByKey` unconditionally returns `[]`. -/
theorem gatherByKey_nil {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α)) :
    gatherByKey b default data [] = [] :=
  List.eq_nil_of_length_eq_zero (length_gatherByKey b default data [])

/-- On an empty query list, `gatherByIndex` unconditionally returns `[]`. -/
theorem gatherByIndex_nil {α : Type*} (b : ℕ) (default : α) (table : List α) :
    gatherByIndex b default table [] = [] :=
  List.eq_nil_of_length_eq_zero (length_gatherByIndex b default table [])

/-- Every element returned by `gatherByKey` is either `default` or a value stored in `data`. -/
theorem mem_gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) {y : α} (hy : y ∈ gatherByKey b default data queries) :
    y = default ∨ ∃ p ∈ data, p.2 = y := by
  unfold gatherByKey gatherAnswered at hy
  rw [List.mem_map] at hy
  obtain ⟨⟨_, v⟩, hp_mem, rfl⟩ := hy
  rw [(perm_radixSortLSB queries.length.size _).mem_iff] at hp_mem
  obtain ⟨_, hval⟩ := (gatherScan_mem_bounds default ⟨false, 0, default⟩ _).2 _ hp_mem
  rcases hval with rfl | rfl | ⟨it, hit, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rw [(perm_radixSortLSB (b + 1) _).mem_iff, List.mem_append, List.mem_map,
      tagQueriesFrom_eq_map_zipIdx, List.mem_map] at hit
    rcases hit with ⟨p, hp_data, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inr ⟨p, hp_data, rfl⟩
    · exact Or.inl rfl

/-- Every element returned by `gatherByIndex` is either `default` or an entry of `table`. -/
theorem mem_gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) {y : α} (hy : y ∈ gatherByIndex b default table queries) :
    y = default ∨ y ∈ table := by
  unfold gatherByIndex at hy
  rcases mem_gatherByKey b default (indexEntriesFrom 0 table) queries hy with
    rfl | ⟨p, hp, rfl⟩
  · exact Or.inl rfl
  · rw [indexEntriesFrom_eq_zipIdx, List.mem_map] at hp
    obtain ⟨⟨v, _⟩, hv, rfl⟩ := hp
    exact Or.inr (List.fst_mem_of_mem_zipIdx hv)

/-- On an empty data table, `gatherByKey` unconditionally returns `queries.length` copies of
`default` regardless of `b` or query magnitudes. -/
theorem gatherByKey_nil_data {α : Type*} (b : ℕ) (default : α) (queries : List ℕ) :
    gatherByKey b default [] queries = List.replicate queries.length default :=
  List.eq_replicate_iff.2 ⟨length_gatherByKey b default [] queries, fun _ hy =>
    (mem_gatherByKey b default [] queries hy).elim id fun ⟨_, hmem, _⟩ => by cases hmem⟩

/-- On an empty table, `gatherByIndex` unconditionally returns `queries.length` copies of
`default` regardless of `b` or query magnitudes. -/
theorem gatherByIndex_nil_table {α : Type*} (b : ℕ) (default : α) (queries : List ℕ) :
    gatherByIndex b default [] queries = List.replicate queries.length default := by
  rw [gatherByIndex, indexEntriesFrom, gatherByKey_nil_data]

/-! #### Functional correctness (`gatherByKey_eq`, `gatherByIndex_eq`) -/

private theorem length_tagQueriesFrom {α : Type*} (default : α) (pos : ℕ) (queries : List ℕ) :
    (tagQueriesFrom default pos queries).length = queries.length := by
  induction queries generalizing pos with
  | nil => rfl
  | cons _ _ ih => simp only [tagQueriesFrom, List.length_cons, ih]

private theorem length_indexEntriesFrom {α : Type*} (pos : ℕ) (table : List α) :
    (indexEntriesFrom pos table).length = table.length := by
  induction table generalizing pos with
  | nil => rfl
  | cons _ _ ih => simp only [indexEntriesFrom, List.length_cons, ih]

private theorem gatherScan_append {α : Type*} (default : α) (st : GatherScanState α)
    (l₁ l₂ : List (List Bool × GatherPayload α)) :
    gatherScan default st (l₁ ++ l₂) =
      gatherScan default st l₁ ++ gatherScan default (l₁.foldl gatherScanNext st) l₂ := by
  induction l₁ generalizing st with
  | nil => simp [gatherScan]
  | cons a t ih =>
    simp only [List.cons_append, gatherScan, List.foldl_cons, ih, List.append_assoc]

private theorem gatherScan_queries {α : Type*} (default : α) (st : GatherScanState α)
    (i : ℕ) (qs : List (List Bool × GatherPayload α))
    (hqs : ∀ item ∈ qs, item.2.isQuery = true ∧ item.2.idx = i) :
    qs.foldl gatherScanNext st = st ∧
      gatherScan default st qs =
        qs.map fun item =>
          (Nat.bits item.2.pos, if st.hasVal && (st.curIdx == i) then st.curVal else default) := by
  induction qs with
  | nil => simp [gatherScan]
  | cons a t ih =>
    obtain ⟨hq, hi⟩ := hqs a (List.mem_cons_self ..)
    have ht := ih fun item hmem => hqs item (List.mem_cons_of_mem _ hmem)
    have hnext : gatherScanNext st a = st := by simp [gatherScanNext, hq]
    have hemit : gatherScanEmit default st a =
        [(Nat.bits a.2.pos, if st.hasVal && (st.curIdx == i) then st.curVal else default)] := by
      simp [gatherScanEmit, hq, hi]
    exact ⟨by simp only [List.foldl_cons, hnext, ht.1],
      by simp only [gatherScan, hemit, hnext, List.singleton_append, List.map_cons, ht.2]⟩

private theorem filter_unique_of_nodup_fst {α : Type*} (data : List (ℕ × α))
    (hnodup : (data.map Prod.fst).Nodup) (i : ℕ) :
    (data.find? fun p => p.1 == i) = none ∧ data.filter (fun p => p.1 == i) = [] ∨
      ∃ v, (data.find? fun p => p.1 == i) = some (i, v) ∧
        data.filter (fun p => p.1 == i) = [(i, v)] := by
  induction data with
  | nil => left; simp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_tl⟩ := hnodup
    rcases hd with ⟨k, v⟩
    by_cases hki : k = i
    · subst hki
      right
      refine ⟨v, by simp, ?_⟩
      have htl_nil : tl.filter (fun p => p.1 == k) = [] :=
        List.filter_eq_nil_iff.2 fun p hp => by
          simp only [beq_iff_eq]
          intro hpk
          exact hnotmem (List.mem_map.2 ⟨p, hp, hpk⟩)
      simp [htl_nil]
    · have hbeq : (k == i) = false := beq_false_of_ne hki
      simp only [List.find?_cons, hbeq, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih hnodup_tl

/-- Correctness of `gatherByKey`: when `data` has unique keys `< 2 ^ b` and every query index is
`< 2 ^ b`, `gatherByKey` returns the lookup value for each query in query order (with `default`
for missing keys). -/
theorem gatherByKey_eq {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) (hnodup : (data.map Prod.fst).Nodup)
    (hd : ∀ p ∈ data, p.1 < 2 ^ b) (hq : ∀ idx ∈ queries, idx < 2 ^ b) :
    gatherByKey b default data queries =
      queries.map fun idx => (data.find? fun p => p.1 == idx).elim default Prod.snd := by
  let lookup (idx : ℕ) : α := (data.find? fun p => p.1 == idx).elim default Prod.snd
  let dataItems : List (List Bool × GatherPayload α) :=
    data.map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
  let queryItems := tagQueriesFrom default 0 queries
  let bucketD (i : ℕ) := dataItems.filter fun item => item.2.idx == i
  let bucketQ (i : ℕ) := queryItems.filter fun item => item.2.idx == i
  have hsorted : radixSortLSB (b + 1) (dataItems ++ queryItems) =
      (List.range (2 ^ b)).flatMap fun i => bucketD i ++ bucketQ i := by
    refine radixSortLSB_interleaved_even_odd (b + 1) dataItems queryItems
      (fun item => item.2.idx) (fun item => item.2.idx) ?_ ?_
    · intro item hmem
      obtain ⟨⟨idx, v⟩, hdv, rfl⟩ := List.mem_map.mp hmem
      simp [evalBits_cons, evalBits_bits b idx (hd (idx, v) hdv)]
    · intro item hmem
      dsimp only [queryItems] at hmem
      rw [tagQueriesFrom_eq_map_zipIdx] at hmem
      obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := List.mem_map.mp hmem
      have hidx : idx ∈ queries := List.fst_mem_of_mem_zipIdx hzip
      simp [evalBits_cons, evalBits_bits b idx (hq idx hidx)]
  have hbucketQ_eq (i : ℕ) : bucketQ i =
      (queries.zipIdx.filter fun p => p.1 == i).map fun p =>
        (true :: Nat.bits p.1, ⟨true, p.1, default, p.2⟩) := by
    dsimp only [bucketQ, queryItems]
    rw [tagQueriesFrom_eq_map_zipIdx, List.filter_map]
    rfl
  have hscan_prefix : ∀ K,
      let stK := ((List.range K).flatMap fun i => bucketD i ++ bucketQ i).foldl
        gatherScanNext ⟨false, 0, default⟩
      (stK.hasVal = true → stK.curIdx < K) ∧
      gatherScan default ⟨false, 0, default⟩
        ((List.range K).flatMap fun i => bucketD i ++ bucketQ i) =
      (List.range K).flatMap fun i =>
        (queries.zipIdx.filter fun p => p.1 == i).map fun p => (Nat.bits p.2, lookup i) := by
    intro K
    induction K with
    | zero => simp [gatherScan]
    | succ K ih =>
      obtain ⟨hstK, hscanK⟩ := ih
      set stK := ((List.range K).flatMap fun i => bucketD i ++ bucketQ i).foldl
        gatherScanNext ⟨false, 0, default⟩
      have hqsK := gatherScan_queries default ((bucketD K).foldl gatherScanNext stK) K (bucketQ K)
        fun item hmem => by
          rw [hbucketQ_eq] at hmem
          obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := List.mem_map.mp hmem
          exact ⟨rfl, eq_of_beq (List.mem_filter.mp hzip).2⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.foldl_append, List.foldl_append, gatherScan_append, hscanK,
        gatherScan_append]
      dsimp only at hstK ⊢
      change ((((bucketQ K).foldl gatherScanNext ((bucketD K).foldl gatherScanNext stK)).hasVal =
        true → ((bucketQ K).foldl gatherScanNext ((bucketD K).foldl gatherScanNext stK)).curIdx <
          K + 1) ∧ _)
      rw [hqsK.1, hqsK.2]
      have hbd_eq : bucketD K =
          (data.filter fun p => p.1 == K).map
            fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩) := by
        dsimp only [bucketD, dataItems]; rw [List.filter_map]; rfl
      rcases filter_unique_of_nodup_fst data hnodup K with ⟨hfind, hnil⟩ | ⟨v, hfind, hsingle⟩
      · have hd_nil : bucketD K = [] := by rw [hbd_eq, hnil]; rfl
        have hlu : lookup K = default := by simp [lookup, hfind]
        have hfalse : (stK.hasVal && (stK.curIdx == K)) = false := by
          cases hh : stK.hasVal
          · rfl
          · simp [Nat.ne_of_lt (hstK hh)]
        refine ⟨fun hh => by
          rw [hd_nil, List.foldl_nil] at hh ⊢
          exact (hstK hh).trans (Nat.lt_succ_self K), ?_⟩
        rw [hd_nil, List.foldl_nil, gatherScan, List.nil_append, hfalse, hlu, hbucketQ_eq,
          List.map_map]
        rfl
      · have hd_s : bucketD K = [(false :: Nat.bits K, ⟨false, K, v, 0⟩)] := by
          rw [hbd_eq, hsingle]; rfl
        have hlu : lookup K = v := by simp [lookup, hfind]
        have hst' : (bucketD K).foldl gatherScanNext stK = ⟨true, K, v⟩ := by
          rw [hd_s]; simp [gatherScanNext]
        have hscan_d : gatherScan default stK (bucketD K) = [] := by
          rw [hd_s]; simp [gatherScan, gatherScanEmit]
        refine ⟨fun _ => by rw [hst']; exact Nat.lt_succ_self K, ?_⟩
        rw [hscan_d, List.nil_append, hst', hlu, hbucketQ_eq, List.map_map]
        simp
  change (radixSortLSB queries.length.size
    (gatherScan default ⟨false, 0, default⟩ (radixSortLSB (b + 1) (dataItems ++ queryItems)))).map
      Prod.snd = _
  rw [hsorted, (hscan_prefix (2 ^ b)).2]
  exact radixSortLSB_reassemble_zipIdx queries id lookup (2 ^ b) queries.length.size hq
    (Nat.lt_size_self _).le

/-- Correctness of `gatherByIndex`: when `table.length ≤ 2 ^ b` and every query index is `< 2 ^ b`,
`gatherByIndex b default table queries = queries.map (fun idx => table.getD idx default)`. -/
theorem gatherByIndex_eq {α : Type*} (b : ℕ) (default : α) (table : List α) (queries : List ℕ)
    (ht : table.length ≤ 2 ^ b) (hq : ∀ idx ∈ queries, idx < 2 ^ b) :
    gatherByIndex b default table queries = queries.map fun idx => table.getD idx default := by
  unfold gatherByIndex
  have hfst : ((indexEntriesFrom 0 table).map Prod.fst) = List.range table.length := by
    rw [indexEntriesFrom_eq_zipIdx, List.map_map]
    exact List.ext_getElem (by simp) fun j _ _ => by simp
  have hnodup : ((indexEntriesFrom 0 table).map Prod.fst).Nodup := hfst ▸ List.nodup_range
  have hd : ∀ p ∈ indexEntriesFrom 0 table, p.1 < 2 ^ b := fun p hp =>
    (List.mem_range.1 (hfst ▸ List.mem_map.2 ⟨p, hp, rfl⟩)).trans_le ht
  rw [gatherByKey_eq b default _ queries hnodup hd hq]
  refine List.map_congr_left fun idx _ => ?_
  rw [indexEntriesFrom_eq_zipIdx, ← List.head?_filter, List.filter_map]
  have hflt : table.zipIdx.filter ((fun p : ℕ × α => p.1 == idx) ∘ Prod.swap) =
      if h : idx < table.length then [(table[idx]'h, idx)] else [] :=
    List.zipIdx_filter_snd_beq table idx
  rw [hflt]
  by_cases hlt : idx < table.length
  · simp [hlt, List.getD_eq_getElem?_getD]
  · simp [hlt, List.getD_eq_getElem?_getD]

/-! #### Native `MultiTapeTM` complexity (`computableInO_gatherByKey` & `..._gatherByIndex`) -/

private theorem tagQueriesFrom_streamEmit {α : Type} (encα : α ↪ List Bool) (default : α)
    (pos : ℕ) (queries : List ℕ) :
    encList (encProd encBits (encGatherPayload α encα)) (tagQueriesFrom default pos queries) =
      streamEmit (fun q : ℕ × ℕ => q.1 + 1)
        (fun q : ℕ × ℕ => encList (encProd encBits (encGatherPayload α encα))
          [(true :: Nat.bits q.2, ⟨true, q.2, default, q.1⟩)]) pos queries := by
  induction queries generalizing pos with
  | nil => rfl
  | cons idx rest ih =>
    simp only [tagQueriesFrom, streamEmit, encList_cons, encList_nil, List.append_nil, ih]

private theorem computableInO_streamIdx_fromZero {α β : Type} (encα : α ↪ List Bool)
    (encβ : β ↪ List Bool) (g : ℕ × List α → List β)
    (hemit : ComputableInPolyTime (fun q : ℕ × α => g (q.1, [q.2]))
      (encProd encNat encα) (encList encβ))
    (hstream : ∀ q : ℕ × List α, encList encβ (g q) =
      streamEmit (fun r : ℕ × α => r.1 + 1) (fun r => encList encβ (g (r.1, [r.2]))) q.1 q.2)
    (hout : (fun L : List α => (encList encβ (g (0, L))).length) ≼
      fun L => (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1)) :
    ∃ d, ComputableInOWithOutput (fun L : List α => g (0, L)) (encList encα) (encList encβ)
      (fun L => (encList encα L).length +
        (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1) ^ d)
      (fun L => (encList encα L).length +
        (L.length.size + listMax (fun v => (encα v).length) L + 1) ^ d +
        (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1)) := by
  have hnext : ComputableInPolyTime (fun q : ℕ × α => q.1 + 1) (encProd encNat encα) encNat :=
    binary_add' (fst encNat encα) (const 1)
  exact ComputableInOWithOutput.streamFold_const (encA := encα) (encS := encNat) (encB := encβ)
    (0 : ℕ) hnext hemit (g := fun L => g (0, L)) (fun L => hstream (0, L))
    (lMax := fun L => L.length.size + listMax (fun v => (encα v).length) L)
    (B := fun L => (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1)) 1
    (fun L j _ => by
      have hs : streamState 0 (fun r : ℕ × α => r.1 + 1) L j ≤ L.length := by simp [streamState]
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size hs).trans (by omega))
    (fun L j hj => by
      have := le_listMax (f := fun v => (encα v).length) (List.getElem_mem hj); omega)
    hout

private theorem computableInO_tagQueriesFrom {α : Type} (encα : α ↪ List Bool) (default : α) :
    ∃ d, ComputableInOWithOutput (fun queries : List ℕ => tagQueriesFrom default 0 queries)
      (encList encNat) (encList (encProd encBits (encGatherPayload α encα)))
      (fun Q => (encList encNat Q).length +
        (Q.length + 1) * (Q.length.size + listMax (fun q => (encNat q).length) Q + 1) ^ d)
      (fun Q => (encList encNat Q).length +
        (Q.length.size + listMax (fun q => (encNat q).length) Q + 1) ^ d +
        (Q.length + 1) * (Q.length.size + listMax (fun q => (encNat q).length) Q + 1)) := by
  have hbits : ComputableInPolyTime (fun q : ℕ × ℕ => true :: Nat.bits q.2)
      (encProd encNat encNat) encBits :=
    bitsAppend (const [true]) ((snd encNat encNat).of_enc_eq fun _ => rfl)
  have hpay : ComputableInPolyTime
      (fun q : ℕ × ℕ => (⟨true, q.2, default, q.1⟩ : GatherPayload α))
      (encProd encNat encNat) (encGatherPayload α encα) := by fun_prop
  let cDef := (encα default).length
  exact computableInO_streamIdx_fromZero encNat (encProd encBits (encGatherPayload α encα))
    (fun q => tagQueriesFrom default q.1 q.2)
    (((hbits.prod hpay).cons' (const [])).of_enc_eq fun _ => rfl)
    (fun q => tagQueriesFrom_streamEmit encα default q.1 q.2)
    ⟨4 * cDef + 24, fun Q => by
      set M := listMax (fun idx => (encNat idx).length) Q
      have hmem : ∀ item ∈ tagQueriesFrom default 0 Q,
          (encProd encBits (encGatherPayload α encα) item).length ≤
            4 * M + Q.length.size + 2 * cDef + 10 := by
        intro item hmem
        rw [tagQueriesFrom_eq_map_zipIdx, List.mem_map] at hmem
        obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := hmem
        have hidx : (encNat idx).length ≤ M :=
          le_listMax (f := fun idx => (encNat idx).length) (List.fst_mem_of_mem_zipIdx hzip)
        have hpos : (encNat pos).length ≤ Q.length.size := by
          rw [length_encNat_eq_size]
          have := List.snd_lt_of_mem_zipIdx hzip
          exact Nat.size_le_size (by omega)
        have hpay_le := length_encGatherPayload_le encα ⟨true, idx, default, pos⟩
        dsimp only at hpay_le
        enc_len [← encNat_apply]
      exact encList_length_le_mul_succ _ (length_tagQueriesFrom default 0 Q).le hmem (by
        have : 0 ≤ cDef * (Q.length.size + M) := Nat.zero_le _
        nlinarith)⟩

private theorem indexEntriesFrom_streamEmit {α : Type} (encα : α ↪ List Bool)
    (pos : ℕ) (table : List α) :
    encList (encProd encNat encα) (indexEntriesFrom pos table) =
      streamEmit (fun q : ℕ × α => q.1 + 1)
        (fun q : ℕ × α => encList (encProd encNat encα) [(q.1, q.2)]) pos table := by
  induction table generalizing pos with
  | nil => rfl
  | cons v rest ih =>
    simp only [indexEntriesFrom, streamEmit, encList_cons, encList_nil, List.append_nil, ih]

private theorem computableInO_indexEntriesFrom {α : Type} (encα : α ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (fun table : List α => indexEntriesFrom 0 table)
      (encList encα) (encList (encProd encNat encα))
      (fun T => (encList encα T).length +
        (T.length + 1) * (T.length.size + listMax (fun v => (encα v).length) T + 1) ^ d)
      (fun T => (encList encα T).length +
        (T.length.size + listMax (fun v => (encα v).length) T + 1) ^ d +
        (T.length + 1) * (T.length.size + listMax (fun v => (encα v).length) T + 1)) :=
  computableInO_streamIdx_fromZero encα (encProd encNat encα)
    (fun q => indexEntriesFrom q.1 q.2)
    ((id'.cons' (const [])).of_enc_eq fun _ => rfl)
    (fun q => indexEntriesFrom_streamEmit encα q.1 q.2)
    ⟨6, fun T => by
      set M := listMax (fun v => (encα v).length) T
      have hmem : ∀ p ∈ indexEntriesFrom 0 T,
          (encProd encNat encα p).length ≤ 2 * T.length.size + M + 1 := by
        intro p hp
        rw [indexEntriesFrom_eq_zipIdx, List.mem_map] at hp
        obtain ⟨⟨v, pos⟩, hzip, rfl⟩ := hp
        have hv : (encα v).length ≤ M :=
          le_listMax (f := fun v => (encα v).length) (List.fst_mem_of_mem_zipIdx hzip)
        have hpos : (encNat pos).length ≤ T.length.size := by
          rw [length_encNat_eq_size]
          have := List.snd_lt_of_mem_zipIdx hzip
          exact Nat.size_le_size (by omega)
        enc_len [Prod.swap_prod_mk]
      exact encList_length_le_mul_succ _ (length_indexEntriesFrom 0 T).le hmem (by omega)⟩

private theorem gatherScan_streamEmit {α : Type} (encα : α ↪ List Bool) (default : α)
    (st : GatherScanState α) (L : List (List Bool × GatherPayload α)) :
    encList (encProd encBits encα) (gatherScan default st L) =
      streamEmit (fun q : GatherScanState α × (List Bool × GatherPayload α) =>
          gatherScanNext q.1 q.2)
        (fun q => encList (encProd encBits encα) (gatherScanEmit default q.1 q.2)) st L := by
  induction L generalizing st with
  | nil => rfl
  | cons a t ih =>
    simp only [gatherScan, encList_append, streamEmit, ih]

private theorem computableInO_gatherScan {α : Type} (encα : α ↪ List Bool) (default : α) :
    ∃ d, ComputableInOWithOutput
      (fun L : List (List Bool × GatherPayload α) => gatherScan default ⟨false, 0, default⟩ L)
      (encList (encProd encBits (encGatherPayload α encα))) (encList (encProd encBits encα))
      (fun L => (encList (encProd encBits (encGatherPayload α encα)) L).length +
        (L.length + 1) *
          (listMax (fun p => (encProd encBits (encGatherPayload α encα) p).length) L + 1) ^ d)
      (fun L => (encList (encProd encBits (encGatherPayload α encα)) L).length +
        (listMax (fun p => (encProd encBits (encGatherPayload α encα) p).length) L + 1) ^ d +
        (L.length + 1) *
          (listMax (fun p => (encProd encBits (encGatherPayload α encα) p).length) L + 1)) := by
  let encItem := encProd encBits (encGatherPayload α encα)
  let encS := encGatherScanState α encα
  have hnext : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) => gatherScanNext q.1 q.2)
      (encProd encS encItem) encS := by
    unfold gatherScanNext; fun_prop
  have hemit : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) => gatherScanEmit default q.1 q.2)
      (encProd encS encItem) (encList (encProd encBits encα)) := by
    unfold gatherScanEmit
    have hcmp : ComputableInPolyTime
        (fun q : GatherScanState α × (List Bool × GatherPayload α) => q.1.curIdx == q.2.2.idx)
        (encProd encS encItem) encBool :=
      (decide_eq' (encB := encNat) (left := fun q => q.1.curIdx) (right := fun q => q.2.2.idx)
        (by fun_prop) (by fun_prop)).of_enc_eq fun q =>
        congrArg encBool (by by_cases h : q.1.curIdx = q.2.2.idx <;> simp [h])
    have hval : ComputableInPolyTime
        (fun q : GatherScanState α × (List Bool × GatherPayload α) =>
          if q.1.hasVal && (q.1.curIdx == q.2.2.idx) then q.1.curVal else default)
        (encProd encS encItem) encα :=
      (bool_and' (by fun_prop) hcmp).ite (by fun_prop) (const default)
    have hbits : ComputableInPolyTime
        (fun q : GatherScanState α × (List Bool × GatherPayload α) => Nat.bits q.2.2.pos)
        (encProd encS encItem) encBits :=
      (by fun_prop : ComputableInPolyTime
        (fun q : GatherScanState α × (List Bool × GatherPayload α) => q.2.2.pos)
        (encProd encS encItem) encNat).of_enc_eq fun _ => rfl
    exact (by fun_prop : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) => q.2.2.isQuery)
      (encProd encS encItem) encBool).ite ((hbits.prod hval).cons' (const [])) (const [])
  let cDef := (encα default).length
  have hfield_le (a : List Bool × GatherPayload α) :
      (encNat a.2.idx).length ≤ (encItem a).length ∧
      (encα a.2.val).length ≤ (encItem a).length ∧
      (encNat a.2.pos).length ≤ (encItem a).length := by
    enc_len [encItem, encGatherPayload_apply, encGatherPayloadFields]
  have hfold_le : ∀ (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α)) (K : ℕ),
      (encS st₀).length ≤ (3 + cDef + 6) * (K + 1) →
      (∀ item ∈ l, (encItem item).length ≤ K) →
      (encS (l.foldl gatherScanNext st₀)).length ≤ (3 + cDef + 6) * (K + 1) := by
    intro st₀ l K hst0 hl
    induction l generalizing st₀ with
    | nil => exact hst0
    | cons a t ih =>
      refine ih _ ?_ fun x hx => hl x (List.mem_cons_of_mem _ hx)
      unfold gatherScanNext
      cases hq : a.2.isQuery
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have ha := hl a (List.mem_cons_self ..)
        obtain ⟨hi, hv, _⟩ := hfield_le a
        have hle := length_encGatherScanState_le encα ⟨true, a.2.idx, a.2.val⟩
        dsimp only [encS] at hle ⊢
        nlinarith
      · simp only [hq, ↓reduceIte]; exact hst0
  have hst0_len : (encS ⟨false, 0, default⟩).length ≤ cDef + 6 := by
    have h := length_encGatherScanState_le encα ⟨false, 0, default⟩
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    dsimp only [encS] at h ⊢
    omega
  exact ComputableInOWithOutput.streamFold_const (encA := encItem) (encS := encS)
    (encB := encProd encBits encα) ⟨false, 0, default⟩ hnext hemit
    (g := fun L => gatherScan default ⟨false, 0, default⟩ L)
    (gatherScan_streamEmit encα default ⟨false, 0, default⟩)
    (lMax := fun L => listMax (fun p => (encItem p).length) L)
    (B := fun L => (L.length + 1) * (listMax (fun p => (encItem p).length) L + 1))
    (3 + cDef + 6)
    (fun L j _ => by
      change (encS ((L.take j).foldl gatherScanNext ⟨false, 0, default⟩)).length ≤ _
      exact hfold_le _ (L.take j) (listMax (fun p => (encItem p).length) L) (by nlinarith)
        fun x hx => le_listMax (f := fun p => (encItem p).length) (List.mem_of_mem_take hx))
    (fun L j hj => by
      have := le_listMax (f := fun p => (encItem p).length) (List.getElem_mem hj); nlinarith)
    ⟨6 + 2 * cDef + 4, fun L => by
      set M := listMax (fun p => (encItem p).length) L
      obtain ⟨hl, hm⟩ := gatherScan_mem_bounds default ⟨false, 0, default⟩ L
      have hmem : ∀ r ∈ gatherScan default ⟨false, 0, default⟩ L,
          (encProd encBits encα r).length ≤ 3 * M + cDef + 1 := by
        intro r hr
        obtain ⟨⟨it, hit, hr1⟩, hv⟩ := hm r hr
        have hpos : (encBits r.1).length ≤ M := by
          have hf := (hfield_le it).2.2
          have hm := le_listMax (f := fun p => (encItem p).length) hit
          rw [hr1]
          exact hf.trans hm
        have hval : (encα r.2).length ≤ M + cDef := by
          rcases hv with hr2 | hr2 | ⟨it', hit', hr2⟩
          · rw [hr2]
            exact Nat.le_add_left _ _
          · rw [hr2]
            exact Nat.le_add_left _ _
          · have hf := (hfield_le it').2.1
            have hm := le_listMax (f := fun p => (encItem p).length) hit'
            rw [hr2]
            omega
        enc_len at hpos ⊢
      exact encList_length_le_mul_succ _ hl hmem (by nlinarith)⟩

private theorem gatherComb_item_bounds {α : Type} (encα : α ↪ List Bool) (default : α)
    {data : List (ℕ × α)} {queries : List ℕ} {M : ℕ}
    (hMD : ∀ p ∈ data, (encNat p.1).length ≤ M ∧ (encα p.2).length ≤ M)
    (hMQ : ∀ q ∈ queries, (encNat q).length ≤ M)
    {item : List Bool × GatherPayload α}
    (hmem : item ∈ (data.map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)) ++
      tagQueriesFrom default 0 queries) :
    (encBits item.1).length ≤ M + 1 ∧
    (encNat item.2.idx).length ≤ M ∧
    (encα item.2.val).length ≤ M + (encα default).length ∧
    (encNat item.2.pos).length ≤ queries.length.size := by
  rcases List.mem_append.mp hmem with hd | hq
  · obtain ⟨⟨idx, v⟩, hdv, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hi, hv⟩ := hMD (idx, v) hdv
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    have hbits : (encBits (false :: Nat.bits idx)).length = (encNat idx).length + 1 := by
      simp [encBits_apply, encNat_apply]
    exact ⟨hbits.le.trans (Nat.add_le_add_right hi 1), hi, hv.trans (Nat.le_add_right _ _),
      h0.le.trans (Nat.zero_le _)⟩
  · rw [tagQueriesFrom_eq_map_zipIdx] at hq
    obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := List.mem_map.mp hq
    have hi := hMQ idx (List.fst_mem_of_mem_zipIdx hzip)
    have hpos : (encNat pos).length ≤ queries.length.size := by
      rw [length_encNat_eq_size]
      exact Nat.size_le_size (Nat.le_of_lt (by simpa using List.snd_lt_of_mem_zipIdx hzip))
    have hbits : (encBits (true :: Nat.bits idx)).length = (encNat idx).length + 1 := by
      simp [encBits_apply, encNat_apply]
    exact ⟨hbits.le.trans (by omega), hi, Nat.le_add_left _ _, hpos⟩

private theorem computableInO_gatherByKey_answered {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {data : γ → List (ℕ × α)} {queries : γ → List ℕ}
    {Tb Sb TD SD TQ SQ : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (hdata : ComputableInOWithOutput data encIn (encList (encProd encNat encα)) TD SD)
    (hqueries : ComputableInOWithOutput queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMD : ∀ x, ∀ p ∈ data x, (encNat p.1).length ≤ M x ∧ (encα p.2).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => gatherAnswered (b x) default (data x) (queries x))
      encIn (encRadixList encα)
      (fun x => scaledPolyBox ((encIn x).length + Tb x + TD x + TQ x)
        (b x + (queries x).length.size) ((data x).length + (queries x).length)
        ((encNat (b x)).length + (queries x).length.size + M x) d)
      (fun x => linearPolyBox ((encIn x).length + Sb x + SD x + SQ x)
        ((data x).length + (queries x).length)
        ((encNat (b x)).length + (queries x).length.size + M x) d) := by
  let encItem := encProd encBits (encGatherPayload α encα)
  let cDef := (encα default).length
  let BT (x : γ) := (encIn x).length + Tb x + TD x + TQ x
  let BS (x : γ) := (encIn x).length + Sb x + SD x + SQ x
  let K (x : γ) := b x + (queries x).length.size
  let N (x : γ) := (data x).length + (queries x).length
  let W (x : γ) := (encNat (b x)).length + (queries x).length.size + M x
  let combFn (x : γ) :=
    ((data x).map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)) ++
      tagQueriesFrom default 0 (queries x)
  have hmkData : ComputableInPolyTime
      (fun p : ℕ × α => (false :: Nat.bits p.1, (⟨false, p.1, p.2, 0⟩ : GatherPayload α)))
      (encProd encNat encα) encItem :=
    (bitsAppend (const [false]) ((fst encNat encα).of_enc_eq fun _ => rfl)).prod (by fun_prop)
  have hdata_box : ComputableInOWithOutput data encIn (encList (encProd encNat encα))
      (fun x => linearPolyBox (BT x) (N x) (W x) 1)
      (fun x => linearPolyBox (BS x) (N x) (W x) 1) :=
    hdata.weaken (BigOLe.le_linearPolyBox_base fun _ => le_add_of_le_left (Nat.le_add_left _ _))
      (BigOLe.le_linearPolyBox_base fun _ => le_add_of_le_left (Nat.le_add_left _ _))
  obtain ⟨d_dm, hdm⟩ := computableInO_streamMap_box hdata_box hmkData
    (BigOLe.of_le fun x => Nat.le_add_right _ _)
    ⟨3, fun x p hp => by
      obtain ⟨h1, h2⟩ := hMD x p hp
      enc_len [W]⟩
  obtain ⟨d_tq, htq_raw⟩ := computableInO_tagQueriesFrom encα default
  have htq :
    ComputableInOWithOutput (fun x => tagQueriesFrom default 0 (queries x)) encIn (encList encItem)
      (fun x => linearPolyBox (BT x) (N x) (W x) (max d_tq 1))
      (fun x => linearPolyBox (BS x) (N x) (W x) (max d_tq 1)) := by
    have hq_box (E : γ → ℕ) := BigOLe.streamIdx_bounds_box (E := E) (N := N) (W := W) encNat
      (fun _ => Nat.le_add_left _ _) (fun _ => le_add_of_le_left (Nat.le_add_left _ _))
      (fun x q hq => (hMQ x q hq).trans (Nat.le_add_left _ _))
      (le_max_left d_tq 1) (le_max_right d_tq 1)
    exact (htq_raw.comp hqueries).weaken
      ((BigOLe.le_linearPolyBox_base fun _ => Nat.le_add_left _ _).add (hq_box BT).1)
      ((BigOLe.le_linearPolyBox_base fun _ => Nat.le_add_left _ _).add (hq_box BS).2)
  have hM1 : ∀ x, ∀ item ∈ combFn x, (encItem item).length ≤ (2 * cDef + 18) * (W x + 1) := by
    intro x item hmem
    obtain ⟨hbits, hi, hv, hpos⟩ := gatherComb_item_bounds encα default (hMD x) (hMQ x) hmem
    have hpay := length_encGatherPayload_le encα item.2
    have hprod := length_encProd encBits (encGatherPayload α encα) item
    dsimp only [encItem, W, cDef] at *
    nlinarith
  have hlen_comb (x : γ) : (combFn x).length = N x := by
    simp [combFn, length_tagQueriesFrom, N]
  have hb1 : ComputableInOWithOutput (fun x => b x + 1) encIn encNat
      (fun x => scaledPolyBox (BT x) (K x) (N x) (W x) 2)
      (fun x => linearPolyBox (BS x) (N x) (W x) 2) := by
    have hWb : (fun x => (encNat (b x)).length + 1) ≼ W :=
      (BigOLe.of_le fun _ => le_add_of_le_left (Nat.le_add_right _ _)).add (BigOLe.const 1 W)
    exact ((ComputableInOWithOutput.natSucc.comp hb).weaken
      ((BigOLe.le_linearPolyBox_base fun _ =>
        le_add_of_le_left (le_add_of_le_left (Nat.le_add_left _ _))).add
        (BigOLe.pow_linearPolyBox hWb le_rfl))
      ((BigOLe.le_linearPolyBox_base fun _ =>
        le_add_of_le_left (le_add_of_le_left (Nat.le_add_left _ _))).add
        (BigOLe.width_linearPolyBox hWb (by decide)))).to_scaledPolyBox
  obtain ⟨d_rs1, _, hrs1⟩ := computableInO_radixSortLSB_scaledBox hb1
    (computableInO_append_box hdm htq).to_scaledPolyBox
    (BigOLe.of_le fun _ => le_add_of_le_left (le_add_of_le_left (Nat.le_add_right _ _)))
    ((BigOLe.of_le fun _ => Nat.le_add_right _ _).add (BigOLe.const 1 K))
    ⟨2, fun x => by
      have hb1_len : (encNat (b x + 1)).length ≤ (encNat (b x)).length + 1 := by
        rw [length_encNat_eq_size, length_encNat_eq_size, Nat.size_le]
        have := Nat.lt_size_self (b x)
        rw [pow_succ]
        omega
      dsimp only [W]
      omega⟩
    (BigOLe.of_le fun x => (hlen_comb x).le) ⟨2 * cDef + 18, hM1⟩
  obtain ⟨d_sc, hsc⟩ := computableInO_gatherScan encα default
  let D := max (max d_rs1 d_sc) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpost (E : γ → ℕ) := BigOLe.radixSortLSB_streamPost_box (E := E) (N := N) (W := W)
    (k := fun x => b x + 1) (d₁ := d_sc) (encGatherPayload α encα)
    (fun x => (hlen_comb x).le) hM1 (by omega) hD1
  exact ⟨D, ((hsc.comp hrs1).of_enc_eq
    (g := fun x => gatherAnswered (b x) default (data x) (queries x)) fun _ => rfl).weaken
    ((scaledPolyBox_exp_le (by omega)).add (hpost BT).1.to_scaledPolyBox)
    ((linearPolyBox_exp_le (by omega)).add (hpost BS).2)⟩

/-- Native `MultiTapeTM` complexity of `gatherByKey`: quasi-linear in `|data| + |queries|` times
the key bit-widths and a polynomial in `|enc b|`, `|queries|.size`, and max entry encoding
length `M`. -/
theorem computableInO_gatherByKey {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {data : γ → List (ℕ × α)} {queries : γ → List ℕ}
    {Tb Sb TD SD TQ SQ : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (hdata : ComputableInOWithOutput data encIn (encList (encProd encNat encα)) TD SD)
    (hqueries : ComputableInOWithOutput queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMD : ∀ x, ∀ p ∈ data x, (encNat p.1).length ≤ M x ∧ (encα p.2).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => gatherByKey (b x) default (data x) (queries x))
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TD x + TQ x +
        (b x + (queries x).length.size + 1) *
          (((data x).length + (queries x).length + 1) *
            ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d + 1))
      (fun x => (encIn x).length + Sb x + SD x + SQ x +
        ((data x).length + (queries x).length + 1) *
          ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d) := by
  let cDef := (encα default).length
  let BT (x : γ) := (encIn x).length + Tb x + TD x + TQ x
  let BS (x : γ) := (encIn x).length + Sb x + SD x + SQ x
  let K (x : γ) := b x + (queries x).length.size
  let N (x : γ) := (data x).length + (queries x).length
  let W (x : γ) := (encNat (b x)).length + (queries x).length.size + M x
  let sortedFn (x : γ) := radixSortLSB (b x + 1)
    (((data x).map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)) ++
      tagQueriesFrom default 0 (queries x))
  let ansFn (x : γ) := gatherAnswered (b x) default (data x) (queries x)
  obtain ⟨_, hans⟩ := computableInO_gatherByKey_answered default hb hdata hqueries hMD hMQ
  obtain ⟨_, _, hszDeg⟩ := (unary_to_binary.comp binary_size).exists_degree
  have hqLen : ComputableInOWithOutput (fun x => (queries x).length) encIn encNat
      (fun x => linearPolyBox (BT x) (N x) (W x) 1)
      (fun x => linearPolyBox (BS x) (N x) (W x) 1) := by
    have henc (E : γ → ℕ) := BigOLe.encList_linearPolyBox (e := E) (N := N) (W := W) encNat
      (BigOLe.of_le fun _ => Nat.le_add_left _ _)
      ⟨1, fun x q hq =>
        ((hMQ x q hq).trans (Nat.le_add_left _ _)).trans
          (by simpa only [one_mul] using Nat.le_succ (W x))⟩ le_rfl
    exact ((ComputableInOWithOutput.listLengthBin encNat).comp hqueries).weaken
      ((BigOLe.le_linearPolyBox_base fun _ => Nat.le_add_left _ _).add (henc BT))
      ((BigOLe.le_linearPolyBox_base fun _ => Nat.le_add_left _ _).add (henc BS))
  have hqSize := (computableInO_comp_polyBox hqLen hszDeg.inO
    ((BigOLe.of_le fun x =>
      (length_encNat_eq_size _).le.trans (le_add_of_le_left (Nat.le_add_left _ _))).add
      (BigOLe.const 1 W))).to_scaledPolyBox (K := K)
  have hlen_ans (x : γ) : (ansFn x).length ≤ N x :=
    (gatherScan_mem_bounds default ⟨false, 0, default⟩ (sortedFn x)).1.trans_eq
      ((perm_radixSortLSB _ _).length_eq.trans (by simp [length_tagQueriesFrom, N]))
  have hM2 : ∀ x, ∀ r ∈ ansFn x, (encProd encBits encα r).length ≤ (cDef + 6) * (W x + 1) := by
    intro x r hr
    obtain ⟨⟨it, hit, hr1⟩, hv⟩ :=
      (gatherScan_mem_bounds default ⟨false, 0, default⟩ (sortedFn x)).2 r hr
    have hbd {item} (hm : item ∈ sortedFn x) :=
      gatherComb_item_bounds encα default (hMD x) (hMQ x) ((perm_radixSortLSB _ _).mem_iff.mp hm)
    have hpos_le : (encBits r.1).length ≤ (queries x).length.size := hr1 ▸ (hbd hit).2.2.2
    have hval_le : (encα r.2).length ≤ M x + cDef := by
      rcases hv with h | h | ⟨it', hit', h⟩
      · rw [h]
        exact Nat.le_add_left _ _
      · rw [h]
        exact Nat.le_add_left _ _
      · rw [h]
        exact (hbd hit').2.2.1
    rw [length_encProd]
    dsimp only [W]
    nlinarith
  obtain ⟨d_rs2, _, hrs2⟩ := computableInO_radixSortLSB_scaledBox hqSize hans
    (BigOLe.of_le fun _ => le_add_of_le_left (le_add_of_le_left (Nat.le_add_right _ _)))
    (BigOLe.of_le fun _ => Nat.le_add_left _ _)
    (BigOLe.of_le fun x =>
      (length_encNat_le_self _).trans (le_add_of_le_left (Nat.le_add_left _ _)))
    (BigOLe.of_le hlen_ans) ⟨cDef + 6, hM2⟩
  obtain ⟨d_snd, hsnd⟩ := ComputableInOWithOutput.streamMap (f := Prod.snd) (snd encBits encα)
  let D := max (max d_rs2 d_snd) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hR_step (E : γ → ℕ) := (BigOLe.radixSortLSB_streamPost_box (E := E) (N := N) (W := W)
    (k := fun x => (queries x).length.size) (d₁ := d_snd) encα
    hlen_ans hM2 (by omega) hD1).1
  exact ⟨D, ((hsnd.comp hrs2).of_enc_eq
    (g := fun x => gatherByKey (b x) default (data x) (queries x)) fun _ => rfl).weaken
    ((scaledPolyBox_exp_le (by omega)).add (hR_step BT).to_scaledPolyBox)
    ((linearPolyBox_exp_le (by omega)).add (hR_step BS))⟩

/-- Native `MultiTapeTM` complexity of `gatherByIndex`: quasi-linear in `|table| + |queries|`
times the index bit-widths and a polynomial in `|enc b|`, `(|table| + |queries|).size`, and max
entry encoding length `M`. -/
theorem computableInO_gatherByIndex {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {table : γ → List α} {queries : γ → List ℕ}
    {Tb Sb TT ST TQ SQ : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (htable : ComputableInOWithOutput table encIn (encList encα) TT ST)
    (hqueries : ComputableInOWithOutput queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMT : ∀ x, ∀ v ∈ table x, (encα v).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => gatherByIndex (b x) default (table x) (queries x))
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TT x + TQ x +
        (b x + ((table x).length + (queries x).length).size + 1) *
          (((table x).length + (queries x).length + 1) *
            ((encNat (b x)).length + ((table x).length + (queries x).length).size + M x + 1) ^ d +
            1))
      (fun x => (encIn x).length + Sb x + ST x + SQ x +
        ((table x).length + (queries x).length + 1) *
          ((encNat (b x)).length + ((table x).length + (queries x).length).size +
            M x + 1) ^ d) := by
  obtain ⟨di, hidx⟩ := computableInO_indexEntriesFrom encα
  have hdata := hidx.comp htable
  let N (x : γ) := (table x).length + (queries x).length
  let W (x : γ) := (encNat (b x)).length + (N x).size + M x
  let M' (x : γ) : ℕ := M x + (N x).size
  have hMD : ∀ x, ∀ p ∈ indexEntriesFrom 0 (table x),
      (encNat p.1).length ≤ M' x ∧ (encα p.2).length ≤ M' x := by
    intro x p hp
    rw [indexEntriesFrom_eq_zipIdx, List.mem_map] at hp
    obtain ⟨⟨v, pos⟩, hzip, rfl⟩ := hp
    refine ⟨?_, (hMT x v (List.fst_mem_of_mem_zipIdx hzip)).trans (Nat.le_add_right _ _)⟩
    rw [Prod.swap_prod_mk, length_encNat_eq_size]
    have hpos := List.snd_lt_of_mem_zipIdx hzip
    exact (Nat.size_le_size (by dsimp only [N]; omega : pos ≤ N x)).trans (Nat.le_add_left _ _)
  obtain ⟨dk, hk⟩ := computableInO_gatherByKey default hb hdata hqueries (M := M') hMD
    (fun x q hq => (hMQ x q hq).trans (Nat.le_add_right _ _))
  let D := max di dk + 1
  have hD1 : 1 ≤ D := by omega
  let BT (x : γ) := (encIn x).length + Tb x + TT x + TQ x
  let BS (x : γ) := (encIn x).length + Sb x + ST x + SQ x
  let K (x : γ) := b x + (N x).size
  let TgtT (x : γ) := scaledPolyBox (BT x) (K x) (N x) (W x) D
  let TgtS (x : γ) := linearPolyBox (BS x) (N x) (W x) D
  have ht_box (E : γ → ℕ) := BigOLe.streamIdx_bounds_box (E := E) (N := N) (W := W) (d₁ := di) encα
    (fun _ => Nat.le_add_right _ _)
    (fun x => (Nat.size_le_size (Nat.le_add_right _ _ : (table x).length ≤ N x)).trans
      (le_add_of_le_left (Nat.le_add_left _ _)))
    (fun x v hv => (hMT x v hv).trans (Nat.le_add_left _ _)) (by omega) hD1
  have hM'_u : (fun x => (encNat (b x)).length + (queries x).length.size + M' x + 1) ≼ W :=
    ⟨2, fun x => by
      have hqs : (queries x).length.size ≤ (N x).size := Nat.size_le_size (Nat.le_add_left _ _)
      dsimp only [M', W]
      omega⟩
  have hBT (f : γ → ℕ) (hf : ∀ x, f x ≤ BT x) : f ≼ TgtT :=
    (BigOLe.le_linearPolyBox_base hf).to_scaledPolyBox
  refine ⟨D, (hk.of_enc_eq
    (g := fun x => gatherByIndex (b x) default (table x) (queries x)) fun _ => rfl).weaken ?_ ?_⟩
  · have hdk_full : (fun x => (b x + (queries x).length.size + 1) *
        (((indexEntriesFrom 0 (table x)).length + (queries x).length + 1) *
          ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk + 1)) ≼ TgtT := by
      refine ⟨2 ^ dk, fun x => ?_⟩
      have hqs : (queries x).length.size ≤ (N x).size := Nat.size_le_size (Nat.le_add_left _ _)
      have hpw : ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk ≤
          2 ^ dk * (W x + 1) ^ D :=
        ((Nat.pow_le_pow_left (by dsimp only [M', W]; omega :
            (encNat (b x)).length + (queries x).length.size + M' x + 1 ≤ 2 * (W x + 1))
          dk).trans_eq (Nat.mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      have hin : (N x + 1) * ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk + 1 ≤
          2 ^ dk * ((N x + 1) * (W x + 1) ^ D + 1) := by
        have h1 : (N x + 1) * ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk ≤
            2 ^ dk * ((N x + 1) * (W x + 1) ^ D) :=
          (Nat.mul_le_mul_left _ hpw).trans_eq (by ring)
        have h2 : 1 ≤ 2 ^ dk := Nat.one_le_pow _ _ (by decide)
        nlinarith
      dsimp only
      rw [length_indexEntriesFrom]
      calc _ ≤ (K x + 1) * (2 ^ dk * ((N x + 1) * (W x + 1) ^ D + 1)) :=
            Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left hqs _) 1) hin
        _ = 2 ^ dk * ((K x + 1) * ((N x + 1) * (W x + 1) ^ D + 1)) := by ring
        _ ≤ 2 ^ dk * (TgtT x + 1) :=
            Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_succ _))
    exact ((((hBT (fun x => (encIn x).length) fun _ =>
          le_add_of_le_left (le_add_of_le_left (Nat.le_add_right _ _))).add
        (hBT Tb fun _ => le_add_of_le_left (le_add_of_le_left (Nat.le_add_left _ _)))).add
        ((hBT TT fun _ => le_add_of_le_left (Nat.le_add_left _ _)).add
          (ht_box BT).1.to_scaledPolyBox)).add
        (hBT TQ fun _ => Nat.le_add_left _ _)).add hdk_full
  · have hdk_s : (fun x => ((indexEntriesFrom 0 (table x)).length + (queries x).length + 1) *
        ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk) ≼ TgtS :=
      BigOLe.mul_pow_linearPolyBox
        ⟨1, fun x => by
          dsimp only [N]
          rw [length_indexEntriesFrom]
          omega⟩ hM'_u (by omega)
    have hBS (f : γ → ℕ) (hf : ∀ x, f x ≤ BS x) : f ≼ TgtS := BigOLe.le_linearPolyBox_base hf
    exact ((((hBS (fun x => (encIn x).length) fun _ =>
          le_add_of_le_left (le_add_of_le_left (Nat.le_add_right _ _))).add
        (hBS Sb fun _ => le_add_of_le_left (le_add_of_le_left (Nat.le_add_left _ _)))).add
        ((hBS ST fun _ => le_add_of_le_left (Nat.le_add_left _ _)).add (ht_box BS).2)).add
        (hBS SQ fun _ => Nat.le_add_left _ _)).add hdk_s

end Gather

end Turing.MultiTapeTM
