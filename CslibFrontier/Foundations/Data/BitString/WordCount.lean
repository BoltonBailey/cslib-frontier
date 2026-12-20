/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.PiLex
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort

/-!
# Counting words

Counting the words `List.ofFn v`, for `v : Fin n → Bool`, that pass a test: the counting arguments
of parity and counting classes, which count accepted certificates. A word of length `m + n` is a
prefix of length `m` followed by a word of length `n`
(`Cslib.BitString.card_filter_ofFn_add`); a word of length `n + 1` is a first bit followed by a
word of length `n` (`Cslib.BitString.card_filter_ofFn_succ`); a word of `T` rows of `B` bits
whose rows pass independent tests is counted by a product
(`Cslib.BitString.card_filter_listRows_all`). Exactly one word has no bit `true`, and exactly one
has no bit `false` (`Cslib.BitString.card_filter_not_any`, `Cslib.BitString.card_filter_all`).

The lexicographic order on words of equal length (`Cslib.BitString.wordLt`) is the order of
`Lex (Fin n → Bool)` (`Cslib.BitString.wordLt_ofFn_iff`), so strictly increasing lists of words
represent sets of words.

## Main definitions

* `Cslib.BitString.wordLt`: the lexicographic order on words of equal length.

## Main results

* `Cslib.BitString.card_filter_binaryValue_lt`: exact counts below a binary threshold.
* `Cslib.BitString.card_filter_ofFn_add`, `Cslib.BitString.card_filter_ofFn_succ`: counting
  words by a prefix or by their first bit.
* `Cslib.BitString.sum_ofFn_first_true`: counting nonzero words by their first true bit.
* `Cslib.BitString.card_filter_take`: counting words by a condition on a prefix.
* `Cslib.BitString.card_filter_take_drop`: independent prefix/suffix tests give a product.
* `Cslib.BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le`: a quarter of failures leaves
  two thirds of successes.
* `Cslib.BitString.card_filter_forall_block`,
  `Cslib.BitString.two_pow_mul_card_filter_forall_block_le`: independent blocks all satisfying a
  predicate are counted by a power, so half-density per block gives `2 ^ (-k)` density over `k`
  blocks.
* `Cslib.BitString.card_filter_card_filter_block_le`: counting words by how many blocks pass a
  test, as tuples of blocks.
* `Cslib.BitString.two_pow_mul_card_filter_card_filter_block_le`: majority votes of `12 e` blocks
  err on at most a `2 ^ (-e)` fraction.
* `Cslib.BitString.five_mul_card_filter_card_filter_block_le`: at advantage `1 / q`, majority votes
  of `2 q ^ 2` blocks err on at most a fifth of the words.
* `Cslib.BitString.card_filter_listRows_all`: counting words by a condition on each row.
* `Cslib.BitString.not_any_ofFn_eq_true_iff`, `Cslib.BitString.card_filter_not_any`,
  `Cslib.BitString.card_filter_all`: the constant words.
* `Cslib.BitString.ofFn_decide_lt`: the unary word of `k` bits `true` among `K`.
* `Cslib.BitString.wordLt_ofFn_iff`: `wordLt` is the lexicographic order.
* `Cslib.BitString.odd_prod_iff`, `Cslib.BitString.odd_one_add_prod_one_add`: parity of products
  and the parity form of a disjunction.
* `Cslib.BitString.card_filter_forall_apply_mem`: counting functions with restricted values on an
  injective family of points.
* `Cslib.BitString.two_pow_mul_card_filter_exists_le`: union bound for random strings.
* `Cslib.BitString.sum_range_neg_two_pow_mul_choose`,
  `Cslib.BitString.sum_range_neg_two_pow_mul_choose_zmod`: the parity of `c` from binomial
  coefficients, over `ℤ` and modulo `2 ^ K`.
* `Cslib.BitString.card_filter_strictMono`, `Cslib.BitString.strictMono_of_lt_succ`: strictly
  increasing tuples count subsets.
-/

@[expose] public section

namespace Cslib.BitString

open Finset

/-! ### Counting words -/

/-- Sum a weight over words by separating a fixed-width prefix and suffix. -/
theorem sum_ofFn_append {A : Type*} [AddCommMonoid A] (n m : ℕ) (F : List Bool → A) :
    (∑ z : BitString (n + m), F (List.ofFn z)) =
      ∑ u : BitString n, ∑ v : BitString m, F (List.ofFn u ++ List.ofFn v) := by
  rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
  change (∑ u : BitString n, ∑ v : BitString m, F (List.ofFn (Fin.append u v))) = _
  simp only [List.ofFn_fin_append]

/-- **Counting words by their prefixes**: the words of length `m + n` are the words `u ++ w`
with `u` of length `m` and `w` of length `n`. -/
theorem card_filter_ofFn_add (m n : ℕ) (g : List Bool → List Bool → Prop)
    [∀ u w, Decidable (g u w)] :
    (univ.filter fun v : Fin (m + n) → Bool =>
      g ((List.ofFn v).take m) ((List.ofFn v).drop m)).card =
      ∑ u : Fin m → Bool,
        (univ.filter fun w : Fin n → Bool => g (List.ofFn u) (List.ofFn w)).card := by
  simpa only [card_filter, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn] using
    sum_ofFn_append m n (fun w => if g (w.take m) (w.drop m) then 1 else 0)

/-- **Counting words by a prefix.** For `k ≤ K`, the words of `K` bits whose prefix of length `k`
satisfies `g` are `2 ^ (K - k)` times as many as the words of `k` bits satisfying `g`. -/
theorem card_filter_take {k K : ℕ} (h : k ≤ K) (g : List Bool → Prop) [DecidablePred g] :
    #{r : Fin K → Bool | g ((List.ofFn r).take k)} =
      2 ^ (K - k) * #{r : Fin k → Bool | g (List.ofFn r)} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [card_filter_ofFn_add k j fun u _ => g u, Nat.add_sub_cancel_left, card_filter, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : g (List.ofFn u) <;> simp [hu]

/-- Counting words of length `m` by a condition on their first `a` bits and a condition on the
remaining bits gives the product of the two counts. -/
theorem card_filter_take_drop {m a : ℕ} (h : a ≤ m) (P Q : List Bool → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (Finset.univ.filter fun r : Fin m → Bool =>
      P ((List.ofFn r).take a) ∧ Q ((List.ofFn r).drop a)).card =
      (Finset.univ.filter fun u : Fin a → Bool => P (List.ofFn u)).card *
        (Finset.univ.filter fun v : Fin (m - a) → Bool => Q (List.ofFn v)).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [BitString.card_filter_ofFn_add a k (fun u v => P u ∧ Q v), Nat.add_sub_cancel_left]
  simp only [Finset.card_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by by_cases hu : P (List.ofFn u) <;> simp [hu]

/-- **Error at most `1 / 4` is error at most `1 / 3`**: if at most a quarter of the strings of `m`
bits fail `g`, at least two thirds of them satisfy it. -/
theorem two_mul_two_pow_le_of_four_mul_card_filter_not_le {m : ℕ}
    (g : BitString m → Prop) [DecidablePred g] (h : 4 * #{r | ¬g r} ≤ 2 ^ m) :
    2 * 2 ^ m ≤ 3 * #{r | g r} := by
  have hsum : #{r | g r} + #{r | ¬g r} = 2 ^ m := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  omega

/-- **Counting words whose blocks all satisfy `g`.** The number of words `x : BitString (k * m)`
for which every block `block x i` (`i : Fin k`) satisfies `g` is the `k`-th power of the number
of `m`-bit strings satisfying `g`. -/
theorem card_filter_forall_block (k m : ℕ) (g : BitString m → Prop) [DecidablePred g] :
    #{x : BitString (k * m) | ∀ i : Fin k, g (block x i)} = #{s : BitString m | g s} ^ k := by
  rw [← Fintype.card_piFinset_const]
  refine card_equiv blocksEquiv fun x => ?_
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, blocksEquiv_apply]

/-- **Independent-block half-density bound.** If at most half of the `m`-bit strings satisfy `g`,
then at most a `2 ^ (-k)` fraction of the `k`-block strings `x : BitString (k * m)` have every
block satisfying `g`. -/
theorem two_pow_mul_card_filter_forall_block_le {k m : ℕ} (g : BitString m → Prop)
    [DecidablePred g] (hg : 2 * #{s : BitString m | g s} ≤ 2 ^ m) :
    2 ^ k * #{x : BitString (k * m) | ∀ i : Fin k, g (block x i)} ≤ 2 ^ (k * m) := by
  rw [card_filter_forall_block, ← mul_pow]
  exact (Nat.pow_le_pow_left hg k).trans_eq (by rw [← pow_mul, Nat.mul_comm])

/-- **Counting words by how many blocks satisfy `g`**: along `blocksEquiv`, the words of `k` blocks
of `m` bits with at most `R` blocks satisfying `g` correspond to the `k`-tuples of `m`-bit strings
with at most `R` entries satisfying `g`. -/
theorem card_filter_card_filter_block_le (k m R : ℕ) (g : BitString m → Prop) [DecidablePred g] :
    #{x : BitString (k * m) | #{i | g (block x i)} ≤ R} =
      #{ω : Fin k → BitString m | #{i | ω i ∈ univ.filter g} ≤ R} :=
  card_equiv blocksEquiv fun x => by simp

/-- **Majority votes of blocks.** If at least two thirds of the strings of `m` bits satisfy `g`,
then at most a `2 ^ (-e)` fraction of the strings of `2 R = 12 e` blocks of `m` bits have at most
`R` blocks satisfying `g`: the exponential-moment bound `Cslib.card_filter_card_filter_le_le`, with
`2 * 8 ^ 6 ≤ 9 ^ 6`. -/
theorem two_pow_mul_card_filter_card_filter_block_le {m e R : ℕ} (hR : R = 6 * e)
    (g : BitString m → Prop) [DecidablePred g] (hg : 2 * 2 ^ m ≤ 3 * #{s | g s}) :
    2 ^ e * #{x : BitString (2 * R * m) | #{i | g (block x i)} ≤ R} ≤ 2 ^ (2 * R * m) := by
  have hc := card_filter_card_filter_le_le (univ.filter g)
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hg) R
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, Nat.mul_comm m,
    ← card_filter_card_filter_block_le] at hc
  have hq : 2 ^ e * 8 ^ R ≤ 9 ^ R := by
    subst hR
    simp only [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := R) (by decide : 0 < 9))
  calc 9 ^ R * (2 ^ e * #{x : BitString (2 * R * m) | #{i | g (block x i)} ≤ R})
      = 2 ^ e * (9 ^ R * #{x : BitString (2 * R * m) | #{i | g (block x i)} ≤ R}) :=
        Nat.mul_left_comm ..
    _ ≤ 2 ^ e * (8 ^ R * 2 ^ (2 * R * m)) := Nat.mul_le_mul_left _ hc
    _ = 2 ^ e * 8 ^ R * 2 ^ (2 * R * m) := (Nat.mul_assoc ..).symm
    _ ≤ 9 ^ R * 2 ^ (2 * R * m) := Nat.mul_le_mul_right _ hq

/-- **Majority votes of blocks at an inverse-polynomial advantage.** If the strings of `m` bits
satisfying `g` have density at least `1 / 2 + 1 / q`, then at most a fifth of the strings of
`2 q ^ 2` blocks of `m` bits have at most `q ^ 2` blocks satisfying `g`
(`Cslib.five_mul_card_filter_card_filter_le_sq_le`). -/
theorem five_mul_card_filter_card_filter_block_le {m q : ℕ} (g : BitString m → Prop)
    [DecidablePred g] (hg : 2 * 2 ^ m ≤ q * (2 * #{s | g s} - 2 ^ m)) :
    5 * #{x : BitString (2 * q ^ 2 * m) | #{i | g (block x i)} ≤ q ^ 2} ≤
      2 ^ (2 * q ^ 2 * m) := by
  have h := five_mul_card_filter_card_filter_le_sq_le (univ.filter g)
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hg)
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, Nat.mul_comm m,
    ← card_filter_card_filter_block_le] at h

/-- Sum a weight over words by splitting on their first bit. -/
theorem sum_ofFn_succ {A : Type*} [AddCommMonoid A] (n : ℕ) (g : List Bool → A) :
    (∑ v : BitString (n + 1), g (List.ofFn v)) =
      (∑ w : BitString n, g (true :: List.ofFn w)) +
        ∑ w : BitString n, g (false :: List.ofFn w) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← e.sum_comp (fun v => g (List.ofFn v)), Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e, Fin.consEquiv]

/-- **Counting words by their first bit.** -/
theorem card_filter_ofFn_succ (n : ℕ) (g : List Bool → Prop) [DecidablePred g] :
    (univ.filter fun v : Fin (n + 1) → Bool => g (List.ofFn v)).card =
      (univ.filter fun w : Fin n → Bool => g (true :: List.ofFn w)).card +
        (univ.filter fun w : Fin n → Bool => g (false :: List.ofFn w)).card := by
  simpa only [card_filter] using sum_ofFn_succ n (fun l => if g l then 1 else 0)

/-- Summing over nonzero words by the first true bit gives weight `2 ^ j` to the level with
`j` trailing bits, since those bits can be chosen freely. -/
theorem sum_ofFn_first_true (n : ℕ) (F : ℕ → ℕ) :
    (∑ r : BitString (n + 1), if (List.ofFn r).any id then
      F (n - (List.ofFn r).idxOf true) else 0) = ∑ j ∈ range (n + 1), 2 ^ j * F j := by
  induction n with
  | zero =>
    rw [sum_ofFn_succ 0 (fun l => if l.any id then F (0 - l.idxOf true) else 0)]
    simp
  | succ n ih =>
    rw [sum_ofFn_succ (n + 1) (fun l => if l.any id then F (n + 1 - l.idxOf true) else 0)]
    simp only [List.any_cons, id_eq, Bool.true_or, Bool.false_or, ite_true, List.idxOf_cons_self,
      Nat.sub_zero, List.idxOf_cons_ne _ Bool.false_ne_true, Nat.succ_sub_succ_eq_sub, ih]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      sum_range_succ _ (n + 1), add_comm]
    norm_cast

/-- A bit string `w` has no `true` bits in `List.ofFn w` if and only if `w = 0`. -/
theorem not_any_ofFn_eq_true_iff {n : ℕ} (w : Fin n → Bool) :
    (!(List.ofFn w).any fun b => b) = true ↔ w = 0 := by
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, Bool.not_eq_true]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- Only the word of `false`s has no bit `true`. -/
theorem card_filter_not_any (n : ℕ) :
    (univ.filter fun w : Fin n → Bool => (!(List.ofFn w).any fun b => b) = true).card = 1 :=
  card_eq_one.2 ⟨0, ext fun w => by
    simp only [mem_filter, mem_univ, true_and, not_any_ofFn_eq_true_iff, mem_singleton]⟩

/-- Only the word of `true`s has all bits `true`. -/
theorem card_filter_all (n : ℕ) :
    (univ.filter fun w : Fin n → Bool => ((List.ofFn w).all fun b => b) = true).card = 1 :=
  card_eq_one.2 ⟨fun _ => true, ext fun w => by
    simp only [mem_filter, mem_univ, true_and, List.all_eq_true, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, mem_singleton, funext_iff]⟩

/-- **Counting words by rows**: the words of `T` rows of `B` bits whose `j`-th row satisfies
`g j` for every `j` are counted by the product of the counts of the rows. -/
theorem card_filter_listRows_all (T B : ℕ) (g : ℕ → List Bool → Bool) :
    (univ.filter fun v : Fin (T * B) → Bool =>
      ((listRows T B (List.ofFn v)).zipIdx.all fun p => g p.2 p.1) = true).card =
      ∏ j : Fin T, (univ.filter fun w : Fin B → Bool => g j (List.ofFn w) = true).card := by
  classical
  have hall (F : Fin T → List Bool) :
      ((List.ofFn F).zipIdx.all fun p => g p.2 p.1) = true ↔ ∀ j : Fin T, g j (F j) = true := by
    simp only [List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?, List.getElem?_ofFn]
    refine ⟨fun h j => h (F j) j (by simp), fun h w i hw => ?_⟩
    split at hw
    · exact Option.some.inj hw ▸ h ⟨i, ‹_›⟩
    · cases hw
  rw [← Fintype.card_piFinset]
  refine card_equiv blocksEquiv fun v => ?_
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, listRows_ofFn, hall,
    blocksEquiv_apply]

/-- The unary word of `k ≤ K` bits `true` followed by `false`s. -/
theorem ofFn_decide_lt {K k : ℕ} (hk : k ≤ K) :
    List.ofFn (fun i : Fin K => decide ((i : ℕ) < k)) =
      List.replicate k true ++ List.replicate (K - k) false := by
  refine List.ext_getElem (by
    simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega) fun i h₁ _ => ?_
  rw [List.getElem_ofFn]
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simpa using hik)]
    simp [hik]
  · rw [List.getElem_append_right (by simpa using hik)]
    simp [hik]

/-! ### The lexicographic order -/

/-- The lexicographic order on words of equal length: `x` is below `y` at the first position
where they differ. -/
def wordLt (x y : List Bool) : Bool :=
  (List.range x.length).any fun i =>
    ((List.range i).all fun j => x.getD j false == y.getD j false) &&
      (!x.getD i false && y.getD i false)

/-- On bit strings, `wordLt` is the lexicographic order. -/
theorem wordLt_ofFn_iff {n : ℕ} (x y : Fin n → Bool) :
    wordLt (List.ofFn x) (List.ofFn y) = true ↔ toLex x < toLex y := by
  change _ ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i
  have hlt (a b : Bool) : a < b ↔ a = false ∧ b = true := by cases a <;> cases b <;> decide
  simp only [wordLt, List.any_eq_true, List.mem_range, List.length_ofFn, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true', hlt]
  refine ⟨fun ⟨i, hi, hall, hx, hy⟩ => ⟨⟨i, hi⟩, fun j hj => ?_, ?_⟩,
    fun ⟨i, hall, hx, hy⟩ => ⟨i, i.isLt, fun j hj => ?_, ?_, ?_⟩⟩
  · simpa [List.getD_ofFn_of_lt _ (by omega : (j : ℕ) < n)] using hall j hj
  · exact ⟨by rwa [List.getD_ofFn_of_lt x hi false] at hx,
      by rwa [List.getD_ofFn_of_lt y hi false] at hy⟩
  · rw [List.getD_ofFn_of_lt x (by omega) false, List.getD_ofFn_of_lt y (by omega) false]
    exact hall ⟨j, by omega⟩ hj
  · rwa [List.getD_ofFn x i false]
  · rwa [List.getD_ofFn y i false]

/-- Among all `n`-bit words, precisely `k` represent values below `k ≤ 2^n`. -/
theorem card_filter_binaryValue_lt {n k : ℕ} (hk : k ≤ 2 ^ n) :
    (Finset.univ.filter fun w : Fin n → Bool => binaryValue (List.ofFn w) < k).card = k := by
  simpa using sum_binaryValue_lt hk (fun _ => (1 : ℕ))

/-! ### Parity, subsets, and binomial amplification -/

/-- A product of naturals is odd exactly when every factor is. -/
theorem odd_prod_iff {ι : Type*} {s : Finset ι} (f : ι → ℕ) :
    Odd (∏ j ∈ s, f j) ↔ ∀ j ∈ s, Odd (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

/-- **The parity form of a disjunction**: `1 + ∏ⱼ (1 + cⱼ)` is odd exactly when some `cⱼ` is
odd. -/
theorem odd_one_add_prod_one_add {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    Odd (1 + ∏ j, (1 + c j)) ↔ ∃ j, Odd (c j) := by
  rw [Nat.add_comm, Nat.odd_add_one, odd_prod_iff]
  simp only [mem_univ, true_imp_iff, not_forall]
  refine exists_congr fun j => ?_
  rw [Nat.add_comm, Nat.odd_add_one, not_not]

/-- The functions `s : ι → X` whose values at the `t` distinct points `f i` lie in `F`: `F` is
chosen at those points and anything elsewhere. -/
theorem card_filter_forall_apply_mem {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] {t : ℕ} (f : Fin t → ι) (hf : Function.Injective f) (F : Finset X) :
    (univ.filter fun s : ι → X => ∀ i, s (f i) ∈ F).card =
      #F ^ t * Fintype.card X ^ (Fintype.card ι - t) := by
  classical
  have h : (univ.filter fun s : ι → X => ∀ i, s (f i) ∈ F) =
      Fintype.piFinset fun j => if j ∈ Finset.image f univ then F else univ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hs j => ?_, fun hs i => ?_⟩
    · split_ifs with hj
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        exact hs i
      · exact mem_univ _
    · simpa only [Finset.mem_image_of_mem f (mem_univ i), ↓reduceIte] using hs (f i)
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ, Finset.prod_ite, Finset.prod_const,
    Finset.filter_mem_eq_inter, univ_inter, Finset.filter_not,
    Finset.card_sdiff_of_subset (subset_univ _), Finset.card_image_of_injective _ hf,
    Fintype.card_fin]

/-- **The union bound for random strings**: if each `x` of length `M` is bad for at most a
`2 ^ (-e')` fraction of the random strings, then the random strings for which some `x` is bad
are at most a `2 ^ (M - e')` fraction. -/
theorem two_pow_mul_card_filter_exists_le {R M e' : ℕ}
    {Bad : (Fin R → Bool) → (Fin M → Bool) → Prop}
    [∀ r x, Decidable (Bad r x)]
    (h : ∀ x, 2 ^ e' * (univ.filter fun r => Bad r x).card ≤ 2 ^ R) :
    2 ^ e' * (univ.filter fun r => ∃ x, Bad r x).card ≤ 2 ^ M * 2 ^ R := by
  classical
  have heq : (univ.filter fun r => ∃ x, Bad r x) =
      univ.biUnion fun x => univ.filter fun r => Bad r x :=
    ext fun _ => by simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  calc 2 ^ e' * (univ.filter fun r => ∃ x, Bad r x).card
      ≤ 2 ^ e' * ∑ x, (univ.filter fun r => Bad r x).card :=
        Nat.mul_le_mul_left _ (heq ▸ card_biUnion_le)
    _ = ∑ x : Fin M → Bool, 2 ^ e' * (univ.filter fun r => Bad r x).card := mul_sum ..
    _ ≤ ∑ _x : Fin M → Bool, 2 ^ R := sum_le_sum fun x _ => h x
    _ = 2 ^ M * 2 ^ R := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        smul_eq_mul]

/-- **The parity of `c` from the binomial expansion of `(1 - 2) ^ c`**:
`∑ i < c, (-2) ^ i * choose c (i + 1)` is `1` for odd `c` and `0` for even `c`. -/
theorem sum_range_neg_two_pow_mul_choose (c : ℕ) :
    ∑ i ∈ range c, (-2 : ℤ) ^ i * (c.choose (i + 1) : ℤ) = if Odd c then 1 else 0 := by
  induction c with
  | zero => simp only [range_zero, sum_empty, Nat.not_odd_zero, ↓reduceIte]
  | succ c ih =>
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, sum_add_distrib]
    have h₁ : ∑ i ∈ range (c + 1), (-2 : ℤ) ^ i * (c.choose i : ℤ) =
        1 + (-2 : ℤ) * ∑ i ∈ range c, (-2 : ℤ) ^ i * (c.choose (i + 1) : ℤ) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ', mul_assoc]
    have h₂ : ∑ i ∈ range (c + 1), (-2 : ℤ) ^ i * (c.choose (i + 1) : ℤ) =
        ∑ i ∈ range c, (-2 : ℤ) ^ i * (c.choose (i + 1) : ℤ) := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self c), Nat.cast_zero, mul_zero,
        add_zero]
    rw [h₁, h₂, ih]
    simp only [Nat.odd_add_one]
    split_ifs <;> omega

/-- **The parity of `c` modulo `2 ^ K`**: only the first `K` binomial terms matter. -/
theorem sum_range_neg_two_pow_mul_choose_zmod (c K : ℕ) :
    ∑ i ∈ range K, (-2 : ZMod (2 ^ K)) ^ i * (c.choose (i + 1) : ZMod (2 ^ K)) =
      if Odd c then 1 else 0 := by
  have hexact := congrArg (Int.cast : ℤ → ZMod (2 ^ K)) (sum_range_neg_two_pow_mul_choose c)
  push_cast at hexact
  rw [← hexact]
  have hK : (-2 : ZMod (2 ^ K)) ^ K = 0 := by
    have h2 : (2 : ZMod (2 ^ K)) ^ K = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ K)
    rw [neg_pow, h2, mul_zero]
  have h₁ : ∑ i ∈ range (K + c), (-2 : ZMod (2 ^ K)) ^ i * (c.choose (i + 1) : ZMod (2 ^ K)) =
      ∑ i ∈ range K, (-2 : ZMod (2 ^ K)) ^ i * (c.choose (i + 1) : ZMod (2 ^ K)) := by
    rw [sum_range_add]
    simp only [pow_add, hK, zero_mul, sum_const_zero, add_zero]
  have h₂ : ∑ i ∈ range (c + K), (-2 : ZMod (2 ^ K)) ^ i * (c.choose (i + 1) : ZMod (2 ^ K)) =
      ∑ i ∈ range c, (-2 : ZMod (2 ^ K)) ^ i * (c.choose (i + 1) : ZMod (2 ^ K)) := by
    rw [sum_range_add]
    refine add_eq_left.2 (sum_eq_zero fun x _ => ?_)
    rw [Nat.choose_eq_zero_of_lt (by omega : c < c + x + 1), Nat.cast_zero, mul_zero]
  rw [← h₁, ← h₂, Nat.add_comm]

/-- **Strictly increasing tuples count subsets**: the strictly increasing `k`-tuples of elements
of `A` are as many as the `k`-element subsets of `A`. -/
theorem card_filter_strictMono {β : Type*} [LinearOrder β] [Fintype β] (A : Finset β) (k : ℕ)
    [DecidablePred fun g : Fin k → β => StrictMono g ∧ ∀ i, g i ∈ A] :
    (univ.filter fun g : Fin k → β => StrictMono g ∧ ∀ i, g i ∈ A).card = (#A).choose k := by
  classical
  rw [← card_powersetCard]
  refine card_bij (fun g _ => univ.image g) (fun g hg => ?_) (fun g hg g' hg' h => ?_)
    (fun s hs => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hg
    exact mem_powersetCard.2 ⟨image_subset_iff.2 fun i _ => hg.2 i,
      by rw [card_image_of_injective _ hg.1.injective, card_univ, Fintype.card_fin]⟩
  · simp only [mem_filter, mem_univ, true_and] at hg hg'
    have hc : (univ.image g).card = k := by
      rw [card_image_of_injective _ hg.1.injective, card_univ, Fintype.card_fin]
    exact (orderEmbOfFin_unique hc (fun i => mem_image_of_mem g (mem_univ i)) hg.1).trans
      (orderEmbOfFin_unique hc (fun i => h ▸ mem_image_of_mem g' (mem_univ i)) hg'.1).symm
  · rw [mem_powersetCard] at hs
    exact ⟨s.orderEmbOfFin hs.2,
      mem_filter.2 ⟨mem_univ _, (s.orderEmbOfFin hs.2).strictMono,
        fun i => hs.1 (orderEmbOfFin_mem s hs.2 i)⟩,
      image_orderEmbOfFin_univ s hs.2⟩

/-- A tuple increasing at every step is strictly increasing. -/
theorem strictMono_of_lt_succ {β : Type*} [Preorder β] {k : ℕ} {g : Fin k → β}
    (h : ∀ (i : ℕ) (hi : i + 1 < k), g ⟨i, by omega⟩ < g ⟨i + 1, hi⟩) : StrictMono g := by
  cases k with
  | zero => exact fun i => i.elim0
  | succ k => exact Fin.strictMono_iff_lt_succ.2 fun i => h i (by omega)

end Cslib.BitString
