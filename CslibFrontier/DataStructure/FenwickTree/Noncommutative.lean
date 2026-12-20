/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.FenwickTree.Basic
import CslibFrontier.Foundations.Data.List.ProdSet
import Mathlib.Tactic.Group

/-!
# Prefix-cached Fenwick replacement over arbitrary groups

The array layout of a Fenwick tree does not require its aggregate to commute. Write
`P i = (s.take i).prod`. Node `m`, whose left endpoint is `b = m - lowbit m`, stores
`(P b)⁻¹ * P m`. Prefix products telescope along the downward query chain.

Replacing `s[p]` by `y` left-multiplies every later prefix by
`c = P p * y * (P (p + 1))⁻¹`. Therefore the affected node changes by
`v ↦ (P b)⁻¹ * c * P b * v`. Its left endpoint belongs to the downward query chain of
`p`, or is zero. A single cached query thus computes all conjugating prefixes needed by
the entire upward update chain.

`replaceProduct` implements this construction in the existing `FenwickTree` array type.
It computes each cached prefix product once; the same cache and node `p + 1` supply `P (p + 1)`.
The cache is a functional map built by `Function.update`; its lookup may traverse several cached
indices. This module states no machine running-time or native-memory bound.

This is a noncommutative extension of the storage layout in [Fenwick1994], pp. 328–329.
The cached conjugation proof is given directly, without asserting a research-priority claim.

## Main definitions

* `ProductValid`: the ordered-product interpretation of an existing Fenwick array.
* `prefixProduct`: prefix products, clamped at the represented length.
* `ones`: an identity-initialized tree.
* `replaceProduct`: arbitrary point assignment, with out-of-range assignments ignored.

## Main results

* `prefixProduct_eq`: a query returns the represented ordered prefix product.
* `ProductValid.replaceProduct`: replacement preserves the ordered-product representation.

## References

* [P. M. Fenwick, *A New Data Structure for Cumulative Frequency Tables*][Fenwick1994]
-/

public section

namespace Cslib.DataStructure.FenwickTree

open Cslib.ForMathlib.List (prod_take_set_of_lt)

variable {G : Type*} [Group G]

/-- Ordered-product representation of a Fenwick array. Node `m` stores the product on
`[m - lowbit m, m)`, expressed as the left quotient of two prefix products. -/
structure ProductValid (t : FenwickTree G) (s : List G) : Prop where
  /-- The backing array and represented sequence have the same length. -/
  size_eq : t.tree.size = s.length
  /-- Every node stores the left quotient of its two endpoint prefix products. -/
  node_eq : ∀ (m : ℕ) (_ : 0 < m) (_ : m ≤ t.tree.size),
    t.tree[m - 1]'(by omega) =
      (s.take (m - lowbit m)).prod⁻¹ * (s.take m).prod

private structure PrefixCache (G : Type*) where
  value : G
  lookup : ℕ → G

/-- Compute the current prefix and retain every prefix encountered on its query chain.
The fallback at zero is the identity. -/
private def prefixCache (tree : Array G) (m : ℕ) : PrefixCache G :=
  if hm : 0 < m ∧ m ≤ tree.size then
    let previous := prefixCache tree (m - lowbit m)
    let value := previous.value * tree[m - 1]'(by omega)
    ⟨value, Function.update previous.lookup m value⟩
  else
    ⟨1, fun _ => 1⟩
termination_by m
decreasing_by exact Nat.sub_lt hm.1 (lowbit_pos hm.1)

private theorem prefixCache_correct {t : FenwickTree G} {s : List G}
    (hv : ProductValid t s) {m : ℕ} (hm : m ≤ t.tree.size) :
    (prefixCache t.tree m).value = (s.take m).prod ∧
      ∀ i, i ∈ downChain m ∨ i = 0 →
        (prefixCache t.tree m).lookup i = (s.take i).prod := by
  revert hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst m
      constructor
      · simp [prefixCache]
      · intro i hi
        have hi0 : i = 0 := by
          simpa only [downChain_zero, List.not_mem_nil, false_or] using hi
        subst i
        simp [prefixCache]
    · have hpos : 0 < m := by omega
      have hguard : 0 < m ∧ m ≤ t.tree.size := ⟨hpos, hm⟩
      have hprev := ih (m - lowbit m) (Nat.sub_lt hpos (lowbit_pos hpos))
        (Nat.le_trans (Nat.sub_le _ _) hm)
      have hvalue :
          (prefixCache t.tree (m - lowbit m)).value *
            t.tree[m - 1]'(by omega) = (s.take m).prod := by
        rw [hprev.1, hv.node_eq m hpos hm]
        group
      rw [prefixCache, dite_eq_left hguard]
      dsimp only
      refine ⟨hvalue, ?_⟩
      intro i hi
      by_cases him : i = m
      · subst i
        rw [Function.update_self, hvalue]
      · rw [Function.update_of_ne him]
        apply hprev.2 i
        rcases hi with hmem | rfl
        · rw [downChain, dite_eq_left hpos, List.mem_cons] at hmem
          exact Or.inl (hmem.resolve_left him)
        · exact Or.inr rfl

/-- The ordered product of the first `len` represented elements. Oversized queries are clamped
to the array length. -/
def prefixProduct (t : FenwickTree G) (len : ℕ) : G :=
  (prefixCache t.tree (min len t.tree.size)).value

/-- The cached downward traversal returns the represented prefix product in its original order. -/
theorem prefixProduct_eq {t : FenwickTree G} {s : List G} (hv : ProductValid t s) (len : ℕ) :
    prefixProduct t len = (s.take len).prod := by
  unfold prefixProduct
  rw [(prefixCache_correct hv (Nat.min_le_right len t.tree.size)).1, hv.size_eq]
  rcases le_or_gt len s.length with hle | hgt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hgt.le, List.take_length, List.take_of_length_le hgt.le]

/-- An identity-initialized Fenwick array of length `n`. -/
@[expose] def ones (n : ℕ) : FenwickTree G :=
  ⟨Array.replicate n 1⟩

/-- Identity initialization establishes the representation used by point replacement. -/
theorem productValid_ones (n : ℕ) :
    ProductValid (ones n : FenwickTree G) (List.replicate n 1) := by
  refine ⟨by simp [ones], ?_⟩
  intro m hm hmn
  simp [ones]

private def applyConjugates (lookup : ℕ → G) (correction : G) :
    List ℕ → Array G → Array G
  | [], tree => tree
  | m :: rest, tree =>
    applyConjugates lookup correction rest
      (tree.modify (m - 1) fun value =>
        (lookup (m - lowbit m))⁻¹ * correction * lookup (m - lowbit m) * value)

private theorem applyConjugates_size (lookup : ℕ → G) (correction : G)
    (nodes : List ℕ) (tree : Array G) :
    (applyConjugates lookup correction nodes tree).size = tree.size := by
  induction nodes generalizing tree with
  | nil => rfl
  | cons m rest ih => simp only [applyConjugates, ih, Array.size_modify]

private theorem applyConjugates_getElem (lookup : ℕ → G) (correction : G) :
    ∀ (nodes : List ℕ) (tree : Array G), nodes.Nodup →
      (∀ m ∈ nodes, 0 < m) →
      ∀ (idx : ℕ) (hi : 0 < idx) (hs : idx ≤ tree.size),
        (applyConjugates lookup correction nodes tree)[idx - 1]'(by
          rw [applyConjugates_size]; omega) =
          if idx ∈ nodes then
            (lookup (idx - lowbit idx))⁻¹ * correction * lookup (idx - lowbit idx) *
              tree[idx - 1]'(by omega)
          else tree[idx - 1]'(by omega) := by
  intro nodes
  induction nodes with
  | nil =>
    intro tree _ _ idx hi hs
    simp only [applyConjugates, List.not_mem_nil, ↓reduceIte]
  | cons m rest ih =>
    intro tree hn hp idx hi hs
    have hm : 0 < m := hp m (List.mem_cons_self ..)
    have hrec := ih
      (tree.modify (m - 1) fun value =>
        (lookup (m - lowbit m))⁻¹ * correction * lookup (m - lowbit m) * value)
      (List.nodup_cons.mp hn).2
      (fun q hq => hp q (List.mem_cons_of_mem m hq)) idx hi (by simpa using hs)
    simp only [applyConjugates]
    rw [hrec]
    simp only [Array.getElem_modify]
    by_cases heq : idx = m
    · subst m
      have hnot : idx ∉ rest := (List.nodup_cons.mp hn).1
      simp [hnot]
    · have hne : m - 1 ≠ idx - 1 := by omega
      simp only [List.mem_cons, heq, false_or, hne, ↓reduceIte]

/-- Replace one represented element. A cached prefix query and the next node determine the
common prefix correction; every ancestor is then changed by its cached conjugate. Out-of-range
replacements leave the array unchanged. -/
def replaceProduct (t : FenwickTree G) (position : ℕ) (value : G) : FenwickTree G :=
  if hp : position < t.tree.size then
    let cache := prefixCache t.tree position
    let nextPrefix := cache.lookup (position + 1 - lowbit (position + 1)) * t.tree[position]'hp
    let correction := cache.value * value * nextPrefix⁻¹
    ⟨applyConjugates cache.lookup correction (upChain t.tree.size (position + 1)) t.tree⟩
  else t

/-- Point assignment preserves every ordered Fenwick interval, without a commutativity
hypothesis. The statement covers both valid and out-of-range positions. -/
theorem ProductValid.replaceProduct {t : FenwickTree G} {s : List G}
    (hv : ProductValid t s) (p : ℕ) (value : G) :
    ProductValid (replaceProduct t p value) (s.set p value) := by
  unfold FenwickTree.replaceProduct
  split_ifs with hp
  · have hps : p < s.length := hv.size_eq ▸ hp
    have hc := prefixCache_correct hv (Nat.le_of_lt hp)
    have hstart : p + 1 ∈ upChain t.tree.size (p + 1) :=
      (mem_upChain_iff (Nat.zero_lt_succ p)).mpr
        ⟨le_rfl, Nat.succ_le_of_lt hp,
          Nat.sub_lt (Nat.zero_lt_succ p) (lowbit_pos (Nat.zero_lt_succ p))⟩
    have hnode :
        t.tree[p]'hp =
          (s.take (p + 1 - lowbit (p + 1))).prod⁻¹ * (s.take (p + 1)).prod := by
      simpa only [Nat.add_sub_cancel] using
        hv.node_eq (p + 1) (Nat.zero_lt_succ p) (Nat.succ_le_of_lt hp)
    have hnext :
        (prefixCache t.tree p).lookup (p + 1 - lowbit (p + 1)) * t.tree[p]'hp =
          (s.take (p + 1)).prod := by
      rw [hc.2 _ (ancestor_base_mem_downChain hstart), hnode]
      group
    have hprefix (j : ℕ) (hj : j ≤ p) :
        (s.set p value).take j = s.take j := by
      rw [List.take_set, List.set_eq_of_length_le ((List.length_take_le j s).trans hj)]
    refine ⟨by simp only [applyConjugates_size, hv.size_eq, List.length_set], ?_⟩
    intro m hm0 hms
    change m ≤ (applyConjugates _ _ _ _).size at hms
    rw [applyConjugates_size] at hms
    rw [applyConjugates_getElem _ _ _ _ (nodup_upChain _ _)
      (fun q hq => by
        have := (mem_upChain_iff (by omega : 0 < p + 1)).mp hq
        omega) m hm0 hms]
    rw [hc.1, hnext]
    by_cases hmem : m ∈ upChain t.tree.size (p + 1)
    · obtain ⟨hpm, _, hbase⟩ := (mem_upChain_iff (by omega : 0 < p + 1)).mp hmem
      rw [ite_eq_left hmem, hc.2 _ (ancestor_base_mem_downChain hmem),
        hv.node_eq m hm0 hms, hprefix _ (by omega),
        prod_take_set_of_lt s p m value (by omega) hps]
      group
    · rw [ite_eq_right hmem, hv.node_eq m hm0 hms]
      by_cases hmp : m ≤ p
      · rw [hprefix _ ((Nat.sub_le _ _).trans hmp), hprefix _ hmp]
      · have hpb : p < m - lowbit m := by
          by_contra h
          apply hmem
          exact (mem_upChain_iff (by omega : 0 < p + 1)).mpr ⟨by omega, hms, by omega⟩
        rw [prod_take_set_of_lt s p (m - lowbit m) value hpb hps,
          prod_take_set_of_lt s p m value (by omega) hps]
        group
  · have hge : s.length ≤ p := by have := hv.size_eq; omega
    simpa only [List.set_eq_of_length_le hge] using hv

end Cslib.DataStructure.FenwickTree
