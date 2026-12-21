/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.TreeEval.Ary.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Computability.Language
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FixedWidth

/-!
# Balanced Boolean formula evaluation

The problem BFE of Allender and Koucký: the true balanced formulas
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, pp. 7–8]. A formula of depth `d` is a
complete binary tree of depth `d` whose `2 ^ d - 1` internal nodes carry a connective, AND, OR or
XOR, and whose `2 ^ d` leaves carry a bit. Its word lists the labels of the internal nodes and then
the bits of the leaves from left to right. The labels come in the order of the source
(`labelOrder`): the root for depth `1`, and for depth `d ≥ 2` first the top subtree of depth
`⌈d / 2⌉` and then the subtrees of depth `⌊d / 2⌋` hanging below it, from left to right, each of
them in this order again.

The source reads the formulas over an alphabet of five letters, two bits and three connectives, and
allows any binary encoding of it. Here a letter is three bits: `000` and `100` for the bits `0` and
`1`, and `010`, `110` and `001` for AND, OR and XOR (first bit first). The language is total: a bit
string that is not the word of a formula is not a member. Formulas of depth `0`, a single bit, are
included.

The value of a formula is that of a Tree Evaluation instance with values of one bit
(`Cslib.TreeEval.Ary.Tree`).

## Main definitions

* `Cslib.Complexity.BalancedFormula.Connective`: AND, OR and XOR.
* `Cslib.Complexity.BalancedFormula.paths`, `labelOrder`: the leaves from left to right, and the
  internal nodes in the order of the source.
* `Cslib.Complexity.BalancedFormula.tree`, `value`: the formula as a Tree Evaluation instance, and
  its value.
* `Cslib.Complexity.BalancedFormula.nodes`, `node`, `letter`, `word`: the nodes in the order of the
  letters of a word, the letter at a node, and the word of a formula.
* `Cslib.Complexity.balancedFormulaEvaluation`: the language BFE.

## Main results

* `Cslib.Complexity.BalancedFormula.value_add`: a formula is evaluated by evaluating the subtrees
  at some depth first.
* `Cslib.Complexity.BalancedFormula.ofFn_eq_word_iff`, `exists_ofFn_eq_word_iff`: when a bit string
  is the word of a given formula, and when it is the word of some formula.
* `Cslib.Complexity.BalancedFormula.word_mem_iff`: the word of a formula is a member exactly when
  the formula is true.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
-/

public section

open Cslib.ForMathlib.List (flatMap_eq_flatMap_iff_of_forall_length_eq)

namespace Cslib.Complexity

namespace BalancedFormula

/-- The connectives of balanced formulas. -/
inductive Connective
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or
  /-- Exclusive or. -/
  | xor

namespace Connective

/-- The function of a connective. -/
@[expose] def eval : Connective → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => a ^^ b

/-- The letter of three bits writing a connective. -/
@[expose] def code : Connective → BitString 3
  | .and => ![false, true, false]
  | .or => ![true, true, false]
  | .xor => ![false, false, true]

/-- A letter determines its connective. -/
theorem code_injective : Function.Injective code := fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end Connective

/-- The letter of three bits writing the bit of a leaf: `000` or `100`. -/
@[expose] def bitLetter (b : Bool) : BitString 3 := ![b, false, false]

/-! ### The nodes of a complete binary tree -/

/-- The paths of length `d` from the root of a binary tree, from left to right; `false` is the left
child. -/
@[expose] def paths : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (paths d).map (false :: ·) ++ (paths d).map (true :: ·)

/-- The paths to the internal nodes of a complete binary tree of depth `d`, in the order of
[AllenderKoucky2010, Section 2.2]: the root for depth `1`, and for depth `d ≥ 2` first the nodes
of the top subtree of depth `⌈d / 2⌉` and then those of the subtrees of depth `⌊d / 2⌋` below it,
from left to right. -/
@[expose] def labelOrder : ℕ → List (List Bool)
  | 0 => []
  | 1 => [[]]
  | d + 2 =>
    labelOrder ((d + 3) / 2) ++
      (paths ((d + 3) / 2)).flatMap fun u => (labelOrder ((d + 2) / 2)).map (u ++ ·)
termination_by d => d

/-- The paths of length `d` are the lists of `d` directions. -/
theorem mem_paths {d : ℕ} {p : List Bool} : p ∈ paths d ↔ p.length = d := by
  induction d generalizing p with
  | zero => simp [paths]
  | succ d ih =>
    cases p with
    | nil => simp [paths]
    | cons b p => cases b <;> simp [paths, ih]

/-- No path is listed twice. -/
theorem nodup_paths (d : ℕ) : (paths d).Nodup := by
  induction d with
  | zero => simp [paths]
  | succ d ih =>
    refine (ih.map List.cons_injective).append (ih.map List.cons_injective) fun p hp hq => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, -, h⟩ := List.mem_map.1 hq
    cases h

/-- There are `2 ^ d` paths of length `d`. -/
@[simp] theorem length_paths (d : ℕ) : (paths d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [paths, List.length_append, List.length_map, ih, pow_succ]
    omega

/-- The internal nodes of a tree of depth `d` are the paths of length below `d`. -/
theorem mem_labelOrder {d : ℕ} {p : List Bool} : p ∈ labelOrder d ↔ p.length < d := by
  induction d using labelOrder.induct generalizing p with
  | case1 => simp [labelOrder]
  | case2 => simp [labelOrder]
  | case3 e htop hbot =>
    have hsum : (e + 3) / 2 + (e + 2) / 2 = e + 2 := by omega
    rw [labelOrder, List.mem_append, htop, List.mem_flatMap]
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
        rw [mem_paths] at hu
        rw [hbot] at hv
        rw [List.length_append]
        omega
    · intro h
      by_cases hp : p.length < (e + 3) / 2
      · exact .inl hp
      refine .inr ⟨p.take ((e + 3) / 2), mem_paths.2 (by rw [List.length_take]; omega),
        List.mem_map.2 ⟨p.drop ((e + 3) / 2), hbot.2 ?_, List.take_append_drop _ _⟩⟩
      rw [List.length_drop]
      omega

/-- No internal node is listed twice. -/
theorem nodup_labelOrder (d : ℕ) : (labelOrder d).Nodup := by
  induction d using labelOrder.induct with
  | case1 => simp [labelOrder]
  | case2 => simp [labelOrder]
  | case3 e htop hbot =>
    rw [labelOrder]
    refine htop.append (List.nodup_flatMap.2
      ⟨fun u _ => hbot.map (List.append_right_injective u), ?_⟩) fun p hp hq => ?_
    · refine (nodup_paths _).imp_of_mem fun {u v} hu hv huv p hp hq => ?_
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, -, h⟩ := List.mem_map.1 hq
      exact huv (List.append_inj h (by rw [mem_paths.1 hu, mem_paths.1 hv])).1.symm
    · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 hq
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
      rw [mem_labelOrder, List.length_append, mem_paths.1 hu] at hp
      omega

/-- A tree of depth `d` has `2 ^ d - 1` internal nodes. -/
theorem length_labelOrder (d : ℕ) : (labelOrder d).length + 1 = 2 ^ d := by
  induction d using labelOrder.induct with
  | case1 => simp [labelOrder]
  | case2 => simp [labelOrder]
  | case3 e htop hbot =>
    have h : 2 ^ ((e + 3) / 2) * ((labelOrder ((e + 2) / 2)).length + 1) = 2 ^ (e + 2) := by
      rw [hbot, ← pow_add, show (e + 3) / 2 + (e + 2) / 2 = e + 2 by omega]
    rw [labelOrder, ← h]
    simp only [List.length_append, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, length_paths]
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-! ### The value of a formula -/

/-- The balanced formula of depth `d` with the connective `op p` at the internal node `p` and the
bit `leaf p` at the leaf `p`, as a Tree Evaluation instance with values of one bit. -/
@[expose] def tree : (d : ℕ) → (List Bool → Connective) → (List Bool → Bool) →
    TreeEval.Ary.Tree 2 1 d
  | 0, _, leaf => .leaf fun _ => leaf []
  | d + 1, op, leaf =>
    .node (fun v _ => (op []).eval (v 0 0) (v 1 0))
      ![tree d (fun p => op (false :: p)) fun p => leaf (false :: p),
        tree d (fun p => op (true :: p)) fun p => leaf (true :: p)]

/-- The value of the balanced formula of depth `d` with the connectives `op` and the bits `leaf`. -/
@[expose] def value (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) : Bool :=
  (tree d op leaf).eval 0

/-- A formula of depth `0` has the value of its leaf. -/
@[simp] theorem value_zero (op : List Bool → Connective) (leaf : List Bool → Bool) :
    value 0 op leaf = leaf [] :=
  rfl

/-- The value of a formula applies the connective of the root to the values of its two halves. -/
@[simp] theorem value_succ (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) :
    value (d + 1) op leaf =
      (op []).eval (value d (fun p => op (false :: p)) fun p => leaf (false :: p))
        (value d (fun p => op (true :: p)) fun p => leaf (true :: p)) :=
  rfl

/-- The value depends only on the connectives of the internal nodes and the bits of the leaves. -/
theorem value_congr {d : ℕ} {op op' : List Bool → Connective} {leaf leaf' : List Bool → Bool}
    (hop : ∀ p : List Bool, p.length < d → op p = op' p)
    (hleaf : ∀ p : List Bool, p.length = d → leaf p = leaf' p) :
    value d op leaf = value d op' leaf' := by
  induction d generalizing op op' leaf leaf' with
  | zero => exact hleaf [] rfl
  | succ d ih =>
    have h (b : Bool) : value d (fun p => op (b :: p)) (fun p => leaf (b :: p)) =
        value d (fun p => op' (b :: p)) fun p => leaf' (b :: p) :=
      ih (fun p hp => hop _ (Nat.succ_lt_succ hp)) fun p hp => hleaf _ (congrArg Nat.succ hp)
    rw [value_succ, value_succ, hop [] (Nat.zero_lt_succ _), h false, h true]

/-- **Evaluating in two stages.** A formula of depth `h + s` has the value of the formula of depth
`h` whose leaf `u` carries the value of the subtree of depth `s` below `u`. -/
theorem value_add (h s : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) :
    value (h + s) op leaf =
      value h op fun u => value s (fun p => op (u ++ p)) fun p => leaf (u ++ p) := by
  induction h generalizing op leaf with
  | zero =>
    rw [Nat.zero_add, value_zero]
    rfl
  | succ h ih =>
    rw [show h + 1 + s = h + s + 1 by omega, value_succ, value_succ, ih, ih]
    rfl

/-- A formula with only AND is true exactly when all its leaves are. -/
theorem value_and_eq_true_iff (d : ℕ) (leaf : List Bool → Bool) :
    value d (fun _ => .and) leaf = true ↔ ∀ u : List Bool, u.length = d → leaf u = true := by
  induction d generalizing leaf with
  | zero => simp
  | succ d ih =>
    simp only [value_succ, Connective.eval, Bool.and_eq_true, ih]
    refine ⟨fun h u hu => ?_, fun h =>
      ⟨fun u hu => h _ (by simpa using hu), fun u hu => h _ (by simpa using hu)⟩⟩
    obtain ⟨b, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hu
    cases b
    exacts [h.1 u (by simpa using hu), h.2 u (by simpa using hu)]

/-! ### The word of a formula -/

/-- The nodes of a complete binary tree of depth `d` in the order of the letters of its words: the
internal nodes in the order `labelOrder`, as `.inl` paths, and then the leaves from left to right,
as `.inr` paths. -/
@[expose] def nodes (d : ℕ) : List (List Bool ⊕ List Bool) :=
  (labelOrder d).map .inl ++ (paths d).map .inr

/-- A tree of depth `d` has `2 ^ (d + 1) - 1` nodes. -/
@[simp] theorem length_nodes (d : ℕ) : (nodes d).length = 2 ^ (d + 1) - 1 := by
  have := length_labelOrder d
  rw [nodes, List.length_append, List.length_map, List.length_map, length_paths, pow_succ]
  omega

/-- The internal nodes among the nodes. -/
@[simp] theorem inl_mem_nodes {d : ℕ} {p : List Bool} : .inl p ∈ nodes d ↔ p.length < d := by
  simp [nodes, mem_labelOrder]

/-- The leaves among the nodes. -/
@[simp] theorem inr_mem_nodes {d : ℕ} {u : List Bool} : .inr u ∈ nodes d ↔ u.length = d := by
  simp [nodes, mem_paths]

/-- No node is listed twice. -/
theorem nodup_nodes (d : ℕ) : (nodes d).Nodup :=
  ((nodup_labelOrder d).map Sum.inl_injective).append ((nodup_paths d).map Sum.inr_injective)
    fun v hl hr => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hl
      obtain ⟨u, -, h⟩ := List.mem_map.1 hr
      cases h

/-- The node at position `k` of the words of depth `d`. -/
@[expose] def node (d : ℕ) (k : Fin (2 ^ (d + 1) - 1)) : List Bool ⊕ List Bool :=
  (nodes d)[(k : ℕ)]'(k.isLt.trans_eq (length_nodes d).symm)

/-- The nodes at the positions `0, 1, …` are the nodes. -/
@[simp] theorem ofFn_node (d : ℕ) : List.ofFn (node d) = nodes d :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [node]

/-- Different positions carry different nodes. -/
theorem node_injective (d : ℕ) : Function.Injective (node d) :=
  List.nodup_ofFn.1 ((ofFn_node d).symm ▸ nodup_nodes d)

/-- The letter at a node of the formula with the connectives `op` and the bits `leaf`. -/
@[expose] def letter (op : List Bool → Connective) (leaf : List Bool → Bool) :
    List Bool ⊕ List Bool → BitString 3 :=
  Sum.elim (fun p => (op p).code) fun u => bitLetter (leaf u)

/-- **The word of a balanced formula**: the letters of the connectives of the internal nodes in the
order `labelOrder`, followed by the letters of the bits of the leaves from left to right. -/
@[expose] def word (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) : List Bool :=
  (nodes d).flatMap fun v => List.ofFn (letter op leaf v)

/-- The word of a formula of depth `d` has `2 ^ (d + 1) - 1` letters of three bits. -/
@[simp] theorem length_word (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) :
    (word d op leaf).length = (2 ^ (d + 1) - 1) * 3 := by
  rw [word, List.length_flatMap_of_forall_length_eq fun _ _ => List.length_ofFn, length_nodes]

/-- A bit string is the word of a formula exactly when every position carries the letter of its
node. -/
theorem ofFn_eq_word_iff {d : ℕ} {op : List Bool → Connective} {leaf : List Bool → Bool}
    (z : BitString ((2 ^ (d + 1) - 1) * 3)) :
    List.ofFn z = word d op leaf ↔ ∀ k, BitString.block z k = letter op leaf (node d k) := by
  have h : word d op leaf =
      List.ofFn (BitString.blocksEquiv.symm fun k => letter op leaf (node d k)) := by
    rw [BitString.ofFn_blocksEquiv_symm, word, List.flatMap_def, ← ofFn_node, List.map_ofFn]
    rfl
  rw [h, List.ofFn_inj, Equiv.eq_symm_apply, BitString.blocksEquiv_apply, funext_iff]

/-- **Recognizing words of formulas**: a bit string is the word of some formula exactly when its
first `2 ^ d - 1` letters are letters of connectives and the others are letters of bits. -/
theorem exists_ofFn_eq_word_iff {d : ℕ} (z : BitString ((2 ^ (d + 1) - 1) * 3)) :
    (∃ op leaf, List.ofFn z = word d op leaf) ↔ ∀ k : Fin (2 ^ (d + 1) - 1),
      if (k : ℕ) < 2 ^ d - 1 then ∃ c : Connective, BitString.block z k = c.code
      else ∃ b, BitString.block z k = bitLetter b := by
  -- the first `2 ^ d - 1` positions carry the internal nodes
  have hk (k : Fin (2 ^ (d + 1) - 1)) : (k : ℕ) < 2 ^ d - 1 ↔ ∃ p, node d k = .inl p := by
    have := length_labelOrder d
    rw [← Sum.isLeft_iff]
    simp only [node, nodes, List.getElem_append, List.length_map]
    split_ifs <;> simp <;> omega
  simp only [ofFn_eq_word_iff]
  constructor
  · rintro ⟨op, leaf, h⟩ k
    split_ifs with hl
    · obtain ⟨p, hp⟩ := (hk k).1 hl
      exact ⟨op p, by rw [h, hp]; rfl⟩
    · rcases hv : node d k with p | u
      · exact absurd ((hk k).2 ⟨p, hv⟩) hl
      · exact ⟨leaf u, by rw [h, hv]; rfl⟩
  · intro h
    have : Nonempty Connective := ⟨.and⟩
    -- the letter of `z` at a node
    obtain ⟨y, hy⟩ : ∃ y : List Bool ⊕ List Bool → BitString 3,
        ∀ k, y (node d k) = BitString.block z k :=
      ⟨Function.extend (node d) (BitString.block z) fun _ _ => false,
        fun _ => (node_injective d).extend_apply _ _ _⟩
    refine ⟨fun p => Function.invFun Connective.code (y (.inl p)), fun u => y (.inr u) 0,
      fun k => ?_⟩
    have hkind := h k
    rcases hv : node d k with p | u
    · rw [ite_eq_left ((hk k).2 ⟨p, hv⟩)] at hkind
      obtain ⟨c, hc⟩ := hkind
      rw [letter, Sum.elim_inl, ← hv, hy, hc,
        Function.invFun_eq (f := Connective.code) ⟨c, rfl⟩]
    · rw [ite_eq_right fun hl => by simpa [hv] using (hk k).1 hl] at hkind
      obtain ⟨b, hb⟩ := hkind
      rw [letter, Sum.elim_inr, ← hv, hy, hb]
      rfl

private theorem depth_eq_of_length {d e : ℕ}
    (h : (2 ^ (d + 1) - 1) * 3 = (2 ^ (e + 1) - 1) * 3) : d = e := by
  have hd := Nat.one_le_two_pow (n := d + 1)
  have he := Nat.one_le_two_pow (n := e + 1)
  have : 2 ^ (d + 1) = 2 ^ (e + 1) := by omega
  exact Nat.succ.inj (Nat.pow_right_injective le_rfl this)

end BalancedFormula

open BalancedFormula

/-- **Balanced Boolean formula evaluation**, BFE [AllenderKoucky2010, Section 2.2]: the words of
the balanced formulas over AND, OR and XOR that are true. -/
def balancedFormulaEvaluation : Language Bool :=
  {w | ∃ d op leaf, w = word d op leaf ∧ value d op leaf = true}

/-- The members of BFE have the lengths of words of formulas. -/
theorem exists_length_of_mem_balancedFormulaEvaluation {z : List Bool}
    (h : z ∈ balancedFormulaEvaluation) : ∃ d, z.length = (2 ^ (d + 1) - 1) * 3 := by
  obtain ⟨d, op, leaf, rfl, -⟩ := h
  exact ⟨d, length_word ..⟩

/-- At the length of the words of depth `d`, the members of BFE are the true formulas of depth
`d`. -/
theorem mem_balancedFormulaEvaluation_iff {d : ℕ} {z : List Bool}
    (h : z.length = (2 ^ (d + 1) - 1) * 3) :
    z ∈ balancedFormulaEvaluation ↔ ∃ op leaf, z = word d op leaf ∧ value d op leaf = true := by
  refine ⟨fun ⟨e, op, leaf, hz, hv⟩ => ?_, fun ⟨op, leaf, hz, hv⟩ => ⟨d, op, leaf, hz, hv⟩⟩
  obtain rfl : d = e := depth_eq_of_length (by rw [← h, hz, length_word])
  exact ⟨op, leaf, hz, hv⟩

/-- The word of a formula is a member of BFE exactly when the formula is true. -/
theorem BalancedFormula.word_mem_iff {d : ℕ} {op : List Bool → Connective}
    {leaf : List Bool → Bool} :
    word d op leaf ∈ balancedFormulaEvaluation ↔ value d op leaf = true := by
  rw [mem_balancedFormulaEvaluation_iff (length_word ..)]
  refine ⟨fun ⟨op', leaf', h, hv⟩ => ?_, fun h => ⟨op, leaf, rfl, h⟩⟩
  rw [word, word, flatMap_eq_flatMap_iff_of_forall_length_eq fun _ _ => by simp] at h
  rw [← hv]
  exact value_congr
    (fun p hp => Connective.code_injective (List.ofFn_injective (h _ (inl_mem_nodes.2 hp))))
    fun u hu => congrFun (List.ofFn_injective (h _ (inr_mem_nodes.2 hu))) 0

end Cslib.Complexity
