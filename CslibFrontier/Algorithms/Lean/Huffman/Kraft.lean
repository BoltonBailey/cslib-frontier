/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.Basic
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.InformationTheory.Coding.KraftMcMillan

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Binary Kraft Converse, Prefix-Free Trie Compaction, and McMillan Reduction

Mathlib's `Mathlib.InformationTheory.Coding.Kraft` and `KraftMcMillan` prove the forward $D$-ary
Kraft and Kraft–McMillan inequalities `∑ w ∈ S, (1 / D) ^ w.length ≤ 1` for finite prefix-free and
uniquely decodable codes. This module supplies the finite binary ($D = 2$, alphabet `Bool`)
constructive converse and tree reductions needed for Huffman optimality ([Kraft1949];
[McMillan1956]; [CoverThomas2006], Theorems 5.2.1 and 5.5.1, specialized from $D$-ary to binary
codes and from real probability weights to arbitrary ordered additive commutative monoids `β`):

1. **Prefix-free codebook compaction (`treeOfCodebook`)**: any nonempty prefix-free binary codebook
   contracts (by eliminating unary internal nodes) to a full binary `CodeTree α` with the same leaf
   symbols and at most the same weighted external path length under nonnegative weights.
2. **Constructive binary Kraft converse (`kraftAssign`, `exists_isPrefixFree_iff_kraft_le_one`)**:
   sorting symbols in nondecreasing order of target length `ℓ` and assigning consecutive dyadic
   subintervals of `[0, 2 ^ L)` constructs an explicit injective prefix-free binary code achieving
   exact lengths `ℓ` whenever `∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a ≤ 1`, completing the if-and-only-if
   characterization.
3. **McMillan tree reduction (`exists_codeTree_of_isUniquelyDecodable`)**: combining Mathlib's
   `IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one` with the binary Kraft converse and
   `treeOfCodebook`, every finite injective uniquely decodable binary code on at least two symbols
   (`2 ≤ syms.length`) admits a full binary `CodeTree α` whose codebook is itself
   `InformationTheory.IsUniquelyDecodable` and whose weighted path length is at most that of the
   original code over any ordered additive commutative monoid `β`. (For a single symbol, the unique
   full binary `CodeTree.leaf a` has `codewordSet = {[]}`, which is `IsPrefixFree` in Mathlib but
   not `IsUniquelyDecodable`.)

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.bitsOfNat`, `natOfBits`: MSB-first fixed-width binary encoding and
  decoding on `ℕ`.
* `Cslib.Algorithms.Lean.Huffman.kraftAssign`: constructive sorted dyadic codeword assignment.
* `Cslib.Algorithms.Lean.Huffman.treeOfCodebook`: compaction of a binary codebook into a full binary
  `CodeTree α`.

## Main results

* `Cslib.Algorithms.Lean.Huffman.kraftAssign_spec`: dyadic-interval bounds and pairwise
  prefix-incomparability of `kraftAssign` on length-sorted inputs.
* `Cslib.Algorithms.Lean.Huffman.exists_isPrefixFree_of_kraft_nat`: integer-scaled constructive
  binary Kraft converse.
* `Cslib.Algorithms.Lean.Huffman.exists_isPrefixFree_iff_kraft_le_one`: **Binary Kraft Theorem**
  (`∃` injective prefix-free binary code of lengths `ℓ` `↔ ∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a ≤ 1`).
* `Cslib.Algorithms.Lean.Huffman.exists_codeTree_of_isPrefixFree`: every nonempty finite injective
  prefix-free binary code is dominated in weighted path length by a full `CodeTree α`.
* `Cslib.Algorithms.Lean.Huffman.exists_codeTree_of_isUniquelyDecodable`: every finite injective
  uniquely decodable binary code on at least two symbols (`2 ≤ syms.length`) is dominated in
  weighted path length by a full `CodeTree α` whose own codebook is uniquely decodable.

## References

* [Kraft1949] Leon G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated
  Pulses*, M.S. thesis, MIT, 1949.
* [McMillan1956] Brockway McMillan, *Two Inequalities Implied by Unique Decipherability*, 1956.
* [CoverThomas2006] Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory* (2nd ed.),
  Section 5.2 and Section 5.5, 2006.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-! ## Fixed-width binary representation and dyadic prefix intervals -/

/-- Most-significant-bit-first `k`-bit binary representation of `q % 2 ^ k`. -/
@[expose] def bitsOfNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, q => bitsOfNat k (q / 2) ++ [decide (q % 2 = 1)]

@[simp] theorem bitsOfNat_zero (q : ℕ) : bitsOfNat 0 q = [] := rfl

theorem bitsOfNat_succ (k q : ℕ) :
    bitsOfNat (k + 1) q = bitsOfNat k (q / 2) ++ [decide (q % 2 = 1)] := rfl

/-- Natural number represented by a most-significant-bit-first list of bits. -/
@[expose] def natOfBits (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + cond b 1 0) 0

@[simp] theorem natOfBits_nil : natOfBits [] = 0 := rfl

@[simp] theorem length_bitsOfNat (k q : ℕ) : (bitsOfNat k q).length = k := by
  fun_induction bitsOfNat k q <;> simp_all

private theorem foldl_bitStep_eq (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b => 2 * a + cond b 1 0) acc = acc * 2 ^ bs.length + natOfBits bs := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    have h0 : natOfBits (b :: bs) = cond b 1 0 * 2 ^ bs.length + natOfBits bs := by
      simpa [natOfBits] using ih (cond b 1 0)
    rw [List.foldl_cons, ih, h0, List.length_cons, Nat.pow_succ', add_mul, mul_comm 2,
      mul_assoc, add_assoc]

theorem natOfBits_cons (b : Bool) (bs : List Bool) :
    natOfBits (b :: bs) = cond b 1 0 * 2 ^ bs.length + natOfBits bs := by
  simpa [natOfBits] using foldl_bitStep_eq bs (cond b 1 0)

theorem natOfBits_append (u v : List Bool) :
    natOfBits (u ++ v) = natOfBits u * 2 ^ v.length + natOfBits v := by
  rw [natOfBits, List.foldl_append, foldl_bitStep_eq, ← natOfBits]

theorem natOfBits_lt_two_pow (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp only [natOfBits_cons, List.length_cons, Nat.pow_succ, cond] <;> omega

theorem natOfBits_bitsOfNat {k q : ℕ} (hq : q < 2 ^ k) :
    natOfBits (bitsOfNat k q) = q := by
  induction k generalizing q with
  | zero => simp_all
  | succ k ih =>
    rw [bitsOfNat, natOfBits_append,
      ih (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ']))]
    grind [natOfBits]

/-- Left endpoint of the dyadic subinterval of `[0, 2 ^ L)` associated with codeword `c`. -/
private def dyadicStart (L : ℕ) (c : List Bool) : ℕ :=
  natOfBits c * 2 ^ (L - c.length)

private theorem not_prefix_of_dyadicStart_le {L : ℕ} {c₁ c₂ : List Bool}
    (hc₁ : c₁.length ≤ L) (hc₂ : c₂.length ≤ L)
    (hsep : dyadicStart L c₁ + 2 ^ (L - c₁.length) ≤ dyadicStart L c₂) :
    ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁ := by
  have hb {u v : List Bool} (hp : u <+: v) (hv : v.length ≤ L) :
      dyadicStart L u ≤ dyadicStart L v ∧
        dyadicStart L v < dyadicStart L u + 2 ^ (L - u.length) := by
    rcases hp with ⟨t, rfl⟩
    have hpow : 2 ^ (L - u.length) = 2 ^ t.length * 2 ^ (L - (u ++ t).length) := by
      rw [← Nat.pow_add, show t.length + (L - (u ++ t).length) = L - u.length by grind]
    have hlt := Nat.mul_lt_mul_of_pos_right (natOfBits_lt_two_pow t)
      (Nat.two_pow_pos (L - (u ++ t).length))
    simp only [dyadicStart, natOfBits_append, hpow, add_mul, mul_assoc] at hlt ⊢
    omega
  exact ⟨fun h => Nat.not_lt_of_ge hsep (hb h hc₂).2,
    fun h => Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
      (hsep.trans (hb h hc₁).1)⟩

/-! ## Constructive binary Kraft converse -/

/-- Assign consecutive dyadic codewords of lengths `ℓ` inside `[0, 2 ^ L)` to a list of symbols
sorted in nondecreasing order of `ℓ`. -/
@[expose] def kraftAssign {α : Type*} (L : ℕ) (ℓ : α → ℕ) :
    ℕ → List α → List (α × List Bool)
  | _, [] => []
  | offset, a :: xs =>
    let step := 2 ^ (L - ℓ a)
    (a, bitsOfNat (ℓ a) (offset / step)) :: kraftAssign L ℓ (offset + step) xs

@[simp] theorem kraftAssign_nil {α : Type*} (L : ℕ) (ℓ : α → ℕ) (offset : ℕ) :
    kraftAssign L ℓ offset [] = [] := rfl

@[simp] theorem kraftAssign_cons {α : Type*} (L : ℕ) (ℓ : α → ℕ) (offset : ℕ)
    (a : α) (xs : List α) :
    kraftAssign L ℓ offset (a :: xs) =
      (a, bitsOfNat (ℓ a) (offset / 2 ^ (L - ℓ a))) ::
        kraftAssign L ℓ (offset + 2 ^ (L - ℓ a)) xs := rfl

@[simp] theorem map_fst_kraftAssign {α : Type*} (L : ℕ) (ℓ : α → ℕ) (offset : ℕ) (xs : List α) :
    (kraftAssign L ℓ offset xs).map Prod.fst = xs := by
  fun_induction kraftAssign L ℓ offset xs <;> simp_all

theorem length_snd_of_mem_kraftAssign {α : Type*} {L : ℕ} {ℓ : α → ℕ} {offset : ℕ} {xs : List α}
    {p : α × List Bool} (hp : p ∈ kraftAssign L ℓ offset xs) :
    p.2.length = ℓ p.1 := by
  induction xs generalizing offset with
  | nil => cases hp
  | cons a xs ih => exact (List.mem_cons.mp hp).elim (fun h => by simp [h]) ih

/-- On a length-sorted symbol list `xs` whose target lengths satisfy `ℓ x ≤ L`, whose dyadic
widths `2 ^ (L - ℓ x)` divide `offset`, and whose total dyadic width fits inside `[offset, 2 ^ L)`,
`kraftAssign L ℓ offset xs` places each codeword's dyadic interval inside
`[offset, offset + ∑ x ∈ xs, 2 ^ (L - ℓ x))` and produces pairwise prefix-incomparable codewords. -/
theorem kraftAssign_spec {α : Type*} {L : ℕ} {ℓ : α → ℕ} (xs : List α) (offset : ℕ)
    (hL : ∀ x ∈ xs, ℓ x ≤ L)
    (hpw : xs.Pairwise (fun x y => ℓ x ≤ ℓ y))
    (hdvd : ∀ x ∈ xs, 2 ^ (L - ℓ x) ∣ offset)
    (hsum : offset + (xs.map fun x => 2 ^ (L - ℓ x)).sum ≤ 2 ^ L) :
    (∀ p ∈ kraftAssign L ℓ offset xs,
      offset ≤ natOfBits p.2 * 2 ^ (L - p.2.length) ∧
        natOfBits p.2 * 2 ^ (L - p.2.length) + 2 ^ (L - ℓ p.1) ≤
          offset + (xs.map fun x => 2 ^ (L - ℓ x)).sum) ∧
      ((kraftAssign L ℓ offset xs).map Prod.snd).Pairwise
        (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  change (∀ p ∈ kraftAssign L ℓ offset xs,
    offset ≤ dyadicStart L p.2 ∧
      dyadicStart L p.2 + 2 ^ (L - ℓ p.1) ≤ offset + (xs.map fun x => 2 ^ (L - ℓ x)).sum) ∧ _
  induction xs generalizing offset with
  | nil => simp
  | cons a xs ih =>
    simp only [List.pairwise_cons, List.map_cons, List.sum_cons] at hpw hsum
    have haL : ℓ a ≤ L := hL a List.mem_cons_self
    have hpos : 0 < 2 ^ (L - ℓ a) := Nat.two_pow_pos _
    have hq : offset / 2 ^ (L - ℓ a) < 2 ^ ℓ a := Nat.div_lt_of_lt_mul <| by
      rw [← Nat.pow_add, Nat.sub_add_cancel haL]
      omega
    have hca : dyadicStart L (bitsOfNat (ℓ a) (offset / 2 ^ (L - ℓ a))) = offset := by
      rw [dyadicStart, length_bitsOfNat, natOfBits_bitsOfNat hq,
        Nat.div_mul_cancel (hdvd a List.mem_cons_self)]
    have hL' : ∀ x ∈ xs, ℓ x ≤ L := fun x hx => hL x (.tail a hx)
    obtain ⟨hbds, hpw_tail⟩ := ih (offset + 2 ^ (L - ℓ a)) hL' hpw.2
      (fun x hx => Nat.dvd_add (hdvd x (.tail a hx)) (Nat.pow_dvd_pow 2 (by grind))) (by omega)
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [kraftAssign_cons, List.mem_cons, List.map_cons, List.sum_cons] at hp ⊢
      rcases hp with rfl | htail
      · simp [hca]
      · have := hbds p htail
        omega
    · simp only [kraftAssign_cons, List.map_cons, List.pairwise_cons, List.forall_mem_map]
      exact ⟨fun p hp => not_prefix_of_dyadicStart_le (by simp [haL])
          (length_snd_of_mem_kraftAssign hp ▸
            hL' p.1 (map_fst_kraftAssign L ℓ _ xs ▸ List.mem_map_of_mem hp))
          (by simpa [hca] using (hbds p hp).1),
        hpw_tail⟩

/-- **Integer-Scaled Binary Kraft Converse**: if `s : Finset α` and `ℓ : α → ℕ` satisfy
`∀ a ∈ s, ℓ a ≤ L` and `∑ a ∈ s, 2 ^ (L - ℓ a) ≤ 2 ^ L`, then there exists an injective prefix-free
binary code on `s` whose codewords have exact lengths `ℓ`. -/
theorem exists_isPrefixFree_of_kraft_nat {α : Type*} (s : Finset α) (ℓ : α → ℕ) (L : ℕ)
    (hL : ∀ a ∈ s, ℓ a ≤ L)
    (hkraft : (∑ a ∈ s, 2 ^ (L - ℓ a)) ≤ 2 ^ L) :
    ∃ code : α → List Bool,
      Set.InjOn code (s : Set α) ∧
      InformationTheory.IsPrefixFree (code '' (s : Set α)) ∧
      ∀ a ∈ s, (code a).length = ℓ a := by
  classical
  let sorted := s.toList.mergeSort (fun a b => decide (ℓ a ≤ ℓ b))
  have hperm : sorted.Perm s.toList := List.mergeSort_perm s.toList _
  have hspec := (kraftAssign_spec sorted 0
    (fun a ha => hL a (Finset.mem_toList.mp (hperm.subset ha)))
    (by simpa [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b => decide (ℓ a ≤ ℓ b))
        (fun _ _ _ => by grind) (fun _ _ => by grind) s.toList))
    (fun _ _ => Nat.dvd_zero _) (by simpa [(hperm.map _).sum_eq] using hkraft)).2
  let pairs := kraftAssign L ℓ 0 sorted
  have hmem (a : α) (ha : a ∈ s) : ∃ c, (a, c) ∈ pairs := by
    obtain ⟨⟨_, c⟩, hp, rfl⟩ := List.mem_map.mp
      (map_fst_kraftAssign L ℓ 0 sorted ▸ hperm.symm.subset (Finset.mem_toList.mpr ha))
    exact ⟨c, hp⟩
  let code (a : α) : List Bool := if h : a ∈ s then (hmem a h).choose else []
  have hcode {a} (ha : a ∈ s) : (a, code a) ∈ pairs := by
    simpa [code, ha] using (hmem a ha).choose_spec
  have : Std.Symm (fun (p q : α × List Bool) => ¬ p.2 <+: q.2 ∧ ¬ q.2 <+: p.2) :=
    ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  have hnc {a b} (ha : a ∈ s) (hb : b ∈ s) (hp : code a <+: code b) : a = b :=
    by_contra fun hne => ((List.pairwise_map.mp hspec).forall (hcode ha) (hcode hb)
      (fun h => hne (Prod.mk.inj h).1)).1 hp
  exact ⟨code, fun _ ha _ hb h => hnc ha hb (h ▸ List.prefix_refl _),
    fun _ ⟨_, ha, h1⟩ _ ⟨_, hb, h2⟩ hp => h1 ▸ h2 ▸ congrArg code (hnc ha hb (h1 ▸ h2 ▸ hp)),
    fun _ ha => length_snd_of_mem_kraftAssign (hcode ha)⟩

/-- **Binary Kraft Theorem** ([Kraft1949]; [CoverThomas2006], Theorem 5.2.1 specialized to binary
alphabet `Bool`, $D = 2$, on finite codebooks `s : Finset α`): a finite symbol set `s` admits an
injective prefix-free binary code with codeword lengths `ℓ` if and only if
`∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a ≤ 1`. -/
theorem exists_isPrefixFree_iff_kraft_le_one {α : Type*} (s : Finset α) (ℓ : α → ℕ) :
    (∃ code : α → List Bool,
      Set.InjOn code (s : Set α) ∧
      InformationTheory.IsPrefixFree (code '' (s : Set α)) ∧
      ∀ a ∈ s, (code a).length = ℓ a) ↔
      (∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a) ≤ 1 := by
  classical
  constructor
  · rintro ⟨code, hinj, hpf, hlen⟩
    have hkraft := (show InformationTheory.IsPrefixFree
        ((s.image code : Finset (List Bool)) : Set (List Bool)) by
      simpa [Finset.coe_image] using hpf).finsetSum_one_div_card_pow_length_le_one
    rw [Fintype.card_bool, Nat.cast_ofNat, Finset.sum_image hinj] at hkraft
    exact (Finset.sum_congr rfl fun a ha => by rw [hlen a ha]).symm.trans_le hkraft
  · intro hkraft
    refine exists_isPrefixFree_of_kraft_nat s ℓ (s.sup ℓ) (fun _ => Finset.le_sup) ?_
    have hcast : ((∑ a ∈ s, 2 ^ (s.sup ℓ - ℓ a) : ℕ) : ℝ) =
        (2 : ℝ) ^ s.sup ℓ * ∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a := by
      change (Nat.castAddMonoidHom ℝ) _ = (AddMonoidHom.mulLeft ((2 : ℝ) ^ s.sup ℓ)) _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun a ha => by
        simp [pow_sub₀ (2 : ℝ) two_ne_zero (Finset.le_sup ha)]
    exact_mod_cast hcast.trans_le (mul_le_of_le_one_right (by positivity) hkraft)

/-! ## Prefix-free codebook compaction to `CodeTree` and McMillan reduction -/

/-- Compact a binary codebook `pairs : List (α × List Bool)` into a full binary `CodeTree α` by
recursively branching on first bits and contracting unary internal nodes. -/
@[expose] def treeOfCodebook {α : Type*} : List (α × List Bool) → Option (CodeTree α)
  | [] => none
  | [(a, _)] => some (.leaf a)
  | p₁ :: p₂ :: rest =>
    go ((p₁ :: p₂ :: rest).map fun p => p.2.length).sum (p₁ :: p₂ :: rest)
where
  /-- Fuel-bounded recursive trie compaction for `treeOfCodebook`. -/
  go (fuel : ℕ) (ps : List (α × List Bool)) : Option (CodeTree α) :=
    match fuel, ps with
    | _, [] => none
    | _, [(a, _)] => some (.leaf a)
    | 0, p₁ :: p₂ :: rest => (p₁ :: p₂ :: rest).foldr (fun p acc => some (match acc with
        | none => .leaf p.1
        | some t => .branch (.leaf p.1) t)) none
    | fuel + 1, p₁ :: p₂ :: rest =>
      let ls := (p₁ :: p₂ :: rest).filterMap fun p =>
        p.2.casesOn none fun b bs => if b = false then some (p.1, bs) else none
      let rs := (p₁ :: p₂ :: rest).filterMap fun p =>
        p.2.casesOn none fun b bs => if b = true then some (p.1, bs) else none
      match ls, rs with
      | [], [] => (p₁ :: p₂ :: rest).foldr (fun p acc => some (match acc with
          | none => .leaf p.1
          | some t => .branch (.leaf p.1) t)) none
      | l₁ :: ls', [] => go fuel (l₁ :: ls')
      | [], r₁ :: rs' => go fuel (r₁ :: rs')
      | l₁ :: ls', r₁ :: rs' => do
        let tl ← go fuel (l₁ :: ls')
        let tr ← go fuel (r₁ :: rs')
        pure (.branch tl tr)

@[simp] theorem treeOfCodebook_nil {α : Type*} :
    treeOfCodebook ([] : List (α × List Bool)) = none := rfl

@[simp] theorem treeOfCodebook_singleton {α : Type*} (a : α) (c : List Bool) :
    treeOfCodebook [(a, c)] = some (.leaf a) := rfl

theorem treeOfCodebook_eq_none_iff {α : Type*} {pairs : List (α × List Bool)} :
    treeOfCodebook pairs = none ↔ pairs = [] := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hgo (fuel : ℕ) (ps : List (α × List Bool)) (hnone : treeOfCodebook.go fuel ps = none) :
      ps = [] := by
    fun_induction treeOfCodebook.go fuel ps
    all_goals try solve | simp_all
    · rename_i ih1 ih2
      simp only [Bind.bind, Pure.pure, Option.bind_eq_none_iff, reduceCtorEq, imp_false] at hnone
      have ⟨_, h1⟩ := Option.ne_none_iff_exists'.mp fun h' => List.cons_ne_nil _ _ (ih1 h')
      have ⟨_, h2⟩ := Option.ne_none_iff_exists'.mp fun h' => List.cons_ne_nil _ _ (ih2 h')
      exact (hnone _ h1 _ h2).elim
  rcases pairs with _ | ⟨⟨_, _⟩, _ | _⟩
  · rfl
  · simp [treeOfCodebook] at h
  · exact hgo _ _ h

private theorem eq_of_bitChild_step {α : Type*} {bit : Bool} {p q : α × List Bool}
    (h : (p.2.casesOn none fun b bs => if b = bit then some (p.1, bs) else none) = some q) :
    p = (q.1, bit :: q.2) := by
  rcases p with ⟨a, _ | ⟨b, bs⟩⟩ <;> rcases q with ⟨c, cs⟩ <;> simp_all

private theorem partition_children_of_ne_nil {α β : Type*} [AddCommMonoid β]
    (w : α → β) {ps : List (α × List Bool)} (hne : ∀ p ∈ ps, p.2 ≠ []) :
    let ls := ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = false then some (p.1, bs) else none
    let rs := ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = true then some (p.1, bs) else none
    ((ls ++ rs).map Prod.fst).Perm (ps.map Prod.fst) ∧
      (ps.map fun p => p.2.length • w p.1).sum =
        (ls.map fun p => p.2.length • w p.1).sum +
          (rs.map fun p => p.2.length • w p.1).sum +
          (ps.map fun p => w p.1).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨a, _ | ⟨b, bs⟩⟩
    · exact absurd rfl (hne (a, []) List.mem_cons_self)
    · obtain ⟨hperm, hcost⟩ := ih (fun q hq => hne q (.tail _ hq))
      cases b
      · simp only [List.filterMap_cons, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.map_cons, List.sum_cons, List.length_cons, succ_nsmul, hcost]
        exact ⟨hperm.cons a, by ac_rfl⟩
      · simp only [List.filterMap_cons, Bool.true_eq_false, ↓reduceIte,
          List.map_append, List.map_cons, List.sum_cons, List.length_cons, succ_nsmul, hcost]
        rw [List.map_append] at hperm
        refine ⟨List.perm_middle.trans (hperm.cons a), ?_⟩
        rw [add_left_comm _ (bs.length • w a), add_assoc (bs.length • w a),
          add_assoc (bs.length • w a), add_left_comm (w a)]

/-- On any nonempty prefix-incomparable codebook `pairs`, `treeOfCodebook pairs` succeeds and
produces a full binary `CodeTree α` with the same leaf multiset and at most the same weighted
path length under nonnegative weights. -/
theorem treeOfCodebook_spec {α β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {pairs : List (α × List Bool)} (hne : pairs ≠ [])
    (hinc : (pairs.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁))
    {w : α → β} (hw : ∀ p ∈ pairs, 0 ≤ w p.1) :
    ∃ T, treeOfCodebook pairs = some T ∧
      T.leaves.Perm (pairs.map Prod.fst) ∧
      T.weightedPathLength w ≤ (pairs.map fun p => p.2.length • w p.1).sum := by
  let bitLen (ps : List (α × List Bool)) : ℕ := (ps.map fun p => p.2.length).sum
  suffices ∀ fuel ps, bitLen ps ≤ fuel → ps ≠ [] →
      (ps.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) →
      (∀ p ∈ ps, 0 ≤ w p.1) →
      ∃ T, treeOfCodebook.go fuel ps = some T ∧ T.leaves.Perm (ps.map Prod.fst) ∧
        T.weightedPathLength w ≤ (ps.map fun p => p.2.length • w p.1).sum from
    (show treeOfCodebook pairs = treeOfCodebook.go (bitLen pairs) pairs by
      rcases pairs with _ | ⟨⟨_, _⟩, _ | _⟩ <;> simp [treeOfCodebook, treeOfCodebook.go, bitLen]) ▸
      this _ _ le_rfl hne hinc hw
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro ps hle hne' hpw hw'
    rcases ps with _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩
    · exact absurd rfl hne'
    · exact ⟨.leaf p₁.1, by cases fuel <;> rfl, .refl _,
        by simpa using nsmul_nonneg (hw' p₁ List.mem_cons_self) p₁.2.length⟩
    · have hnn : ∀ p ∈ p₁ :: p₂ :: rest, p.2 ≠ [] := fun p hp hnil => by
        have h1 := (List.pairwise_cons.mp hpw).1
        rcases List.mem_cons.mp hp with rfl | h
        · exact (h1 p₂.2 List.mem_cons_self).1 (hnil ▸ List.nil_prefix)
        · exact (h1 p.2 (List.mem_map_of_mem h)).2 (hnil ▸ List.nil_prefix)
      cases fuel with
      | zero =>
        have : p₁.2.length = 0 := by simp only [bitLen, List.map_cons, List.sum_cons] at hle; omega
        exact (hnn p₁ List.mem_cons_self (List.length_eq_zero_iff.mp this)).elim
      | succ fuel =>
        obtain ⟨hperm, hcost⟩ := partition_children_of_ne_nil w hnn
        have hlen := (partition_children_of_ne_nil (fun _ => (1 : ℕ)) hnn).2
        simp only [smul_eq_mul, mul_one] at hlen
        have hchild (b : Bool) {q qs}
            (hch : ((p₁ :: p₂ :: rest).filterMap fun p =>
              p.2.casesOn none fun c cs => if c = b then some (p.1, cs) else none) = q :: qs) :=
          ih fuel (Nat.lt_succ_self fuel) (q :: qs)
            (by
              cases b <;>
                simp only [bitLen, List.map_cons, List.sum_cons, hch] at hlen hle ⊢ <;> omega)
            (List.cons_ne_nil _ _)
            (hch ▸ List.pairwise_map.mpr ((List.pairwise_map.mp hpw).filterMap _
              fun _ _ hr _ hq _ hq' => by
                simpa [eq_of_bitChild_step hq, eq_of_bitChild_step hq'] using hr))
            fun p hp => let ⟨p', hp', h⟩ := List.mem_filterMap.mp (hch ▸ hp)
              congrArg Prod.fst (eq_of_bitChild_step h) ▸ hw' p' hp'
        have hnonneg := List.sum_nonneg (List.forall_mem_map.mpr hw')
        dsimp only [treeOfCodebook.go]
        split
        · next hL hR => simpa [hL, hR] using hperm.length_eq
        · next l₁ ls' hL hR =>
          obtain ⟨tl, htl, hpermL, hwplL⟩ := hchild false hL
          simp only [hL, hR, List.append_nil, List.map_nil, List.sum_nil, add_zero] at hperm hcost
          exact ⟨tl, htl, hpermL.trans hperm, hcost ▸ le_add_of_le_of_nonneg hwplL hnonneg⟩
        · next r₁ rs' hL hR =>
          obtain ⟨tr, htr, hpermR, hwplR⟩ := hchild true hR
          simp only [hL, hR, List.nil_append, List.map_nil, List.sum_nil, zero_add] at hperm hcost
          exact ⟨tr, htr, hpermR.trans hperm, hcost ▸ le_add_of_le_of_nonneg hwplR hnonneg⟩
        · next l₁ ls' r₁ rs' hL hR =>
          obtain ⟨tl, htl, hpermL, hwplL⟩ := hchild false hL
          obtain ⟨tr, htr, hpermR, hwplR⟩ := hchild true hR
          rw [hL, hR] at hperm hcost
          have hp := (List.map_append ▸ hpermL.append hpermR).trans hperm
          refine ⟨.branch tl tr, by simp [htl, htr], hp, ?_⟩
          rw [CodeTree.weightedPathLength_branch, ← CodeTree.weight_branch,
            CodeTree.weight_eq_sum_leaves, CodeTree.leaves_branch, (hp.map w).sum_eq,
            List.map_map, hcost]
          exact add_le_add (add_le_add hwplL hwplR) le_rfl

/-- **Prefix-Free Code Tree Reduction**: every nonempty finite injective prefix-free binary code on
`syms` admits a full binary `CodeTree α` with the same leaf symbols and at most the same weighted
path length under nonnegative weights. -/
theorem exists_codeTree_of_isPrefixFree {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms}))
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a) :
    ∃ T : CodeTree α,
      T.leaves.Perm syms ∧
      T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum := by
  have hinc : ((syms.map fun a => (a, code a)).map Prod.snd).Pairwise
      (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
    rw [List.map_map, List.pairwise_map]
    exact hnodup.imp_of_mem fun ha hb hab =>
      ⟨fun hp => hab (hinj ha hb (hpf _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hp)),
        fun hp => hab (hinj hb ha (hpf _ ⟨_, hb, rfl⟩ _ ⟨_, ha, rfl⟩ hp)).symm⟩
  obtain ⟨T, _, hperm, hwpl⟩ := treeOfCodebook_spec (mt List.map_eq_nil_iff.mp hne) hinc
    (List.forall_mem_map.mpr hw)
  exact ⟨T, by simpa [List.map_map, Function.comp_def] using hperm,
    by simpa [List.map_map, Function.comp_def] using hwpl⟩

/-- **McMillan Code Tree Reduction** (derived from McMillan's forward inequality [McMillan1956] /
[CoverThomas2006], Theorem 5.5.1 in Mathlib together with the finite binary Kraft converse of
Theorem 5.2.1 and `exists_codeTree_of_isPrefixFree`): every finite injective uniquely decodable
binary ($D = 2$) code on at least two distinct symbols (`2 ≤ syms.length`) admits a full binary
`CodeTree α` with the same leaf symbols, a uniquely decodable codebook
(`InformationTheory.IsUniquelyDecodable T.codewordSet`), and at most the same weighted path length
under nonnegative weights over any ordered additive commutative monoid `β`.

The hypothesis `2 ≤ syms.length` is necessary for the `CodeTree` representation: on a 1-symbol
alphabet, the only full binary tree `CodeTree.leaf a` assigns the empty codeword `[]`
(`codewordSet = {[]}`), which satisfies `InformationTheory.IsPrefixFree` in Mathlib but violates
`InformationTheory.IsUniquelyDecodable.epsilon_notMem`, whereas every uniquely decodable 1-symbol
code has length at least `1`. -/
theorem exists_codeTree_of_isUniquelyDecodable {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms}))
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a) :
    ∃ T : CodeTree α,
      T.leaves.Perm syms ∧
      InformationTheory.IsUniquelyDecodable T.codewordSet ∧
      T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum := by
  classical
  have hS : InformationTheory.IsUniquelyDecodable
      ((syms.toFinset.image code : Finset (List Bool)) : Set (List Bool)) := by
    simpa [Finset.coe_image, List.coe_toFinset] using hud
  have hmc := hS.finsetSum_one_div_card_pow_length_le_one
  rw [Fintype.card_bool, Nat.cast_ofNat,
    Finset.sum_image ((List.coe_toFinset syms).symm ▸ hinj)] at hmc
  obtain ⟨code', hinj', hpf', hlen'⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one syms.toFinset (fun a => (code a).length)).mpr hmc
  rw [List.coe_toFinset] at hinj' hpf'
  obtain ⟨T, hperm, hwpl⟩ := exists_codeTree_of_isPrefixFree (List.ne_nil_of_length_pos (by omega))
    hnodup hinj' hpf' hw
  exact ⟨T, hperm, T.isUniquelyDecodable_codewordSet_iff.mpr (hperm.length_eq.symm ▸ h2), by
    rwa [← List.map_congr_left fun a ha => congrArg (· • w a) (hlen' a (List.mem_toFinset.mpr ha))]⟩

end Cslib.Algorithms.Lean.Huffman
