/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.Kraft

/-!
# Optimality of Huffman Coding

This module formalizes the relational specification of Huffman tree construction (`IsHuffmanBuild`)
and proves its optimality over:

1. **All full binary `CodeTree α`s** (`IsHuffmanBuild.weightedPathLength_le`, formalizing
   [Huffman1952] and [CLRS2009], Lemmas 16.2–16.3 and Theorem 16.4), over any ordered additive
   commutative monoid `β` (`ℕ`, `ℤ`, `ℚ`, `ℝ`, ...) without requiring `DecidableEq α`,
   `LinearOrder β`, or nonnegativity of symbol weights.
2. **All finite injective `InformationTheory.IsPrefixFree` binary codes**
   (`IsHuffmanBuild.weightedPathLength_le_of_isPrefixFree`) under nonnegative weights, via unary
   trie compaction (`exists_codeTree_of_isPrefixFree`).
3. **All finite injective `InformationTheory.IsUniquelyDecodable` binary codes on at least two
   symbols** (`IsHuffmanBuild.weightedPathLength_le_of_isUniquelyDecodable`, requiring
   `2 ≤ syms.length` and proving `InformationTheory.IsUniquelyDecodable T.codewordSet`) under
   nonnegative weights, via Mathlib's Kraft–McMillan inequality and our constructive binary Kraft
   converse (`exists_codeTree_of_isUniquelyDecodable`, [McMillan1956]; [CoverThomas2006],
   Theorem 5.8.1, specialized to binary alphabet `Bool`, $D = 2$, and generalized from real
   probability weights to any ordered additive commutative monoid `β`). On a 1-symbol alphabet,
   `CodeTree.leaf a` has `codewordSet = {[]}`, which satisfies Mathlib's `IsPrefixFree` but not
   `IsUniquelyDecodable`.

## Proof architecture

Rather than indexing into trees via `[DecidableEq α]` (which creates nine-way aliasing casework and
breaks on duplicate symbols during intermediate merges), we represent a competitor over an
intermediate forest `F : List (CodeTree α)` as a *skeleton* `S : CodeTree (CodeTree α)` with
`S.leaves.Perm F`. Rotating deeper subtrees leftward (`rotateDeepestLeft`) places a maximum-depth
sibling cherry at the first two leaf slots without changing `weightedPathLength`, relabeling moves a
minimum-weight pair `(t₁, t₂)` into that cherry without increasing cost (Lemma 16.2), and
contracting the cherry via `LeftCherryAtDepth` leaves `CodeTree.join` unchanged
(`LeftCherryAtDepth.join_contract_eq`) while also satisfying the additive shift identity of
Lemma 16.3.

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.IsMinPair`: two trees in a forest have minimum weight among all
  remaining trees.
* `Cslib.Algorithms.Lean.Huffman.IsHuffmanBuild`: relational trace of greedy Huffman forest merges.
* `Cslib.Algorithms.Lean.Huffman.LeftCherryAtDepth`: witness that a `CodeTree` has a sibling cherry
  at the bottom of its leftmost spine at a specified depth, paired with its contraction context.

## Main results

* `Cslib.Algorithms.Lean.Huffman.exists_cherry_weightedPathLength_le`: greedy-choice exchange lemma
  ([CLRS2009], Lemma 16.2).
* `Cslib.Algorithms.Lean.Huffman.LeftCherryAtDepth.weightedPathLength_eq_contract_add`: cherry
  contraction path-length identity ([CLRS2009], Lemma 16.3).
* `Cslib.Algorithms.Lean.Huffman.IsHuffmanBuild.weightedPathLength_le`: optimality among all full
  binary `CodeTree`s ([CLRS2009], Theorem 16.4).
* `Cslib.Algorithms.Lean.Huffman.IsHuffmanBuild.weightedPathLength_le_of_isPrefixFree`: optimality
  among all injective `InformationTheory.IsPrefixFree` binary codes.
* `Cslib.Algorithms.Lean.Huffman.IsHuffmanBuild.weightedPathLength_le_of_isUniquelyDecodable`:
  feasibility (`IsUniquelyDecodable T.codewordSet`) and optimality among all injective
  `InformationTheory.IsUniquelyDecodable` binary codes for `2 ≤ syms.length`.

## References

* [Huffman1952] David A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes*, 1952.
* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms* (3rd ed.), Section 16.3, Lemmas 16.2–16.3 and Theorem 16.4, 2009.
* [CoverThomas2006] Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory* (2nd ed.),
  Section 5.8, Theorem 5.8.1, 2006.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-! ## Relational specification of Huffman tree construction -/

/-- `(t₁, t₂)` is a minimum-weight pair extracted from forest `F` leaving `F_rest`. -/
structure IsMinPair {α β : Type*} [Add β] [LE β] (w : α → β)
    (F : List (CodeTree α)) (t₁ t₂ : CodeTree α) (F_rest : List (CodeTree α)) : Prop where
  /-- Extracting `t₁` and `t₂` from `F` leaves `F_rest` up to permutation. -/
  perm : F.Perm (t₁ :: t₂ :: F_rest)
  /-- Both `t₁` and `t₂` have weight at most every remaining tree in `F_rest`. -/
  weight_le : ∀ t ∈ F_rest, t₁.weight w ≤ t.weight w ∧ t₂.weight w ≤ t.weight w

/-- `IsHuffmanBuild w F T` holds when `T` is obtained from the non-empty forest `F` by repeatedly
merging a minimum-weight pair of trees ([Huffman1952]; [CLRS2009], Section 16.3). -/
inductive IsHuffmanBuild {α β : Type*} [Add β] [LE β] (w : α → β) :
    List (CodeTree α) → CodeTree α → Prop
  | single (t : CodeTree α) : IsHuffmanBuild w [t] t
  | step {F F_rest : List (CodeTree α)} {t₁ t₂ T : CodeTree α} :
      IsMinPair w F t₁ t₂ F_rest →
      IsHuffmanBuild w (.branch t₁ t₂ :: F_rest) T →
      IsHuffmanBuild w F T

theorem IsHuffmanBuild.leaves_perm_flatten {α β : Type*} [Add β] [LE β] {w : α → β}
    {F : List (CodeTree α)} {T : CodeTree α} (h : IsHuffmanBuild w F T) :
    T.leaves.Perm (F.map CodeTree.leaves).flatten := by
  induction h with
  | single => simp
  | step hmin _ ih =>
    exact List.Perm.trans (by simpa [List.append_assoc] using ih) (hmin.perm.symm.map _).flatten

theorem IsHuffmanBuild.leaves_perm {α β : Type*} [Add β] [LE β] {w : α → β}
    {syms : List α} {T : CodeTree α} (h : IsHuffmanBuild w (syms.map .leaf) T) :
    T.leaves.Perm syms := by
  simpa [Function.comp_def, ← List.flatMap_def] using h.leaves_perm_flatten

theorem IsHuffmanBuild.map {α₁ α₂ β : Type*} [Add β] [LE β]
    {w₁ : α₁ → β} {w₂ : α₂ → β} {f : α₁ → α₂} (hw : ∀ a, w₂ (f a) = w₁ a)
    {F : List (CodeTree α₁)} {T : CodeTree α₁} (h : IsHuffmanBuild w₁ F T) :
    IsHuffmanBuild w₂ (F.map (CodeTree.map f)) (T.map f) := by
  induction h with
  | single t => exact .single (t.map f)
  | step hmin _ ih =>
    exact .step ⟨hmin.perm.map _, by simpa [CodeTree.weight_map _ hw] using hmin.weight_le⟩ ih

/-! ## Monoid rearrangement and depth-weighted list swaps -/

/-- Subtraction-free rearrangement inequality: if `d₁ ≤ d₂` and `w₁ ≤ w₂`, assigning the larger
depth `d₂` to the smaller weight `w₁` does not exceed assigning `d₂` to `w₂`. -/
theorem rearrangement_nsmul_le {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {w₁ w₂ : β} (hw : w₁ ≤ w₂) :
    d₂ • w₁ + d₁ • w₂ ≤ d₁ • w₁ + d₂ • w₂ := by
  rw [← Nat.add_sub_of_le hd, add_nsmul, add_nsmul, add_right_comm, add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (nsmul_le_nsmul_right hw (d₂ - d₁)))

private def zipCost {γ β : Type*} [AddCommMonoid β] (W : γ → β)
    (xs : List γ) (ds : List ℕ) : β :=
  ((xs.zip ds).map fun p => p.2 • W p.1).sum

private theorem exists_move_head_le {γ β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (W : γ → β) {x u : γ} {R tail : List γ} {D : ℕ} {ds : List ℕ}
    (hperm : (x :: R).Perm (u :: tail)) (hlen : tail.length = ds.length)
    (hD : ∀ d ∈ ds, d ≤ D) (hw : u ∈ R → W x ≤ W u) :
    ∃ tail', tail'.Perm R ∧
      zipCost W (x :: tail') (D :: ds) ≤ zipCost W (u :: tail) (D :: ds) := by
  rcases eq_or_ne x u with rfl | hne
  · exact ⟨tail, hperm.cons_inv.symm, le_rfl⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem
    ((List.mem_cons.mp (hperm.subset List.mem_cons_self)).resolve_left hne)
  obtain ⟨d, d₂, hd⟩ := List.exists_cons_of_ne_nil (by simp [← hlen] : ds.drop l₁.length ≠ [])
  have hwu := hw ((List.mem_cons.mp (hperm.symm.subset List.mem_cons_self)).resolve_left hne.symm)
  refine ⟨l₁ ++ u :: l₂, (hperm.trans ((List.perm_middle.cons u).trans
    ((List.Perm.swap x u _).trans (List.perm_middle.symm.cons x)))).cons_inv.symm, ?_⟩
  rw [← List.take_append_drop l₁.length ds, hd]
  simp only [zipCost, List.zip_cons_cons,
    List.zip_append (show l₁.length = (ds.take l₁.length).length by simp [← hlen]),
    List.map_cons, List.map_append, List.sum_cons, List.sum_append,
    add_left_comm (D • W x), add_left_comm (D • W u)]
  refine add_le_add le_rfl ?_
  rw [← add_assoc, ← add_assoc, add_comm (d • W u)]
  exact add_le_add
    (rearrangement_nsmul_le (hD d (List.mem_of_mem_drop (hd ▸ List.mem_cons_self))) hwu) le_rfl

/-- Moving a minimum-weight pair `(x, y)` into the first two leaf slots `(D, D)` of a depth profile
`D :: D :: es` (`∀ d ∈ es, d ≤ D`) never increases `zipCost`. -/
private theorem exists_perm_tail_zipCost_le {γ β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (W : γ → β) {x y : γ} {F_rest : List γ}
    {u v : γ} {tail : List γ} {D : ℕ} {es : List ℕ}
    (hperm : (x :: y :: F_rest).Perm (u :: v :: tail))
    (hmin : ∀ z ∈ F_rest, W x ≤ W z ∧ W y ≤ W z)
    (hlen : tail.length = es.length)
    (hD : ∀ d ∈ es, d ≤ D) :
    ∃ tail' : List γ, tail'.Perm F_rest ∧
      zipCost W (x :: y :: tail') (D :: D :: es) ≤
        zipCost W (u :: v :: tail) (D :: D :: es) := by
  rcases (List.mem_cons.mp (hperm.symm.subset List.mem_cons_self)).elim
    (fun h => Or.inr (h ▸ le_rfl))
    fun hu => (List.mem_cons.mp hu).imp id fun h => (hmin u h).1 with rfl | hwu
  · obtain ⟨t', htp, hle⟩ := exists_move_head_le W (((List.Perm.swap x u _).trans hperm).cons_inv)
      hlen hD fun h => (hmin _ h).1
    exact ⟨t', htp, (add_left_comm (D • W x) (D • W u) _).trans_le (add_le_add le_rfl hle)⟩
  · obtain ⟨t₀, hp, hle₁⟩ := exists_move_head_le W hperm (by simp [hlen])
      (List.forall_mem_cons.mpr ⟨le_rfl, hD⟩) fun _ => hwu
    obtain ⟨v', t, rfl⟩ := List.exists_cons_of_length_eq_add_one hp.length_eq
    obtain ⟨t', htp, hle₂⟩ := exists_move_head_le W hp.symm
      (by grind [hp.length_eq, hperm.length_eq]) hD fun h => (hmin _ h).2
    exact ⟨t', htp, (add_le_add le_rfl hle₂).trans hle₁⟩

/-! ## Maximum-depth leftward rotation, relabeling, and cherry contraction -/

/-- Rotate deeper subtrees to the left so that the leftmost spine ends in a sibling cherry at depth
`T.maxDepth`. -/
def rotateDeepestLeft {δ : Type*} : CodeTree δ → CodeTree δ
  | .leaf a => .leaf a
  | .branch l r =>
    if r.maxDepth ≤ l.maxDepth then
      .branch (rotateDeepestLeft l) r
    else
      .branch (rotateDeepestLeft r) l

@[simp] theorem maxDepth_rotateDeepestLeft {δ : Type*} (T : CodeTree δ) :
    (rotateDeepestLeft T).maxDepth = T.maxDepth := by
  fun_induction rotateDeepestLeft T <;> simp_all [CodeTree.maxDepth, Nat.max_comm]

theorem leaves_rotateDeepestLeft_perm {δ : Type*} (T : CodeTree δ) :
    (rotateDeepestLeft T).leaves.Perm T.leaves := by
  fun_induction rotateDeepestLeft T
  exacts [.refl _, List.Perm.append_right _ ‹_›,
    (List.Perm.append_right _ ‹_›).trans List.perm_append_comm]

theorem weightedPathLength_rotateDeepestLeft {δ β : Type*} [AddCommMonoid β]
    (W : δ → β) (T : CodeTree δ) :
    (rotateDeepestLeft T).weightedPathLength W = T.weightedPathLength W := by
  fun_induction rotateDeepestLeft T
  all_goals simp_all [CodeTree.weight_eq_of_leaves_perm W (leaves_rotateDeepestLeft_perm _)]
  ac_rfl

/-- `LeftCherryAtDepth T D u v C` witnesses that `T` has the sibling cherry
`.branch (.leaf u) (.leaf v)` at depth `D` along its leftmost spine, with contraction context `C`
replacing that cherry by `.leaf z`. -/
inductive LeftCherryAtDepth {δ : Type*} :
    CodeTree δ → ℕ → δ → δ → (δ → CodeTree δ) → Prop
  | base (u v : δ) :
      LeftCherryAtDepth (.branch (.leaf u) (.leaf v)) 1 u v (fun z => .leaf z)
  | left {l r : CodeTree δ} {d : ℕ} {u v : δ} {C : δ → CodeTree δ} :
      LeftCherryAtDepth l d u v C →
      LeftCherryAtDepth (.branch l r) (d + 1) u v (fun z => .branch (C z) r)

theorem exists_leftCherryAtDepth_rotateDeepestLeft {δ : Type*} (l r : CodeTree δ) :
    ∃ u v C, LeftCherryAtDepth (rotateDeepestLeft (CodeTree.branch l r))
      (CodeTree.branch l r).maxDepth u v C := by
  suffices ∀ T : CodeTree δ, 1 ≤ T.maxDepth →
      ∃ u v C, LeftCherryAtDepth (rotateDeepestLeft T) T.maxDepth u v C from
    this (.branch l r) (by simp [CodeTree.maxDepth])
  intro T h1
  fun_induction rotateDeepestLeft T with
  | case1 => simp [CodeTree.maxDepth] at h1
  | case2 a b hcmp ih | case3 b a hcmp ih =>
    rcases a with u | ⟨_, _⟩
    · rcases b with v | ⟨_, _⟩ <;>
        [exact ⟨u, v, .leaf, .base u v⟩; simp [CodeTree.maxDepth] at hcmp]
    · obtain ⟨u, v, C, hC⟩ := ih (by simp [CodeTree.maxDepth])
      refine ⟨u, v, fun z => .branch (C z) b, ?_⟩
      convert hC.left
      grind [CodeTree.maxDepth]

theorem LeftCherryAtDepth.leaves_and_depths {δ : Type*} {T : CodeTree δ} {D : ℕ} {u v : δ}
    {C : δ → CodeTree δ} (h : LeftCherryAtDepth T D u v C) :
    ∃ tail ds,
      T.leaves = u :: v :: tail ∧
      (∀ z, (C z).leaves = z :: tail) ∧
      T.leafDepths.map Prod.snd = D :: D :: ds ∧
      tail.length = ds.length := by
  induction h with
  | base => exact ⟨[], [], rfl, fun _ => rfl, rfl, rfl⟩
  | @left _ r _ _ _ _ _ ih =>
    obtain ⟨tail_l, ds_l, hl, hC, hd, hlen⟩ := ih
    have h' := congrArg (fun L => L.map (· + 1) ++ (r.leafDepths.map Prod.snd).map (· + 1)) hd
    exact ⟨tail_l ++ r.leaves, ds_l.map (· + 1) ++ (r.leafDepths.map Prod.snd).map (· + 1),
      by simp [hl], fun z => by simp [hC],
      by simpa [CodeTree.leafDepths, Function.comp_def] using h',
      by simp [hlen, ← CodeTree.map_fst_leafDepths]⟩

/-- Relabel the leaves of `T` left-to-right from `xs`. -/
private def relabel {δ γ : Type*} (fb : γ) : CodeTree δ → List γ → CodeTree γ
  | .leaf _, [] => .leaf fb
  | .leaf _, a :: _ => .leaf a
  | .branch l r, xs =>
    .branch (relabel fb l (xs.take l.leaves.length)) (relabel fb r (xs.drop l.leaves.length))

private theorem LeftCherryAtDepth.relabel_spec {δ γ : Type*} {T : CodeTree δ} {D : ℕ} {u v : δ}
    {C : δ → CodeTree δ} (h : LeftCherryAtDepth T D u v C) (x y : γ) (rest : List γ) :
    ∃ C' : γ → CodeTree γ, LeftCherryAtDepth (relabel x T (x :: y :: rest)) D x y C' := by
  induction h generalizing rest with
  | base => exact ⟨.leaf, .base x y⟩
  | @left l r _ _ _ _ hl ih =>
    obtain ⟨tail_l, _, hl_leaves, _⟩ := hl.leaves_and_depths
    obtain ⟨C'_l, hC'_l⟩ := ih (rest.take tail_l.length)
    exact ⟨fun z => .branch (C'_l z) (relabel x r (rest.drop tail_l.length)),
      by simpa [relabel, hl_leaves] using hC'_l.left⟩

/-- **Greedy-Choice Exchange Lemma** ([CLRS2009], Lemma 16.2): in any full binary tree `S` whose
leaves contain a minimum-weight pair `(x, y)` (`∀ z ∈ F_rest, W x ≤ W z ∧ W y ≤ W z`), rotating and
swapping `(x, y)` into a maximum-depth sibling cherry produces a tree `S'` with the same leaf
multiset and `S'.weightedPathLength W ≤ S.weightedPathLength W`. -/
theorem exists_cherry_weightedPathLength_le {γ β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (W : γ → β) {x y : γ} {F_rest : List γ} (S : CodeTree γ)
    (hperm : S.leaves.Perm (x :: y :: F_rest))
    (hmin : ∀ z ∈ F_rest, W x ≤ W z ∧ W y ≤ W z) :
    ∃ (S' : CodeTree γ) (C' : γ → CodeTree γ) (tail' : List γ),
      LeftCherryAtDepth S' S.maxDepth x y C' ∧
      S'.leaves = x :: y :: tail' ∧
      tail'.Perm F_rest ∧
      (∀ z, (C' z).leaves = z :: tail') ∧
      S'.weightedPathLength W ≤ S.weightedPathLength W := by
  cases S with
  | leaf => exact absurd hperm.length_eq (by simp)
  | branch l r =>
    let S₁ := rotateDeepestLeft (CodeTree.branch l r)
    obtain ⟨u, v, _, hC⟩ := exists_leftCherryAtDepth_rotateDeepestLeft l r
    obtain ⟨tail, ds, hS₁_leaves, _, hS₁_depths, htail_len⟩ := hC.leaves_and_depths
    have hperm₁ :=
      hperm.symm.trans ((leaves_rotateDeepestLeft_perm _).symm.trans (.of_eq hS₁_leaves))
    obtain ⟨tail', htail'_perm, hle⟩ :=
      exists_perm_tail_zipCost_le W hperm₁ hmin htail_len fun d hd => by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp
          (hS₁_depths ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
        exact (CodeTree.snd_le_maxDepth_of_mem_leafDepths hp).trans_eq
          (maxDepth_rotateDeepestLeft _)
    have hrelabel : ∀ (T : CodeTree γ) (xs : List γ), xs.length = T.leaves.length →
        (relabel x T xs).leafDepths = xs.zip (T.leafDepths.map Prod.snd) := fun T => by
      induction T with
      | leaf => rintro (_ | ⟨_, _ | _⟩) hlen <;> simp [relabel, CodeTree.leafDepths] at hlen ⊢
      | branch a b iha ihb =>
        intro xs hlen
        simp only [CodeTree.leaves_branch, List.length_append] at hlen
        conv_rhs => rw [← List.take_append_drop a.leaves.length xs]
        rw [relabel, CodeTree.leafDepths, CodeTree.leafDepths, iha _ (by simp [hlen]),
          ihb _ (by simp [hlen]), List.map_append,
          List.zip_append (by grind [a.map_fst_leafDepths])]
        simp [List.zip_map_right, List.map_map, Function.comp_def, Prod.map_def]
    have hS'_depths :=
      hrelabel S₁ (x :: y :: tail') (by grind [htail'_perm.length_eq, hperm₁.length_eq])
    have hS'_leaves : (relabel x S₁ (x :: y :: tail')).leaves = x :: y :: tail' := by
      rw [← CodeTree.map_fst_leafDepths, hS'_depths, List.map_fst_zip
        (by grind [S₁.map_fst_leafDepths, htail'_perm.length_eq, hperm₁.length_eq])]
    obtain ⟨C', hC'⟩ := hC.relabel_spec x y tail'
    obtain ⟨_, _, hL', hC'_leaves, _⟩ := hC'.leaves_and_depths
    refine ⟨relabel x S₁ (x :: y :: tail'), C', tail', hC', hS'_leaves, htail'_perm, by grind, ?_⟩
    rw [← weightedPathLength_rotateDeepestLeft W (.branch l r),
      CodeTree.weightedPathLength_eq_sum_leafDepths, CodeTree.weightedPathLength_eq_sum_leafDepths,
      ← List.zip_unzip S₁.leafDepths, hS'_depths]
    simpa [S₁, hS₁_leaves, hS₁_depths, zipCost] using hle

theorem LeftCherryAtDepth.weight_contract_eq {γ β : Type*} [AddCommMonoid β]
    {S : CodeTree γ} {D : ℕ} {x y : γ} {C : γ → CodeTree γ}
    (h : LeftCherryAtDepth S D x y C) (W : γ → β) {z : γ} (hz : W z = W x + W y) :
    (C z).weight W = S.weight W := by
  induction h <;> simp_all

/-- **Cherry-Contraction Path-Length Identity** ([CLRS2009], Lemma 16.3): contracting a sibling
cherry `(x, y)` into a single leaf `z` of weight `W z = W x + W y` shifts `weightedPathLength` by
`W x + W y`. -/
theorem LeftCherryAtDepth.weightedPathLength_eq_contract_add {γ β : Type*} [AddCommMonoid β]
    {S : CodeTree γ} {D : ℕ} {x y : γ} {C : γ → CodeTree γ}
    (h : LeftCherryAtDepth S D x y C) (W : γ → β) {z : γ} (hz : W z = W x + W y) :
    S.weightedPathLength W = (C z).weightedPathLength W + (W x + W y) := by
  induction h with
  | base => simp
  | left hl ihl =>
    simp only [CodeTree.weightedPathLength_branch, ihl hz, hl.weight_contract_eq W hz]
    ac_rfl

/-- Contracting a sibling cherry `(t₁, t₂)` in a skeleton `CodeTree (CodeTree α)` into
`.leaf (.branch t₁ t₂)` leaves `CodeTree.join` *identical*. -/
theorem LeftCherryAtDepth.join_contract_eq {α : Type*} {S : CodeTree (CodeTree α)} {D : ℕ}
    {t₁ t₂ : CodeTree α} {C : CodeTree α → CodeTree (CodeTree α)}
    (h : LeftCherryAtDepth S D t₁ t₂ C) :
    (C (.branch t₁ t₂)).join = S.join := by
  induction h <;> simp_all [CodeTree.join]

/-! ## Main optimality theorems ([CLRS2009], Theorem 16.4; [CoverThomas2006], Theorem 5.8.1) -/

/-- **Skeleton Optimality of `IsHuffmanBuild`**: for any forest `F` and any skeleton
`S : CodeTree (CodeTree α)` with `S.leaves.Perm F`, a Huffman merge tree `T` built from `F` achieves
`T.weightedPathLength w ≤ S.join.weightedPathLength w`. -/
theorem IsHuffmanBuild.weightedPathLength_le_join {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {F : List (CodeTree α)} {T : CodeTree α}
    (hbuild : IsHuffmanBuild w F T)
    (S : CodeTree (CodeTree α)) (hS : S.leaves.Perm F) :
    T.weightedPathLength w ≤ S.join.weightedPathLength w := by
  induction hbuild generalizing S with
  | single => exact CodeTree.eq_leaf_of_leaves_perm_singleton hS ▸ le_rfl
  | @step _ _ t₁ t₂ _ hmin _ ih =>
    obtain ⟨S', C', tail', hC', hS'_leaves, htail'_perm, hC'_leaves, hwpl_le⟩ :=
      exists_cherry_weightedPathLength_le (CodeTree.weight w) S (hS.trans hmin.perm) hmin.weight_le
    refine (hC'.join_contract_eq ▸ ih _ (hC'_leaves _ ▸ htail'_perm.cons _)).trans ?_
    rw [CodeTree.weightedPathLength_join, CodeTree.weightedPathLength_join,
      (((List.Perm.of_eq hS'_leaves).trans (((htail'_perm.cons t₂).cons t₁).trans
        (hS.trans hmin.perm).symm)).map (CodeTree.weightedPathLength w)).sum_eq]
    exact add_le_add hwpl_le le_rfl

/-- **Optimality of Huffman Coding over Full Binary Code Trees** ([Huffman1952]; [CLRS2009],
Theorem 16.4): every tree `T` produced by `IsHuffmanBuild w (syms.map .leaf) T` minimizes
`weightedPathLength w` over all full binary trees `T'` whose leaf multiset is a permutation of
`syms`. -/
theorem IsHuffmanBuild.weightedPathLength_le {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α} {T : CodeTree α}
    (hbuild : IsHuffmanBuild w (syms.map .leaf) T)
    (T' : CodeTree α) (hT' : T'.leaves.Perm syms) :
    T.weightedPathLength w ≤ T'.weightedPathLength w := by
  simpa only [CodeTree.join_map_leaf] using hbuild.weightedPathLength_le_join
    (T'.map CodeTree.leaf) (CodeTree.leaves_map CodeTree.leaf T' ▸ hT'.map CodeTree.leaf)

/-- **Optimality of Huffman Coding over Prefix-Free Binary Codes** ([Huffman1952];
[CoverThomas2006], Section 5.8): under nonnegative symbol weights, a Huffman tree `T` achieves
weighted path length at most the weighted codeword length of *any* injective
`InformationTheory.IsPrefixFree` binary code on `syms`. -/
theorem IsHuffmanBuild.weightedPathLength_le_of_isPrefixFree {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : CodeTree α} (hbuild : IsHuffmanBuild w (syms.map .leaf) T)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms})) :
    T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum :=
  (exists_codeTree_of_isPrefixFree hne hnodup hinj hpf hw).elim fun T' ⟨hperm, hwpl⟩ =>
    (hbuild.weightedPathLength_le T' hperm).trans hwpl

/-- **Optimality of Huffman Coding over All Uniquely Decodable Binary Codes** ([McMillan1956];
[CoverThomas2006], Theorem 5.8.1 specialized to binary alphabet `Bool`, $D = 2$, and generalized to
arbitrary ordered additive commutative monoid weights `β`): on at least two distinct symbols
(`2 ≤ syms.length`) with nonnegative weights, a Huffman tree `T` produces a uniquely decodable
codebook (`InformationTheory.IsUniquelyDecodable T.codewordSet`) whose weighted path length is at
most the weighted codeword length of *any* injective `InformationTheory.IsUniquelyDecodable` binary
code on `syms`.

On a 1-symbol alphabet, the unique full binary tree `CodeTree.leaf a` has `codewordSet = {[]}`,
which is `InformationTheory.IsPrefixFree` in Mathlib (so
`IsHuffmanBuild.weightedPathLength_le_of_isPrefixFree` still applies) but not
`InformationTheory.IsUniquelyDecodable`. -/
theorem IsHuffmanBuild.weightedPathLength_le_of_isUniquelyDecodable {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : CodeTree α} (hbuild : IsHuffmanBuild w (syms.map .leaf) T)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    InformationTheory.IsUniquelyDecodable T.codewordSet ∧
      T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum :=
  (exists_codeTree_of_isUniquelyDecodable h2 hnodup hinj hud hw).elim fun T' ⟨hperm, _, hwpl⟩ =>
    ⟨T.isUniquelyDecodable_codewordSet_iff.mpr (hbuild.leaves_perm.length_eq.symm ▸ h2),
      (hbuild.weightedPathLength_le T' hperm).trans hwpl⟩

end Cslib.Algorithms.Lean.Huffman
