/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness.Internal.ParseTree

import Mathlib.Tactic.Ring

/-!
# Interval-DP Boolean encoding of binary parse trees (internal)

Internal index structures (`SplitIdx`, `NonUnitInt`, `BoolIdx`, `ChildSplit`, `ParentSplit`),
cardinality bounds, unified parse-tree node predicate `treeHasNode`, Boolean encoding `encodeTree`,
and validity predicate `IsValidTreeAssign` characterizing `Set.range encodeTree` bijectively for
degree `k ≥ 2`. Sibling `FormulaWitness` modules import this file privately so none of these
helpers enter the public API of
`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness`.
-/

public section

namespace Cslib.Circuits.Arithmetic.FormulaWitness.Internal

open Cslib.Circuits

/-- Non-unit intervals `[a, b)` with `0 ≤ a` and `a + 2 ≤ b ≤ k`. -/
@[ext]
structure NonUnitInt (k : ℕ) where
  /-- Left endpoint `a`. -/
  a : Fin (k + 1)
  /-- Right endpoint `b`. -/
  b : Fin (k + 1)
  /-- Interval length is at least `2`. -/
  h : a.val + 2 ≤ b.val
deriving DecidableEq

/-- Valid split triples `(a, m, b)` with `0 ≤ a < m < b ≤ k`. -/
@[ext]
structure SplitIdx (k : ℕ) where
  /-- Left endpoint `a`. -/
  a : Fin (k + 1)
  /-- Split point `m`. -/
  m : Fin (k + 1)
  /-- Right endpoint `b`. -/
  b : Fin (k + 1)
  /-- Strict ordering `a < m`. -/
  h₁ : a.val < m.val
  /-- Strict ordering `m < b`. -/
  h₂ : m.val < b.val
deriving DecidableEq

/-- The outer non-unit interval `[t.a, t.b)` spanned by a split triple `t`. -/
@[expose] def SplitIdx.int {k : ℕ} (t : SplitIdx k) : NonUnitInt k :=
  ⟨t.a, t.b, Nat.succ_le_of_lt (lt_of_le_of_lt t.h₁ t.h₂)⟩

/-- Finite enumeration of non-unit intervals in `[0, k]`. -/
instance instFintypeNonUnitInt (k : ℕ) : Fintype (NonUnitInt k) :=
  Fintype.ofEquiv {p : Fin (k + 1) × Fin (k + 1) // match p with | (a, b) => a.val + 2 ≤ b.val}
    { toFun := fun ⟨(a, b), h⟩ => ⟨a, b, h⟩
      invFun := fun I => ⟨(I.a, I.b), I.h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Finite enumeration of split triples in `[0, k]`. -/
instance instFintypeSplitIdx (k : ℕ) : Fintype (SplitIdx k) :=
  Fintype.ofEquiv
    {p : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) //
      match p with | (a, m, b) => a.val < m.val ∧ m.val < b.val}
    { toFun := fun ⟨(a, m, b), h₁, h₂⟩ => ⟨a, m, b, h₁, h₂⟩
      invFun := fun t => ⟨(t.a, t.m, t.b), ⟨t.h₁, t.h₂⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Boolean witness index type for degree `k` and `s` gates: split indicators plus
non-unit-interval gate indicators. -/
abbrev BoolIdx (s k : ℕ) : Type :=
  SplitIdx k ⊕ (NonUnitInt k × Fin s)

/-- At most `(k + 1) ^ 3` split triples exist in `[0, k]`. -/
theorem card_splitIdx_le (k : ℕ) : Fintype.card (SplitIdx k) ≤ (k + 1) ^ 3 := by
  have hinj : Function.Injective fun t : SplitIdx k => (t.a, t.m, t.b) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    exact SplitIdx.ext h.1 h.2.1 h.2.2
  refine (Fintype.card_le_of_injective _ hinj).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- At most `(k + 1) ^ 2` non-unit intervals exist in `[0, k]`. -/
theorem card_nonUnitInt_le (k : ℕ) : Fintype.card (NonUnitInt k) ≤ (k + 1) ^ 2 := by
  have hinj : Function.Injective fun I : NonUnitInt k => (I.a, I.b) := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    exact NonUnitInt.ext h.1 h.2
  exact (Fintype.card_le_of_injective _ hinj).trans_eq (by simp [sq])

/-- Total number of Boolean witness variables for degree `k` and `s` gates. -/
theorem card_boolIdx_le (s k : ℕ) :
    Fintype.card (BoolIdx s k) ≤ (k + 1) ^ 3 + (k + 1) ^ 2 * s := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact Nat.add_le_add (card_splitIdx_le k) (Nat.mul_le_mul_right s (card_nonUnitInt_le k))

/-- The root interval `[0, k)` for `2 ≤ k`. -/
@[expose] def rootInt {k : ℕ} (hk : 2 ≤ k) : NonUnitInt k :=
  ⟨⟨0, by omega⟩, ⟨k, by omega⟩, by simpa using hk⟩

/-- Candidate split triples `(I.a, m, I.b)` for a non-unit interval `I`. -/
abbrev ChildSplit (k : ℕ) (I : NonUnitInt k) : Type :=
  {t : SplitIdx k // t.a = I.a ∧ t.b = I.b}

/-- Candidate parent splits having `I` as left child `(I.a, I.b, c)` or right child
`(c, I.a, I.b)`. -/
abbrev ParentSplit (k : ℕ) (I : NonUnitInt k) : Type :=
  {t : SplitIdx k // (t.a = I.a ∧ t.m = I.b) ∨ (t.m = I.a ∧ t.b = I.b)}

/-- At most `k + 1` candidate child splits exist for a fixed non-unit interval `I`. -/
theorem card_childSplit_le (k : ℕ) (I : NonUnitInt k) :
    Fintype.card (ChildSplit k I) ≤ k + 1 := by
  have hinj : Function.Injective (fun t : ChildSplit k I => t.val.m) := fun t₁ t₂ h =>
    Subtype.ext (SplitIdx.ext (t₁.property.1.trans t₂.property.1.symm) h
      (t₁.property.2.trans t₂.property.2.symm))
  exact (Fintype.card_le_of_injective _ hinj).trans (by simp)

/-- At most `2 * (k + 1)` candidate parent splits exist for a fixed non-unit interval `I`. -/
theorem card_parentSplit_le (k : ℕ) (I : NonUnitInt k) :
    Fintype.card (ParentSplit k I) ≤ 2 * (k + 1) := by
  let f : ParentSplit k I → Fin (k + 1) ⊕ Fin (k + 1) := fun t =>
    if t.val.a = I.a ∧ t.val.m = I.b then .inl t.val.b else .inr t.val.a
  have hf : Function.Injective f := by
    intro t₁ t₂ h
    dsimp only [f] at h
    split_ifs at h with h1 h2 h2
    · exact Subtype.ext (SplitIdx.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
        (Sum.inl.inj h))
    · have h1' := t₁.property.resolve_left h1
      have h2' := t₂.property.resolve_left h2
      exact Subtype.ext (SplitIdx.ext (Sum.inr.inj h) (h1'.1.trans h2'.1.symm)
        (h1'.2.trans h2'.2.symm))
  exact (Fintype.card_le_of_injective f hf).trans (by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega)

private theorem ne_rootInt_iff {k : ℕ} (hk : 2 ≤ k) (I : NonUnitInt k) :
    I ≠ rootInt hk ↔ ¬ (I.a.val = 0 ∧ I.b.val = k) := by
  constructor
  · rintro hne ⟨ha, hb⟩
    exact hne (NonUnitInt.ext (Fin.ext ha) (Fin.ext hb))
  · rintro hne rfl
    exact hne ⟨rfl, rfl⟩

/-! ### Unified node predicate on parse trees -/

/-- Whether parse tree `T` anchored at `off` contains an internal node spanning `[a, b)` with
split point `mid` and multiplication gate `g`. -/
@[expose] def treeHasNode {s : ℕ} (off : ℕ) :
    {len : ℕ} → PTree s len → ℕ → ℕ → ℕ → Fin s → Prop
  | 1, .leaf, _, _, _, _ => False
  | len, .node m _ g₀ tl tr, a, mid, b, g =>
      (a = off ∧ mid = off + m.val ∧ b = off + len ∧ g = g₀) ∨
      treeHasNode off tl a mid b g ∨ treeHasNode (off + m.val) tr a mid b g

/-- Every internal node of `T` anchored at `off` satisfies `off ≤ a < mid < b ≤ off + len`. -/
theorem treeHasNode_bounds {s : ℕ} {off len a mid b : ℕ} {g : Fin s} {T : PTree s len}
    (h : treeHasNode off T a mid b g) : off ≤ a ∧ a < mid ∧ mid < b ∧ b ≤ off + len := by
  induction T generalizing off with
  | leaf => exact h.elim
  | @node k m hm _ tl tr ihl ihr =>
    have hmlt := m.isLt
    simp only [treeHasNode] at h
    rcases h with ⟨rfl, rfl, rfl, _⟩ | hl | hr
    · omega
    · have := ihl hl
      omega
    · have := ihr hr
      omega

scoped grind_pattern treeHasNode_bounds => treeHasNode off T a mid b g

/-- The root interval `[off, off + len)` of a node has uniquely its own split point and gate. -/
theorem treeHasNode_root_iff {s off len mid : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ g : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)} :
    treeHasNode off (.node m hm g₀ tl tr) off mid (off + len) g ↔
      mid = off + m.val ∧ g = g₀ := by
  have hmlt := m.isLt
  simp only [treeHasNode, true_and]
  constructor
  · rintro (⟨rfl, _, rfl⟩ | hl | hr)
    · exact ⟨rfl, rfl⟩
    · grind
    · grind
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

/-- Any node with `b ≤ off + m.val` in `.node m hm g₀ tl tr` lies in the left subtree `tl`. -/
theorem treeHasNode_node_left {s off len a mid b : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ g : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)} (hb : b ≤ off + m.val) :
    treeHasNode off (.node m hm g₀ tl tr) a mid b g ↔ treeHasNode off tl a mid b g := by
  have hmlt := m.isLt
  simp only [treeHasNode]
  grind

/-- Any node with `off + m.val ≤ a` in `.node m hm g₀ tl tr` lies in the right subtree `tr`. -/
theorem treeHasNode_node_right {s off len a mid b : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ g : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)} (ha : off + m.val ≤ a) :
    treeHasNode off (.node m hm g₀ tl tr) a mid b g ↔ treeHasNode (off + m.val) tr a mid b g := by
  simp only [treeHasNode]
  grind

private theorem treeHasNode_unique {s off len a m₁ m₂ b : ℕ} {g₁ g₂ : Fin s} {T : PTree s len}
    (h1 : treeHasNode off T a m₁ b g₁) (h2 : treeHasNode off T a m₂ b g₂) :
    m₁ = m₂ ∧ g₁ = g₂ := by
  induction T generalizing off with
  | leaf => exact h1.elim
  | @node k m hm g₀ tl tr ihl ihr =>
    simp only [treeHasNode] at h1
    rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | h1l | h1r
    · have ⟨hm', hg'⟩ := treeHasNode_root_iff.mp h2
      exact ⟨hm'.symm, hg'.symm⟩
    · exact ihl h1l ((treeHasNode_node_left (treeHasNode_bounds h1l).2.2.2).mp h2)
    · exact ihr h1r ((treeHasNode_node_right (treeHasNode_bounds h1r).1).mp h2)

private theorem treeHasNode_of_len_ge_two {s off len : ℕ} (hlen : 2 ≤ len) (T : PTree s len) :
    ∃ mid g, treeHasNode off T off mid (off + len) g := by
  cases T with
  | leaf => omega
  | node m _ g _ _ => exact ⟨off + m.val, g, treeHasNode_root_iff.mpr ⟨rfl, rfl⟩⟩

private theorem treeHasNode_iff_exists_parent {s off len a b : ℕ} {T : PTree s len}
    (hne : ¬ (a = off ∧ b = off + len)) (hlen : a + 2 ≤ b) :
    (∃ mid g, treeHasNode off T a mid b g) ↔
      (∃ c g, treeHasNode off T a b c g) ∨ (∃ c g, treeHasNode off T c a b g) := by
  induction T generalizing off with
  | leaf => simp [treeHasNode]
  | @node k m hm g₀ tl tr ihl ihr =>
    have hmlt := m.isLt
    simp only [treeHasNode]
    constructor
    · rintro ⟨mid, g, ⟨ha, _, hb, _⟩ | hl | hr⟩
      · exact absurd ⟨ha, hb⟩ hne
      · by_cases htop : a = off ∧ b = off + m.val
        · exact Or.inl ⟨off + k, g₀, Or.inl ⟨htop.1, htop.2, rfl, rfl⟩⟩
        · exact ((ihl htop).mp ⟨mid, g, hl⟩).imp (fun ⟨c, g', hc⟩ => ⟨c, g', Or.inr (Or.inl hc)⟩)
            (fun ⟨c, g', hc⟩ => ⟨c, g', Or.inr (Or.inl hc)⟩)
      · by_cases htop : a = off + m.val ∧ b = off + k
        · exact Or.inr ⟨off, g₀, Or.inl ⟨rfl, htop.1, htop.2, rfl⟩⟩
        · exact ((ihr (by omega)).mp ⟨mid, g, hr⟩).imp
            (fun ⟨c, g', hc⟩ => ⟨c, g', Or.inr (Or.inr hc)⟩)
            (fun ⟨c, g', hc⟩ => ⟨c, g', Or.inr (Or.inr hc)⟩)
    · rintro (⟨c, g, ⟨ha, hb, _, _⟩ | hl | hr⟩ | ⟨c, g, ⟨_, ha, hb, _⟩ | hl | hr⟩)
      · obtain ⟨mid, gl, hgl⟩ := treeHasNode_of_len_ge_two (off := off) (by omega : 2 ≤ m.val) tl
        exact ⟨mid, gl, Or.inr (Or.inl (by rwa [ha, hb]))⟩
      · obtain ⟨mid, g', hg'⟩ := (ihl (by grind)).mpr (Or.inl ⟨c, g, hl⟩)
        exact ⟨mid, g', Or.inr (Or.inl hg')⟩
      · obtain ⟨mid, g', hg'⟩ := (ihr (by grind)).mpr (Or.inl ⟨c, g, hr⟩)
        exact ⟨mid, g', Or.inr (Or.inr hg')⟩
      · obtain ⟨mid, gr, hgr⟩ :=
          treeHasNode_of_len_ge_two (off := off + m.val) (by omega : 2 ≤ k - m.val) tr
        rw [show off + m.val + (k - m.val) = off + k by omega] at hgr
        exact ⟨mid, gr, Or.inr (Or.inr (by rwa [ha, hb]))⟩
      · obtain ⟨mid, g', hg'⟩ := (ihl (by grind)).mpr (Or.inr ⟨c, g, hl⟩)
        exact ⟨mid, g', Or.inr (Or.inl hg')⟩
      · obtain ⟨mid, g', hg'⟩ := (ihr (by grind)).mpr (Or.inr ⟨c, g, hr⟩)
        exact ⟨mid, g', Or.inr (Or.inr hg')⟩

private theorem treeHasParent_unique {s off len a b a₁ m₁ b₁ a₂ m₂ b₂ : ℕ} {g₁ g₂ : Fin s}
    {T : PTree s len}
    (h1 : treeHasNode off T a₁ m₁ b₁ g₁) (h2 : treeHasNode off T a₂ m₂ b₂ g₂)
    (hp1 : (a₁ = a ∧ m₁ = b) ∨ (m₁ = a ∧ b₁ = b))
    (hp2 : (a₂ = a ∧ m₂ = b) ∨ (m₂ = a ∧ b₂ = b)) :
    a₁ = a₂ ∧ m₁ = m₂ ∧ b₁ = b₂ := by
  induction T generalizing off with
  | leaf => exact h1.elim
  | @node k m hm g₀ tl tr ihl ihr =>
    have hmlt := m.isLt
    simp only [treeHasNode] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl, _⟩ | h1 | h1 <;>
      rcases h2 with ⟨rfl, rfl, rfl, _⟩ | h2 | h2
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact ihl h1 h2 | exact ihr h1 h2 | grind

private def splitOfNode {s k mid : ℕ} {g : Fin s} {T : PTree s k} {I : NonUnitInt k}
    (h : treeHasNode 0 T I.a.val mid I.b.val g) : ChildSplit k I :=
  ⟨⟨I.a, ⟨mid, lt_trans (treeHasNode_bounds h).2.2.1 I.b.isLt⟩, I.b,
    (treeHasNode_bounds h).2.1, (treeHasNode_bounds h).2.2.1⟩, ⟨rfl, rfl⟩⟩

/-! ### Boolean encoding, validity predicate, and bijection -/

open Classical in
/-- Boolean-assignment encoding of a parse tree `T : PTree s k` on `BoolIdx s k`. -/
noncomputable def encodeTree {s k : ℕ} (T : PTree s k) : BoolIdx s k → Bool
  | .inl t => decide (∃ g, treeHasNode 0 T t.a.val t.m.val t.b.val g)
  | .inr (I, g) => decide (∃ mid, treeHasNode 0 T I.a.val mid I.b.val g)

/-- `encodeTree T (.inl t) = true` iff `T` has an internal node with split triple `t`. -/
theorem encodeTree_inl_eq_true {s k : ℕ} (T : PTree s k) (t : SplitIdx k) :
    encodeTree T (.inl t) = true ↔ ∃ g, treeHasNode 0 T t.a.val t.m.val t.b.val g := by
  classical
  simp [encodeTree]

/-- `encodeTree T (.inr (I, g)) = true` iff `T` has an internal node on `I` with gate `g`. -/
theorem encodeTree_inr_eq_true {s k : ℕ} (T : PTree s k) (I : NonUnitInt k) (g : Fin s) :
    encodeTree T (.inr (I, g)) = true ↔ ∃ mid, treeHasNode 0 T I.a.val mid I.b.val g := by
  classical
  simp [encodeTree]

/-- Validity predicate on `e : BoolIdx s k → Bool` characterizing `Set.range encodeTree`. -/
structure IsValidTreeAssign {s k : ℕ} (hk : 2 ≤ k) (e : BoolIdx s k → Bool) : Prop where
  /-- Each non-unit interval carries at most one active gate label. -/
  gateUnique : ∀ I : NonUnitInt k, ∀ g₁ g₂ : Fin s,
    e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂
  /-- The root interval `[0, k)` carries an active gate label. -/
  rootActive : ∃ g : Fin s, e (.inr (rootInt hk, g)) = true
  /-- Each non-unit interval has at most one active child split. -/
  childUnique : ∀ I : NonUnitInt k, ∀ t₁ t₂ : ChildSplit k I,
    e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂
  /-- A non-unit interval has an active gate iff it has an active child split. -/
  childIff : ∀ I : NonUnitInt k,
    (∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ChildSplit k I, e (.inl t.val) = true)
  /-- Every non-root non-unit interval has at most one active parent split. -/
  parentUnique : ∀ I : NonUnitInt k, I ≠ rootInt hk → ∀ t₁ t₂ : ParentSplit k I,
    e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂
  /-- Every non-root non-unit interval has an active gate iff it has an active parent split. -/
  parentIff : ∀ I : NonUnitInt k, I ≠ rootInt hk →
    ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ParentSplit k I, e (.inl t.val) = true))

/-- Every encoded parse tree `encodeTree T` satisfies `IsValidTreeAssign hk`. -/
theorem isValidTreeAssign_encodeTree {s k : ℕ} (hk : 2 ≤ k) (T : PTree s k) :
    IsValidTreeAssign hk (encodeTree T) where
  gateUnique I g₁ g₂ h1 h2 := by
    obtain ⟨_, hm1⟩ := (encodeTree_inr_eq_true T I g₁).mp h1
    obtain ⟨_, hm2⟩ := (encodeTree_inr_eq_true T I g₂).mp h2
    exact (treeHasNode_unique hm1 hm2).2
  rootActive := by
    obtain ⟨mid, g₀, hg₀⟩ := treeHasNode_of_len_ge_two (off := 0) hk T
    exact ⟨g₀, (encodeTree_inr_eq_true T (rootInt hk) g₀).mpr ⟨mid, by simpa [rootInt] using hg₀⟩⟩
  childUnique I t₁ t₂ h1 h2 := by
    obtain ⟨_, hg1⟩ := (encodeTree_inl_eq_true T t₁.val).mp h1
    obtain ⟨_, hg2⟩ := (encodeTree_inl_eq_true T t₂.val).mp h2
    rw [t₁.property.1, t₁.property.2] at hg1
    rw [t₂.property.1, t₂.property.2] at hg2
    exact Subtype.ext (SplitIdx.ext (t₁.property.1.trans t₂.property.1.symm)
      (Fin.ext (treeHasNode_unique hg1 hg2).1) (t₁.property.2.trans t₂.property.2.symm))
  childIff I := by
    simp only [encodeTree_inr_eq_true, encodeTree_inl_eq_true]
    exact ⟨fun ⟨g, _, hmid⟩ => ⟨splitOfNode hmid, g, hmid⟩,
      fun ⟨t, g, ht⟩ => ⟨g, t.val.m.val, by simpa [t.property.1, t.property.2] using ht⟩⟩
  parentUnique I _ t₁ t₂ h1 h2 := by
    obtain ⟨_, hg1⟩ := (encodeTree_inl_eq_true T t₁.val).mp h1
    obtain ⟨_, hg2⟩ := (encodeTree_inl_eq_true T t₂.val).mp h2
    have hp : ∀ t : ParentSplit k I,
        (t.val.a.val = I.a.val ∧ t.val.m.val = I.b.val) ∨
        (t.val.m.val = I.a.val ∧ t.val.b.val = I.b.val) := fun t =>
      t.property.imp (fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩)
        (fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩)
    obtain ⟨ha, hm, hb⟩ := treeHasParent_unique hg1 hg2 (hp t₁) (hp t₂)
    exact Subtype.ext (SplitIdx.ext (Fin.ext ha) (Fin.ext hm) (Fin.ext hb))
  parentIff I hne := by
    simp only [encodeTree_inr_eq_true, encodeTree_inl_eq_true]
    have hne' : ¬ (I.a.val = 0 ∧ I.b.val = 0 + k) := by
      simpa only [zero_add] using (ne_rootInt_iff hk I).mp hne
    rw [exists_comm, treeHasNode_iff_exists_parent hne' I.h]
    have hI2 := I.h
    have hI1lt := I.a.isLt
    constructor
    · rintro (⟨c, g, hc⟩ | ⟨c, g, hc⟩)
      · have ⟨_, _, h2, h3⟩ := treeHasNode_bounds hc
        exact ⟨⟨⟨I.a, I.b, ⟨c, by omega⟩, by omega, h2⟩, Or.inl ⟨rfl, rfl⟩⟩, g, hc⟩
      · have ⟨_, h1, _, _⟩ := treeHasNode_bounds hc
        exact ⟨⟨⟨⟨c, by omega⟩, I.a, I.b, h1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩, g, hc⟩
    · rintro ⟨t, g, ht⟩
      rcases t.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨t.val.b.val, g, by simpa [h1, h2] using ht⟩
      · exact Or.inr ⟨t.val.a.val, g, by simpa [h1, h2] using ht⟩

private theorem encodeTree_injective_aux {s len off : ℕ} {T₁ T₂ : PTree s len}
    (hN : ∀ a mid b g, treeHasNode off T₁ a mid b g ↔ treeHasNode off T₂ a mid b g) :
    T₁ = T₂ := by
  induction T₁ generalizing off with
  | leaf => cases T₂ with | leaf => rfl | node m hm _ _ _ => omega
  | @node k m₁ hm₁ g₁ tl₁ tr₁ ihl ihr =>
    cases T₂ with
    | leaf => omega
    | node m₂ hm₂ g₂ tl₂ tr₂ =>
      have ⟨hm_eq_val, hg_eq⟩ :=
        treeHasNode_root_iff.mp ((hN off (off + m₁.val) (off + k) g₁).mp
          (treeHasNode_root_iff.mpr ⟨rfl, rfl⟩))
      have hm_eq : m₁ = m₂ := Fin.ext (by omega)
      subst hg_eq hm_eq
      refine congrArg₂ (PTree.node m₁ hm₁ g₁) (ihl (off := off) fun a mid b g => ?_)
        (ihr (off := off + m₁.val) fun a mid b g => ?_)
      · by_cases hin : b ≤ off + m₁.val
        · simpa [treeHasNode_node_left hin] using hN a mid b g
        · constructor <;> intro h <;> grind
      · by_cases hin : off + m₁.val ≤ a
        · simpa [treeHasNode_node_right hin] using hN a mid b g
        · constructor <;> intro h <;> grind

/-- The parse-tree Boolean encoding `encodeTree` is injective. -/
theorem encodeTree_injective {s k : ℕ} :
    Function.Injective (encodeTree (s := s) (k := k)) := by
  have hdir : ∀ {T₁ T₂ : PTree s k} (h : encodeTree T₁ = encodeTree T₂) {a mid b g},
      treeHasNode 0 T₁ a mid b g → treeHasNode 0 T₂ a mid b g := by
    intro T₁ T₂ h a mid b g hnode
    have ⟨_, h1, h2, hb⟩ := treeHasNode_bounds hnode
    let t : SplitIdx k := ⟨⟨a, by omega⟩, ⟨mid, by omega⟩, ⟨b, by omega⟩, h1, h2⟩
    obtain ⟨_, hS⟩ :=
      (encodeTree_inl_eq_true T₂ t).mp (h ▸ (encodeTree_inl_eq_true T₁ t).mpr ⟨g, hnode⟩)
    obtain ⟨_, hG⟩ := (encodeTree_inr_eq_true T₂ t.int g).mp
      (h ▸ (encodeTree_inr_eq_true T₁ t.int g).mpr ⟨mid, hnode⟩)
    obtain ⟨rfl, rfl⟩ := treeHasNode_unique hS hG
    exact hS
  exact fun T₁ T₂ h => encodeTree_injective_aux (off := 0) fun _ _ _ _ =>
    ⟨hdir h, hdir h.symm⟩

private theorem active_child_of_parent_split {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) {t : SplitIdx k} (ht : e (.inl t) = true)
    {u v : ℕ} (huv_le : u + v ≤ k)
    (hchild : (t.a.val = u ∧ t.m.val = u + v) ∨ (t.m.val = u ∧ t.b.val = u + v))
    (hne_root : ¬ (u = 0 ∧ u + v = k)) :
    v = 1 ∨ ∃ (h2 : u + 2 ≤ u + v) (g : Fin s),
      e (.inr (⟨⟨u, by omega⟩, ⟨u + v, by omega⟩, h2⟩, g)) = true := by
  by_cases hv1 : v = 1
  · exact Or.inl hv1
  · right
    have h2 : u + 2 ≤ u + v := by
      have := t.h₁
      have := t.h₂
      omega
    let IC : NonUnitInt k := ⟨⟨u, by omega⟩, ⟨u + v, by omega⟩, h2⟩
    have hIC_ne : IC ≠ rootInt hk := fun h =>
      hne_root ⟨congrArg (fun z => z.a.val) h, congrArg (fun z => z.b.val) h⟩
    have htC : (t.a = IC.a ∧ t.m = IC.b) ∨ (t.m = IC.a ∧ t.b = IC.b) :=
      hchild.imp (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩) (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩)
    obtain ⟨gC, hgC⟩ := (hv.parentIff IC hIC_ne).mpr ⟨⟨t, htC⟩, ht⟩
    exact ⟨h2, gC, hgC⟩

private theorem decode_subtree_of_isValid {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) :
    ∀ len : ℕ, 1 ≤ len → ∀ a : ℕ, ∀ (_hale : a + len ≤ k),
      (len = 1 ∨ ∃ (h2 : a + 2 ≤ a + len) (g : Fin s),
        e (.inr (⟨⟨a, by omega⟩, ⟨a + len, by omega⟩, h2⟩, g)) = true) →
      ∃ T : PTree s len,
        ∀ t : SplitIdx k, ∀ g : Fin s,
          treeHasNode a T t.a.val t.m.val t.b.val g →
            e (.inl t) = true ∧ e (.inr (t.int, g)) = true := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro hlen1 a hale hact
    rcases Nat.eq_or_lt_of_le hlen1 with rfl | hlen2
    · exact ⟨.leaf, fun _ _ h => h.elim⟩
    · obtain ⟨h2, g₀, hg₀⟩ := hact.resolve_left (by omega)
      let I₀ : NonUnitInt k := ⟨⟨a, by omega⟩, ⟨a + len, by omega⟩, h2⟩
      obtain ⟨t₀, ht₀⟩ := (hv.childIff I₀).mp ⟨g₀, hg₀⟩
      have ha_eq : t₀.val.a.val = a := congrArg Fin.val t₀.property.1
      have hb_eq : t₀.val.b.val = a + len := congrArg Fin.val t₀.property.2
      have h1 := t₀.val.h₁
      have h2' := t₀.val.h₂
      let m : Fin len := ⟨t₀.val.m.val - a, by omega⟩
      have hm1 : 1 ≤ m.val := by
        dsimp only [m]
        omega
      have hmlt := m.isLt
      have hmid_eq : a + m.val = t₀.val.m.val := by
        dsimp only [m]
        omega
      have hactL := active_child_of_parent_split hk hv ht₀ (u := a) (v := m.val) (by omega)
        (Or.inl ⟨ha_eq, hmid_eq.symm⟩) (by omega)
      have hactR := active_child_of_parent_split hk hv ht₀ (u := a + m.val) (v := len - m.val)
        (by omega) (Or.inr ⟨hmid_eq.symm, by omega⟩) (by omega)
      obtain ⟨tl, htl⟩ := ih m.val hmlt hm1 a (by omega) hactL
      obtain ⟨tr, htr⟩ := ih (len - m.val) (by omega) (by omega) (a + m.val) (by omega) hactR
      refine ⟨.node m hm1 g₀ tl tr, fun t g hnode => ?_⟩
      simp only [treeHasNode] at hnode
      rcases hnode with ⟨h1', h2'', h3, rfl⟩ | hl | hr
      · have hteq : t = t₀.val :=
          SplitIdx.ext (Fin.ext (h1'.trans ha_eq.symm)) (Fin.ext (h2''.trans hmid_eq))
            (Fin.ext (h3.trans hb_eq.symm))
        have hIeq : t.int = I₀ := NonUnitInt.ext (Fin.ext h1') (Fin.ext h3)
        exact ⟨hteq ▸ ht₀, hIeq ▸ hg₀⟩
      · exact htl t g hl
      · exact htr t g hr

private theorem node_of_decoded_split {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) {T : PTree s k}
    (hTS : ∀ t : SplitIdx k, ∀ g : Fin s,
      treeHasNode 0 T t.a.val t.m.val t.b.val g → e (.inl t) = true)
    {t : SplitIdx k} (ht : e (.inl t) = true)
    (hI : ∃ mid g, treeHasNode 0 T t.a.val mid t.b.val g) :
    ∃ g, treeHasNode 0 T t.a.val t.m.val t.b.val g := by
  obtain ⟨mid, g, hmid⟩ := hI
  have hteq : splitOfNode (I := t.int) hmid = ⟨t, ⟨rfl, rfl⟩⟩ :=
    hv.childUnique t.int (splitOfNode (I := t.int) hmid) ⟨t, ⟨rfl, rfl⟩⟩
      (hTS (splitOfNode (I := t.int) hmid).val g hmid) ht
  have hmid_eq : t.m.val = mid := (congrArg (fun z => z.val.m.val) hteq).symm
  exact ⟨g, hmid_eq ▸ hmid⟩

private theorem active_in_decoded_tree {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) (T : PTree s k)
    (hTS : ∀ t : SplitIdx k, ∀ g : Fin s,
      treeHasNode 0 T t.a.val t.m.val t.b.val g → e (.inl t) = true)
    (I : NonUnitInt k) (hact : ∃ g, e (.inr (I, g)) = true) :
    ∃ mid g, treeHasNode 0 T I.a.val mid I.b.val g := by
  induction I using
      (measure fun I : NonUnitInt k => k - (I.b.val - I.a.val)).wf.induction with
  | h I ih =>
    by_cases hIroot : I = rootInt hk
    · subst hIroot
      simpa [rootInt] using treeHasNode_of_len_ge_two (off := 0) hk T
    · obtain ⟨pt, hpt⟩ := (hv.parentIff I hIroot).mp hact
      let P : NonUnitInt k := pt.val.int
      have hP_lt : k - (P.b.val - P.a.val) < k - (I.b.val - I.a.val) := by
        have := I.h
        have := P.b.isLt
        have := pt.val.h₁
        have := pt.val.h₂
        rcases pt.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · have := congrArg Fin.val h1
          have := congrArg Fin.val h2
          dsimp only [P, SplitIdx.int]
          omega
      have hP_T := ih P hP_lt ((hv.childIff P).mpr ⟨⟨pt.val, ⟨rfl, rfl⟩⟩, hpt⟩)
      obtain ⟨gP, hpt_T⟩ := node_of_decoded_split hk hv hTS hpt hP_T
      have hne' : ¬ (I.a.val = 0 ∧ I.b.val = 0 + k) := by
        simpa only [zero_add] using (ne_rootInt_iff hk I).mp hIroot
      refine (treeHasNode_iff_exists_parent hne' I.h).mpr ?_
      rcases pt.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨pt.val.b.val, gP, by simpa [h1, h2] using hpt_T⟩
      · exact Or.inr ⟨pt.val.a.val, gP, by simpa [h1, h2] using hpt_T⟩

/-- Every valid Boolean assignment `e` satisfying `IsValidTreeAssign hk e` is the encoding of some
parse tree `T : PTree s k`. -/
theorem exists_encodeTree_of_isValid {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) : ∃ T : PTree s k, encodeTree T = e := by
  obtain ⟨g_root, hg_root⟩ := hv.rootActive
  have hrootEq :
      (⟨⟨0, by omega⟩, ⟨0 + k, by omega⟩, by simpa using hk⟩ : NonUnitInt k) = rootInt hk :=
    NonUnitInt.ext rfl (Fin.ext (zero_add k))
  obtain ⟨T, hTN⟩ := decode_subtree_of_isValid hk hv k (by omega) 0 (by omega)
    (Or.inr ⟨by omega, g_root, hrootEq ▸ hg_root⟩)
  have hact_in_T := active_in_decoded_tree hk hv T fun t g h => (hTN t g h).1
  refine ⟨T, funext fun x => ?_⟩
  rcases x with t | ⟨I, g⟩
  · refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun ht => ?_⟩
    · obtain ⟨g, hg⟩ := (encodeTree_inl_eq_true T t).mp h
      exact (hTN t g hg).1
    · exact (encodeTree_inl_eq_true T t).mpr (node_of_decoded_split hk hv
        (fun t g h => (hTN t g h).1) ht
        (hact_in_T t.int ((hv.childIff t.int).mpr ⟨⟨t, ⟨rfl, rfl⟩⟩, ht⟩)))
  · refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun hg => ?_⟩
    · obtain ⟨_, hmid⟩ := (encodeTree_inr_eq_true T I g).mp h
      exact (hTN (splitOfNode hmid).val g hmid).2
    · obtain ⟨mid, gT, hmid⟩ := hact_in_T I ⟨g, hg⟩
      have hgeq : gT = g := hv.gateUnique I gT g (hTN (splitOfNode hmid).val gT hmid).2 hg
      exact (encodeTree_inr_eq_true T I g).mpr ⟨mid, hgeq ▸ hmid⟩

end Cslib.Circuits.Arithmetic.FormulaWitness.Internal
