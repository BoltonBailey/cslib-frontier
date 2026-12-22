/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.BalancedTable
public import CslibFrontier.Computability.Communication.Lifting.LevelCount
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-!
# Alternating forests for the index gadget

The two players use opposite parities of levels. On each side, the children
at that parity and their parent form a block. Within a block the parent vector
is all ones and the child vectors are unit vectors. A single index lookup
selects the child uniformly across the opposite block.

The change of basis uses only the parent map and the bit distinguishing siblings.
Two branching schedules give different encodings of the same selection rule.
Both constructions work over any commutative ring, including characteristic two.

## Main results

* `Cslib.Communication.Lifting.exists_alternatingTree` uses a complete binary
  tree and unrestricted tables on sixteen letters.
* `Cslib.Communication.Lifting.Spaced.exists_alternatingTree` branches every
  fourth level, allowing balanced tables on eight letters.

These are original constructions for the monotone formula project.
-/

namespace Cslib.Communication.Lifting

open Matrix Finset

namespace AlternatingTree

/-- The width of level `j` is `2 ^ exponent j`. Moving down a level doubles
the width at a branch and preserves it at a unary step. -/
private structure Schedule (H : ℕ) where
  exponent : ℕ → ℕ
  branch : ℕ → Bool
  step : ∀ j, j < H → exponent j = exponent (j + 1) + if branch j then 1 else 0

variable {H : ℕ} {T : Schedule H}

private abbrev Node (T : Schedule H) :=
  Σ j : Fin (H + 1), Fin (2 ^ T.exponent j.val)

private def height (v : Node T) := v.1.val

/-- Each root is its own parent by convention. -/
private def parent (v : Node T) : Node T :=
  if h : height v < H then
    ⟨⟨height v + 1, by omega⟩, ⟨if T.branch (height v) then v.2.val / 2 else v.2.val, by
      have hb : v.2.val < 2 ^ T.exponent (height v) := v.2.isLt
      change _ < 2 ^ T.exponent (height v + 1)
      rw [T.step _ h] at hb
      split
      · next he => rw [ite_eq_left he, pow_succ] at hb; omega
      · next he => rwa [ite_eq_right he] at hb⟩⟩
  else v

private theorem height_parent {v : Node T} (hv : height v < H) :
    height (parent v) = height v + 1 := by
  rw [parent, dite_eq_left hv]
  rfl

private def digit (v : Node T) : ℕ := if T.branch (height v) then v.2.val % 2 else 0

private theorem digit_lt (v : Node T) : digit v < 2 := by
  unfold digit
  split <;> omega

private theorem eq_of_parent_eq_of_digit_eq {u v : Node T}
    (hu : height u < H) (hv : height v < H)
    (hp : parent u = parent v) (hd : digit u = digit v) : u = v := by
  have hq := congrArg (fun x : Node T => x.2.val) hp
  rw [parent, dite_eq_left hu, parent, dite_eq_left hv] at hq
  change (if T.branch (height u) then u.2.val / 2 else u.2.val) =
    (if T.branch (height v) then v.2.val / 2 else v.2.val) at hq
  have hl := congrArg height hp
  rw [height_parent hu, height_parent hv] at hl
  have he := Nat.succ.inj hl
  unfold digit at hd
  rw [he] at hq hd
  have hi : u.1 = v.1 := Fin.ext he
  refine Sigma.ext hi ((Fin.heq_ext_iff (by rw [hi])).mpr ?_)
  split_ifs at hq hd <;> omega

/-- Side zero groups even-height children. Side one groups odd-height children. -/
private abbrev Child (s : ℕ) (v : Node T) : Prop :=
  height v < H ∧ height v % 2 = s

/-- Physical positions covered by the column indexed by `v` on side `s`. -/
private abbrev Covers (s : ℕ) (v u : Node T) : Prop :=
  u = v ∨ Child s u ∧ parent u = v

private def tag (s : ℕ) (u : Node T) : ℕ := (height u + s) / 2 % 2

private def pos (s : ℕ) (u : Node T) : ℕ :=
  if Child s u then digit u else 2

private def wire (s : ℕ) (u : Node T) : ℕ :=
  digit (if Child s u then parent u else u)

private theorem select {s : ℕ} {u t v : Node T}
    (hv : Child s v) (hu : Covers s (parent v) u) (ht : Covers (1 - s) v t) :
    (tag s u = tag (1 - s) t ↔ s = 0) ∧ (pos s u = wire (1 - s) t ↔ u = v) := by
  have hu' : height u = height v + 1 ∨ height u = height v := by
    rcases hu with rfl | ⟨h, e⟩
    · exact Or.inl (height_parent hv.1)
    · have h' := congrArg height e
      rw [height_parent h.1, height_parent hv.1] at h'
      omega
  have ht' : height t = height v ∨ height t + 1 = height v := by
    rcases ht with rfl | ⟨h, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (height_parent h.1).symm
  have hs := hv.2
  refine ⟨by unfold tag; omega, ?_⟩
  have hw : wire (1 - s) t = digit v := by
    rcases ht with rfl | ⟨h, rfl⟩
    · rw [wire, ite_eq_right (by unfold Child; omega)]
    · rw [wire, ite_eq_left h]
  rw [hw]
  constructor
  · intro h
    rw [pos] at h
    split at h
    · rename_i hchild
      apply eq_of_parent_eq_of_digit_eq hchild.1 hv.1 _ h
      exact hu.elim (fun e => by
        have hl := congrArg height e
        rw [height_parent hv.1] at hl
        have := hchild.2
        omega) And.right
    · have := digit_lt v
      omega
  · rintro rfl
    rw [pos, ite_eq_left hv]

/-- A mask looks up a child on the side determined by the two parity tags. -/
private def Selects (g : Node T → Node T → Bool) : Prop :=
  ∀ u t, g u t = true ↔
    if tag 0 u = tag 1 t then pos 0 u = wire 1 t else pos 1 t = wire 0 u

variable {g : Node T → Node T → Bool}

private theorem selected (hg : Selects g) {s : ℕ} {u t v : Node T} (hv : Child s v) :
    ((if s = 0 then g u t else g t u) = true ∧
      Covers s (parent v) u ∧ Covers (1 - s) v t) ↔
      Covers s v u ∧ Covers (1 - s) v t := by
  have sel (h₁ : Covers s (parent v) u) (h₂ : Covers (1 - s) v t) :
      (if s = 0 then g u t else g t u) = true ↔ u = v := by
    obtain ⟨htag, hpos⟩ := select hv h₁ h₂
    have hs := hv.2
    rcases show s = 0 ∨ s = 1 by omega with rfl | rfl
    · rw [ite_eq_left rfl, hg, ite_eq_left (htag.mpr rfl)]
      exact hpos
    · have hne : tag 0 t ≠ tag 1 u := Ne.symm (mt htag.mp (by decide))
      rw [ite_eq_right (by decide), hg, ite_eq_right hne]
      exact hpos
  constructor
  · rintro ⟨ht, h₁, h₂⟩
    exact ⟨Or.inl ((sel h₁ h₂).mp ht), h₂⟩
  · rintro ⟨hu, h₂⟩
    have he : u = v := by
      rcases hu with h | ⟨h, e⟩
      · exact h
      · have hl := congrArg height e
        rw [height_parent h.1] at hl
        have := h.2
        have := hv.2
        omega
    have h₁ : Covers s (parent v) u := by rw [he]; exact Or.inr ⟨hv, rfl⟩
    exact ⟨(sel h₁ h₂).mpr he, h₁, h₂⟩

private def left (v : Node T) := if height v % 2 = 0 then parent v else v
private def right (v : Node T) := if height v % 2 = 0 then v else parent v

private theorem selected_iff (hg : Selects g) {v : Node T} (hv : height v < H) (u t : Node T) :
    (g u t = true ∧ Covers 0 (left v) u ∧ Covers 1 (right v) t) ↔
      Covers 0 v u ∧ Covers 1 v t := by
  unfold left right
  split
  · next h => exact selected hg ⟨hv, h⟩
  · next h =>
    have hv' : Child 1 v := ⟨hv, by omega⟩
    have hg : (g u t = true ∧ Covers 1 (parent v) t ∧ Covers 0 v u) ↔
        Covers 1 v t ∧ Covers 0 v u := selected hg hv'
    rw [@and_comm (Covers 0 v u) (Covers 1 (parent v) t), hg, and_comm]

variable (F : Type*) [CommRing F]

/-- Incidences of the children and their parents on one side. -/
private def edges (s : ℕ) : Matrix (Node T) (Node T) F :=
  of fun i j => if Child s i ∧ parent i = j then 1 else 0

private theorem edges_sq (s : ℕ) :
    (edges F s : Matrix (Node T) (Node T) F) * edges F s = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [edges, Matrix.of_apply]
  split
  · next h =>
    have hl := congrArg height h.2
    rw [height_parent h.1.1] at hl
    have := h.1.2
    rw [ite_eq_right (by unfold Child; omega), mul_zero]
  · exact zero_mul _

private theorem basis_inv (s : ℕ) :
    (1 + edges F s : Matrix (Node T) (Node T) F) * (1 - edges F s) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, edges_sq]
  simp

private theorem inv_basis (s : ℕ) :
    (1 - edges F s : Matrix (Node T) (Node T) F) * (1 + edges F s) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, edges_sq]
  simp

private theorem basis_entry (s : ℕ) (v u : Node T) :
    ((1 + edges F s).col v) u = if Covers s v u then 1 else (0 : F) := by
  change (1 + edges F s) u v = _
  rw [Matrix.add_apply, Matrix.one_apply, edges, Matrix.of_apply]
  by_cases hu : u = v
  · subst u
    have h : ¬ (Child s v ∧ parent v = v) := by
      intro he
      have hl := congrArg height he.2
      rw [height_parent he.1.1] at hl
      omega
    rw [ite_eq_right h, ite_eq_left rfl, ite_eq_left (Or.inl rfl), add_zero]
  · simp [Covers, hu]

private def term (u t : Node T) : Matrix (Node T) (Node T) F :=
  vecMulVec ((1 + edges F 0).col u) ((1 + edges F 1).col t)

private theorem term_entry (v w u t : Node T) :
    term F v w u t = if Covers 0 v u ∧ Covers 1 w t then 1 else 0 := by
  rw [term, vecMulVec_apply, basis_entry, basis_entry]
  split_ifs <;> simp_all

private theorem term_transform (u t a b : Node T) :
    ((1 - edges F 0) * term F u t * (1 - edges F 1)ᵀ : Matrix (Node T) (Node T) F) a b =
      if a = u ∧ b = t then 1 else 0 := by
  rw [term, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, ← col_mul_eq_mulVec_col,
    ← col_mul_eq_mulVec_col, inv_basis, inv_basis, vecMulVec_apply]
  change (1 : Matrix (Node T) (Node T) F) a u * (1 : Matrix (Node T) (Node T) F) b t = _
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private def witness (j : ℕ) : Matrix (Node T) (Node T) F :=
  ∑ v : Node T with height v = j, term F (left v) (right v)

private theorem witness_gadget (hg : Selects g) {j : ℕ} (hj : j < H) :
    (Matrix.of fun u t : Node T => if g u t then witness F j u t else 0) =
      ∑ v : Node T with height v = j, term F v v := by
  ext u t
  rw [Matrix.of_apply, witness, Matrix.sum_apply, Matrix.sum_apply, Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : height v < H := (mem_filter.mp hv).2 ▸ hj
  simp only [term_entry, ← ite_and, selected_iff hg hv']

private theorem exists_basis (hg : Selects g) :
    ∃ (L R : Matrix (Node T) (Node T) F)
      (W : ℕ → Matrix (Node T) (Node T) F)
      (L' R' : Matrix (Node T) (Node T) F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if g s t then W j s t else 0) * R) a b =
          if a = b ∧ height a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, height a + height b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  refine ⟨1 - edges F 0, (1 - edges F 1)ᵀ, witness F,
    1 + edges F 0, (1 + edges F 1)ᵀ, basis_inv F 0, ?_, ?_, ?_⟩
  · rw [← transpose_mul, basis_inv, transpose_one]
  · intro j hj a b
    rw [witness_gadget F hg hj, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    simp only [term_transform, ite_and, sum_ite_eq, mem_filter, mem_univ, true_and]
    split_ifs <;> grind
  · intro j hj a b hne
    rw [witness, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    apply sum_eq_zero
    intro v hv
    rw [term_transform, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    have h := (mem_filter.mp hv).2
    have hl := height_parent (v := v) (by omega)
    unfold left right at hne
    split at hne <;> omega

private def binary (H : ℕ) : Schedule H where
  exponent j := H - j
  branch _ := true
  step := by intro j h; simp only [ite_true]; omega

/-- Two bits for a position (including the parent), one wire bit and one tag bit. -/
private def row (u : Node (binary H)) : Fin 16 :=
  ⟨pos 0 u + 4 * wire 0 u + 8 * tag 0 u, by
    have := digit_lt u
    have hw : wire 0 u < 2 := digit_lt _
    unfold pos tag
    split <;> omega⟩

private def table (t : Node (binary H)) (i : Fin 16) : Bool :=
  if i.val / 8 = tag 1 t then decide (i.val % 4 = wire 1 t)
  else decide (pos 1 t = i.val / 4 % 2)

private theorem table_row (u t : Node (binary H)) :
    table t (row u) = true ↔
      if tag 0 u = tag 1 t then pos 0 u = wire 1 t else pos 1 t = wire 0 u := by
  have hp : pos 0 u < 4 := by have := digit_lt u; unfold pos; split <;> omega
  have hw : wire 0 u < 2 := digit_lt _
  have ht : (row u).val / 8 = tag 0 u := by unfold row; dsimp; omega
  have hp' : (row u).val % 4 = pos 0 u := by unfold row; dsimp; omega
  have hw' : (row u).val / 4 % 2 = wire 0 u := by unfold row; dsimp; omega
  simp only [table, ht, hp', hw']
  split <;> simp

private def spaced (H : ℕ) : Schedule H where
  exponent j := H - (j + 3) / 4
  branch j := decide (j < H ∧ j % 4 = 0)
  step := by
    intro j hj
    simp only [decide_eq_true_eq]
    split <;> omega

/-- A binary sibling block uses 0,1,2 and a unary block uses 3,4.
The last three letters are reserved for balancing. -/
private def address (tag : Bool) (p : Fin 3) : Fin 8 :=
  if tag then (if p = 0 then 3 else 4) else p.castLE (by decide)

private def letters (tag wire active : Bool) : BalancedTable (Fin 8) :=
  if tag then
    if active then ⟨{0,1,2,3}, by decide⟩ else ⟨{3,5,6,7}, by decide⟩
  else if active then
    if wire then ⟨{1,3,4,5}, by decide⟩ else ⟨{0,3,4,5}, by decide⟩
  else if wire then ⟨{1,5,6,7}, by decide⟩ else ⟨{0,5,6,7}, by decide⟩

private theorem lookup : ∀ (a b w c : Bool) (p : Fin 3),
    address a p ∈ (letters b w c).val ↔
      if a = b then p.val = (if b then 0 else if w then 1 else 0) else c = true := by
  decide

private def addressOf (u : Node (spaced H)) : Fin 8 :=
  address (decide (tag 0 u = 1)) ⟨pos 0 u, by
    have := digit_lt u
    unfold pos
    split <;> omega⟩

private def column (t : Node (spaced H)) : BalancedTable (Fin 8) :=
  letters (decide (tag 1 t = 1)) (decide (wire 1 t = 1)) (decide (pos 1 t = 0))

/-- A wire can carry a nonzero bit only when its parent branches. The child
then has height divisible by four, which fixes the side and tag. -/
private theorem wire_zero (s : ℕ) (t : Node (spaced H))
    (hs : s = 0 ∨ (s = 1 ∧ tag 1 t = 1)) : wire s t = 0 := by
  have branch_iff (j : ℕ) : (spaced H).branch j = true ↔ j < H ∧ j % 4 = 0 :=
    decide_eq_true_iff
  unfold tag at hs
  unfold wire
  split
  · next h =>
    unfold digit
    rw [height_parent h.1]
    have := h.2
    simp only [branch_iff]
    split <;> omega
  · next h =>
    unfold Child at h
    unfold digit
    simp only [branch_iff]
    split <;> omega

private theorem column_address (u t : Node (spaced H)) :
    decide (addressOf u ∈ (column t).val) = true ↔
      if tag 0 u = tag 1 t then pos 0 u = wire 1 t else pos 1 t = wire 0 u := by
  have ha : tag 0 u < 2 := Nat.mod_lt _ (by decide)
  have hb : tag 1 t < 2 := Nat.mod_lt _ (by decide)
  have hw : wire 1 t < 2 := digit_lt _
  have hz : tag 1 t = 1 → wire 1 t = 0 := fun h => wire_zero 1 t (.inr ⟨rfl, h⟩)
  have he : decide (tag 0 u = 1) = decide (tag 1 t = 1) ↔ tag 0 u = tag 1 t := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  rw [wire_zero 0 u (.inl rfl)]
  simp only [addressOf, column, decide_eq_true_eq, lookup, he]
  split_ifs <;> omega

end AlternatingTree

open AlternatingTree

/-- In one common pair of bases, the `j`-th matrix is supported at level sum
`2*j+1`, but masking it by the index gadget gives the diagonal projector at level `j`.
Physical rows and columns can repeat gadget letters. In particular the alphabet
does not grow with the height `H` of the tree. -/
public theorem exists_alternatingTree (F : Type*) [CommRing F] (H : ℕ) :
    ∃ (x : Vertex H → Fin 16) (y : Vertex H → Fin 16 → Bool)
      (L R : Matrix (Vertex H) (Vertex H) F)
      (W : ℕ → Matrix (Vertex H) (Vertex H) F)
      (L' R' : Matrix (Vertex H) (Vertex H) F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if y t (x s) then W j s t else 0) * R) a b =
          if a = b ∧ level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  exact ⟨row, table, exists_basis F (T := binary H) (g := fun u t => table t (row u)) table_row⟩

namespace Spaced

/-- The forest branching every fourth level realizes the same change of basis using
balanced tables. Five letters encode the lookup and three make every column balanced. -/
public theorem exists_alternatingTree (F : Type*) [CommRing F] (H : ℕ) :
    ∃ (x : Vertex H → Fin 8) (y : Vertex H → BalancedTable (Fin 8))
      (L R : Matrix (Vertex H) (Vertex H) F)
      (W : ℕ → Matrix (Vertex H) (Vertex H) F)
      (L' R' : Matrix (Vertex H) (Vertex H) F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if decide (x s ∈ (y t).val) then W j s t else 0) * R) a b =
          if a = b ∧ level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  exact ⟨addressOf, column, exists_basis F (T := spaced H)
    (g := fun u t => decide (addressOf u ∈ (column t).val)) column_address⟩

end Spaced

end Cslib.Communication.Lifting
