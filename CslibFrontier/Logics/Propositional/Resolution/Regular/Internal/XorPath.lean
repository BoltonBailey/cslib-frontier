/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.BinaryStone
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DecisionDAG
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# XOR-grid paths, block shifts, rerouting, and binary Stone clause falsification

Internal path, block-shift, rerouting, and clause-falsification substrate for the exponential
regular Resolution lower bound on `binaryStoneCNF`. Sibling modules in `Regular/Internal/`
import this file; `Regular.lean` keeps it private so none of these definitions leak into the
public API.

## Main definitions

* `Cslib.Logic.PL.Regular.Internal.StoneDAG`, `Cslib.Logic.PL.Regular.Internal.StoneEmb`,
  `Cslib.Logic.PL.Regular.Internal.StoneColor`, `Cslib.Logic.PL.Regular.Internal.StoneV`,
  `Cslib.Logic.PL.Regular.Internal.StoneId`, `Cslib.Logic.PL.Regular.Internal.GridCol`,
  `Cslib.Logic.PL.Regular.Internal.TraceLog`, `Cslib.Logic.PL.Regular.Internal.stoneCNF`:
  internal abbreviations for binary Stone search DAGs, variables, stones, and grid columns.
* `Cslib.Logic.PL.Regular.Internal.XorPath`, `Cslib.Logic.PL.Regular.Internal.pathGrid`,
  `Cslib.Logic.PL.Regular.Internal.blockOfVertex`, `Cslib.Logic.PL.Regular.Internal.isOnPath`,
  `Cslib.Logic.PL.Regular.Internal.shiftBlock`, `Cslib.Logic.PL.Regular.Internal.reroutePath`,
  `Cslib.Logic.PL.Regular.Internal.mixMask`, `Cslib.Logic.PL.Regular.Internal.mixPairEquiv`:
  XOR-grid paths and block-shift / clean-block rerouting transformations.
* `Cslib.Logic.PL.Regular.Internal.stoneAssign`,
  `Cslib.Logic.PL.Regular.Internal.overwriteAssign`,
  `Cslib.Logic.PL.Regular.Internal.redVertOfVar`: truth assignments and red-variable lookup.

## Main results

* `Cslib.Logic.PL.Regular.Internal.stoneAssign_falsifies_layer1`: any `binaryStoneCNF` clause
  falsified by `stoneAssign` is a layer-1 internal clause on the active path.
* `Cslib.Logic.PL.Regular.Internal.deadRed_overwrite_contradiction`: a single clause cannot be
  falsified by both polarities of a layer-1 overwrite on an unused stone.
-/

public section

namespace Cslib.Logic.PL.Regular.Internal

open Cslib.Logic.PL

/-! ### 1. Internal abbreviations, bit extensionality, and arithmetic helpers -/

/-- Propositional variable type of `binaryStoneCNF` on `XorDagVertex r`. -/
abbrev StoneV (r : ℕ) : Type := StoneVar (XorDagVertex r) (stoneBits r)

/-- Stone identifier in `Fin (2 ^ stoneBits r)`. -/
abbrev StoneId (r : ℕ) : Type := Fin (2 ^ stoneBits r)

/-- Grid column index in `Fin (2 ^ r)`. -/
abbrev GridCol (r : ℕ) : Type := Fin (2 ^ r)

/-- Reversed query log along a decision-DAG prefix trace. -/
abbrev TraceLog (r : ℕ) : Type := List (StoneV r)

/-- Binary Stone CNF instance on `XorDagVertex r`. -/
noncomputable abbrev stoneCNF {r : ℕ} (hr : 0 < r) : CNF (StoneV r) :=
  binaryStoneCNF (xorPreds r) (xorSink r hr) (stoneBits r)

/-- Search decision DAG over the binary Stone CNF variables for parameter `r`. -/
abbrev StoneDAG (r : ℕ) : Type := DecisionDAG (StoneV r) (Clause (StoneV r))

/-- Injective assignment of distinct stones to vertices of `XorDagVertex r`. -/
abbrev StoneEmb (r : ℕ) : Type := XorDagVertex r ↪ StoneId r

/-- Boolean red/blue coloring on all `2 ^ stoneBits r` stones. -/
abbrev StoneColor (r : ℕ) : Type := StoneId r → Bool

section Helpers

variable {r : ℕ}

private theorem eq_of_forall_testBit_lt {a b q : ℕ} (ha : a < 2 ^ q) (hb : b < 2 ^ q)
    (h : ∀ j : Fin q, a.testBit j.val = b.testBit j.val) : a = b :=
  Nat.eq_of_testBit_eq fun i => if hi : i < q then h ⟨i, hi⟩ else by
    have hp : 2 ^ q ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hp), Nat.testBit_eq_false_of_lt (hb.trans_le hp)]

/-- Grid layer `1` is a valid layer index whenever `0 < r`. -/
theorem layer1_lt (hr : 0 < r) : 1 < 2 ^ (r - 2) * r + 1 :=
  Nat.lt_succ_of_le (Nat.mul_pos Nat.one_le_two_pow hr)

/-- Number of grid blocks `2 ^ (r - 2)` expressed as `32 * 2 ^ (r - 7)` for `r ≥ 10`. -/
theorem two_pow_sub_two_eq (hr10 : 10 ≤ r) : 2 ^ (r - 2) = 32 * 2 ^ (r - 7) := by
  rw [show r - 2 = (r - 7) + 5 by omega, pow_add, mul_comm]
  norm_num

/-- Grid width `2 ^ r` expressed as `128 * 2 ^ (r - 7)` for `r ≥ 10`. -/
theorem two_pow_r_eq (hr10 : 10 ≤ r) : 2 ^ r = 128 * 2 ^ (r - 7) := by
  rw [show r = (r - 7) + 7 by omega, pow_add, mul_comm]
  norm_num

private theorem exists_mod_in_block (j : ℕ) (i : Fin r) :
    ∃ k < (j + 1) * r, j * r ≤ k ∧ k % r = i.val :=
  ⟨j * r + i.val, by nlinarith [i.isLt], Nat.le_add_right _ _, by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]⟩

/-! ### 2. `XorPath`, `pathGrid`, and generic downward-step combinators -/

/-- A top-down path through the XOR-grid of parameter `r`: a starting column `xTop` at layer
`2 ^ (r - 2) * r` and one Boolean XOR-choice bit at each grid edge downward. -/
structure XorPath (r : ℕ) where
  /-- Column at the top grid layer `2 ^ (r - 2) * r`. -/
  xTop : GridCol r
  /-- Downward edge choice bit at each grid layer `0 ≤ l < 2 ^ (r - 2) * r`. -/
  steps : Fin (2 ^ (r - 2) * r) → Bool
  deriving DecidableEq

instance (r : ℕ) : Fintype (XorPath r) :=
  Fintype.ofEquiv (GridCol r × (Fin (2 ^ (r - 2) * r) → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun P => (P.xTop, P.steps)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem pos_of_lt_gridTop {l : ℕ} (hl : l < 2 ^ (r - 2) * r) : 0 < r :=
  Nat.pos_of_ne_zero fun h => by simp [h] at hl

/-- Column visited by path `P` at grid layer `l` (saturating at `P.xTop` above the top layer). -/
def pathGrid (P : XorPath r) (l : ℕ) : GridCol r :=
  if hl : l < 2 ^ (r - 2) * r then
    let next := pathGrid P (l + 1)
    if P.steps ⟨l, hl⟩ then
      ⟨next.val ^^^ 2 ^ (l % r),
        Nat.xor_lt_two_pow next.isLt
          (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.mod_lt l (pos_of_lt_gridTop hl)))⟩
    else next
  else P.xTop
termination_by 2 ^ (r - 2) * r - l

private theorem pathGrid_of_ge_top (P : XorPath r) {l : ℕ} (hl : 2 ^ (r - 2) * r ≤ l) :
    pathGrid P l = P.xTop := by
  rw [pathGrid]
  simp only [not_lt.2 hl, ↓reduceDIte]

private theorem pathGrid_top (P : XorPath r) : pathGrid P (2 ^ (r - 2) * r) = P.xTop :=
  pathGrid_of_ge_top P le_rfl

private theorem pathGrid_step (P : XorPath r) {l : ℕ} (hl : l < 2 ^ (r - 2) * r) :
    pathGrid P l =
      if P.steps ⟨l, hl⟩ then
        ⟨(pathGrid P (l + 1)).val ^^^ 2 ^ (l % r),
          Nat.xor_lt_two_pow (pathGrid P (l + 1)).isLt
            (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.mod_lt l (pos_of_lt_gridTop hl)))⟩
      else pathGrid P (l + 1) := by
  conv_lhs => rw [pathGrid]
  simp only [hl, ↓reduceDIte]

private theorem pathGrid_testBit_step (P : XorPath r) {l : ℕ} (hl : l < 2 ^ (r - 2) * r) (i : ℕ) :
    (pathGrid P l).val.testBit i =
      ((pathGrid P (l + 1)).val.testBit i ^^ (P.steps ⟨l, hl⟩ && decide (i = l % r))) := by
  rw [pathGrid_step P hl]
  cases P.steps ⟨l, hl⟩ <;> simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]

private theorem pathGrid_xor_of_steps_eq {P Q : XorPath r} {a b : ℕ} (hb : b ≤ 2 ^ (r - 2) * r)
    {δ : GridCol r} (hbase : (pathGrid P b).val = (pathGrid Q b).val ^^^ δ.val)
    (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), a ≤ k.val → k.val < b → P.steps k = Q.steps k) :
    ∀ l ≤ b, a ≤ l → (pathGrid P l).val = (pathGrid Q l).val ^^^ δ.val := fun l hlb => by
  induction hlb using Nat.decreasingInduction with
  | self => exact fun _ => hbase
  | of_succ k hk ih =>
    intro hak
    have hk' : k < 2 ^ (r - 2) * r := lt_of_lt_of_le hk hb
    rw [pathGrid_step P hk', pathGrid_step Q hk', hsteps ⟨k, hk'⟩ hak hk]
    cases Q.steps ⟨k, hk'⟩
    · simp [ih (by omega)]
    · simp only [↓reduceIte, ih (by omega)]
      rw [Nat.xor_assoc, Nat.xor_comm δ.val, ← Nat.xor_assoc]

private theorem pathGrid_eq_of_steps_eq_ge (P Q : XorPath r) (htop : P.xTop = Q.xTop)
    {m : ℕ} (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), m ≤ k.val → P.steps k = Q.steps k) :
    ∀ l, m ≤ l → pathGrid P l = pathGrid Q l := fun l hl => by
  by_cases hle : l ≤ 2 ^ (r - 2) * r
  · exact Fin.ext (by
      simpa using pathGrid_xor_of_steps_eq le_rfl (δ := ⟨0, Nat.two_pow_pos r⟩)
        (by simp [pathGrid_top, htop]) (fun k hk _ => hsteps k hk) l hle hl)
  · rw [pathGrid_of_ge_top P (by omega), pathGrid_of_ge_top Q (by omega), htop]

private theorem pathGrid_constFalse (x : GridCol r) (l : ℕ) :
    pathGrid (⟨x, fun _ => false⟩ : XorPath r) l = x := by
  by_cases hle : l ≤ 2 ^ (r - 2) * r
  · induction hle using Nat.decreasingInduction with
    | self => exact pathGrid_top _
    | of_succ k hk ih => simp [pathGrid_step _ hk, ih]
  · exact pathGrid_of_ge_top _ (by omega)

private theorem pathGrid_eq_of_steps_false (P : XorPath r) {a b : ℕ} (hb : b ≤ 2 ^ (r - 2) * r)
    (hfalse : ∀ k : Fin (2 ^ (r - 2) * r), a ≤ k.val → k.val < b → P.steps k = false)
    {l : ℕ} (ha : a ≤ l) (hlb : l ≤ b) : pathGrid P l = pathGrid P b :=
  Fin.ext (by
    simpa [pathGrid_constFalse] using pathGrid_xor_of_steps_eq
      (Q := ⟨pathGrid P b, fun _ => false⟩) hb (δ := ⟨0, Nat.two_pow_pos r⟩)
      (by simp [pathGrid_constFalse]) hfalse l hlb ha)

/-! ### 3. Blocks, `shiftBlock`, and `isOnPath` -/

/-- Block index of a vertex in `XorDagVertex r` (`l / r` on the grid, `2 ^ (r - 2)` on the
binary tree). -/
def blockOfVertex (r : ℕ) : XorDagVertex r → ℕ
  | .grid l _ => l.val / r
  | .tree _ _ => 2 ^ (r - 2)

/-- Block index of a grid vertex is `l.val / r`. -/
@[simp]
theorem blockOfVertex_grid (r : ℕ) (l : Fin (2 ^ (r - 2) * r + 1)) (x : GridCol r) :
    blockOfVertex r (.grid l x) = l.val / r := by rfl

/-- Block index of a tree vertex is `2 ^ (r - 2)`. -/
@[simp]
theorem blockOfVertex_tree (r : ℕ) (d : Fin r) (i : Fin (2 ^ d.val)) :
    blockOfVertex r (.tree d i) = 2 ^ (r - 2) := by rfl

/-- XOR the edge decisions of `P` inside block `j` with the `r`-bit mask `δ`. -/
def shiftBlock (P : XorPath r) (j : ℕ) (δ : GridCol r) : XorPath r where
  xTop := P.xTop
  steps k := if k.val / r = j then Bool.xor (P.steps k) (δ.val.testBit (k.val % r)) else P.steps k

/-- Shifting a block twice by the same mask `δ` is the identity. -/
@[simp]
theorem shiftBlock_idem (P : XorPath r) (j : ℕ) (δ : GridCol r) :
    shiftBlock (shiftBlock P j δ) j δ = P := by
  cases P
  simp only [shiftBlock, XorPath.mk.injEq, true_and]
  funext k
  split_ifs <;> simp

/-- For a valid block `j < 2 ^ (r - 2)`, `shiftBlock P j` is injective in the mask `δ`. -/
theorem shiftBlock_inj (hr : 0 < r) (P : XorPath r) {j : ℕ} (hj : j < 2 ^ (r - 2)) :
    Function.Injective (shiftBlock P j) := by
  intro δ₁ δ₂ h
  refine Fin.ext (eq_of_forall_testBit_lt δ₁.isLt δ₂.isLt fun i => ?_)
  have hk : j * r + i.val < 2 ^ (r - 2) * r := by nlinarith [i.isLt]
  have hstep := congrArg (fun Q : XorPath r => Q.steps ⟨j * r + i.val, hk⟩) h
  simp only [shiftBlock, Nat.mul_comm j r, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, ↓reduceIte] at hstep
  grind

private theorem pathGrid_shiftBlock_of_ge (P : XorPath r) (j : ℕ) (δ : GridCol r)
    {l : ℕ} (hl : (j + 1) * r ≤ l) : pathGrid (shiftBlock P j δ) l = pathGrid P l :=
  pathGrid_eq_of_steps_eq_ge (shiftBlock P j δ) P rfl (fun k hk => by
    simp [shiftBlock, Nat.ne_of_gt ((Nat.le_div_iff_mul_le (pos_of_lt_gridTop k.isLt)).2 hk)]) l hl

private theorem pathGrid_testBit_of_steps_xor (P Q : XorPath r)
    {a b : ℕ} (hb : b ≤ 2 ^ (r - 2) * r) (hlen : b - a ≤ r) (δ : GridCol r)
    (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), a ≤ k.val → k.val < b →
      P.steps k = (Q.steps k ^^ δ.val.testBit (k.val % r)))
    (htop : pathGrid P b = pathGrid Q b) :
    ∀ l ≤ b, a ≤ l → ∀ i,
      (pathGrid P l).val.testBit i =
        ((pathGrid Q l).val.testBit i ^^
          (decide (∃ k < b, l ≤ k ∧ k % r = i) && δ.val.testBit i)) := fun l hlb => by
  induction hlb using Nat.decreasingInduction with
  | self =>
    intro _ i
    simp [htop, show ¬ ∃ k < b, b ≤ k ∧ k % r = i from fun ⟨_, _, _, _⟩ => by omega]
  | of_succ m hm ih =>
    intro ham i
    have htop_m : m < 2 ^ (r - 2) * r := lt_of_lt_of_le hm hb
    rw [pathGrid_testBit_step P htop_m i, pathGrid_testBit_step Q htop_m i, ih (by omega) i,
      hsteps ⟨m, htop_m⟩ ham hm]
    by_cases hi : i = m % r
    · subst hi
      have hnot : ¬ ∃ k < b, m + 1 ≤ k ∧ k % r = m % r := fun ⟨k, hk2, hk1, hmod⟩ => by
        have : b ≤ a + r := by omega
        rcases le_or_gt (k / r) (m / r) with h | h <;>
          nlinarith [Nat.div_add_mod k r, Nat.div_add_mod m r]
      have hex : ∃ k < b, m ≤ k ∧ k % r = m % r := ⟨m, hm, le_rfl, rfl⟩
      grind
    · simp only [show (∃ k < b, m + 1 ≤ k ∧ k % r = i) ↔ (∃ k < b, m ≤ k ∧ k % r = i) from
        ⟨fun ⟨k, h2, h1, h3⟩ => ⟨k, h2, by omega, h3⟩,
         fun ⟨k, h2, h1, h3⟩ => ⟨k, h2, by grind, h3⟩⟩,
        hi, decide_false, Bool.and_false, Bool.xor_false]

private theorem pathGrid_block_xor (hr : 0 < r) {P Q : XorPath r} {j : ℕ} (hj : j < 2 ^ (r - 2))
    (δ : GridCol r) (htop : pathGrid P ((j + 1) * r) = pathGrid Q ((j + 1) * r))
    (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), j * r ≤ k.val → k.val < (j + 1) * r →
      P.steps k = (Q.steps k ^^ δ.val.testBit (k.val % r))) :
    (pathGrid P (j * r)).val = (pathGrid Q (j * r)).val ^^^ δ.val :=
  eq_of_forall_testBit_lt (pathGrid _ _).isLt
    (Nat.xor_lt_two_pow (pathGrid Q _).isLt δ.isLt) fun i => by
    rw [pathGrid_testBit_of_steps_xor P Q (by nlinarith)
      (by rw [Nat.add_one_mul, Nat.add_sub_cancel_left]) δ hsteps htop _ (by nlinarith) le_rfl,
      Nat.testBit_xor, decide_eq_true (exists_mod_in_block j i), Bool.true_and]

private theorem pathGrid_shiftBlock_of_le (hr : 0 < r) (P : XorPath r)
    {j : ℕ} (hj : j < 2 ^ (r - 2)) (δ : GridCol r) {l : ℕ} (hl : l ≤ j * r) :
    (pathGrid (shiftBlock P j δ) l).val = (pathGrid P l).val ^^^ δ.val :=
  pathGrid_xor_of_steps_eq (a := 0) (by nlinarith)
    (pathGrid_block_xor hr hj δ (pathGrid_shiftBlock_of_ge P j δ le_rfl) fun k h1 h2 => by
      simp [shiftBlock, show k.val / r = j by rw [Nat.div_eq_of_lt_le] <;> nlinarith])
    (fun k _ hk => by
      simp [shiftBlock, Nat.ne_of_lt (Nat.div_lt_of_lt_mul (mul_comm j r ▸ hk))])
    l hl (Nat.zero_le l)

/-- Path indicator on vertices of `XorDagVertex r`. -/
def isOnPath (P : XorPath r) : XorDagVertex r → Bool
  | .grid l x => decide (1 ≤ l.val ∧ x = pathGrid P l.val)
  | .tree d i => decide (P.xTop.val / 2 ^ (r - d.val) = i.val)

/-- Path indicator at a grid vertex. -/
theorem isOnPath_grid (P : XorPath r) (l : Fin (2 ^ (r - 2) * r + 1)) (x : GridCol r) :
    isOnPath P (.grid l x) = decide (1 ≤ l.val ∧ x = pathGrid P l.val) := by rfl

private theorem isOnPath_grid_zero (P : XorPath r) (x : GridCol r) :
    isOnPath P (.grid 0 x) = false := by
  simp [isOnPath]

private theorem isOnPath_sink (hr : 0 < r) (P : XorPath r) : isOnPath P (xorSink r hr) = true := by
  simp [isOnPath, xorSink, Nat.div_eq_of_lt P.xTop.isLt]

private theorem le_grid_level_of_block_lt {j : ℕ} {l : Fin (2 ^ (r - 2) * r + 1)}
    {x : GridCol r} (hv : j < blockOfVertex r (.grid l x)) : (j + 1) * r ≤ l.val :=
  (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero fun h => by simp [blockOfVertex, h] at hv)).1 hv

/-- Shifting block `j` leaves `isOnPath` unchanged on every vertex strictly above block `j`. -/
theorem isOnPath_shiftBlock_gt {P : XorPath r} {j : ℕ} {δ : GridCol r} {v : XorDagVertex r}
    (hv : j < blockOfVertex r v) : isOnPath (shiftBlock P j δ) v = isOnPath P v := by
  cases v with
  | grid l x => simp only [isOnPath, pathGrid_shiftBlock_of_ge P j δ (le_grid_level_of_block_lt hv)]
  | tree _ _ => rfl

/-- Below block `j`, at most one shift mask `δ` puts a given vertex `v` onto `shiftBlock P j δ`. -/
theorem isOnPath_grid_lt_inj (hr : 0 < r) {P : XorPath r} {j : ℕ} (hj : j < 2 ^ (r - 2))
    {v : XorDagVertex r} (hv : blockOfVertex r v < j) {δ₁ δ₂ : GridCol r}
    (h₁ : isOnPath (shiftBlock P j δ₁) v = true) (h₂ : isOnPath (shiftBlock P j δ₂) v = true) :
    δ₁ = δ₂ := by
  rcases v with ⟨l, x⟩ | ⟨_, _⟩
  · simp only [isOnPath, decide_eq_true_eq] at h₁ h₂
    have hlt := (Nat.lt_mul_of_div_lt hv hr).le
    have h1 := (congrArg Fin.val h₁.2).trans (pathGrid_shiftBlock_of_le hr P hj δ₁ hlt)
    have h2 := (congrArg Fin.val h₂.2).trans (pathGrid_shiftBlock_of_le hr P hj δ₂ hlt)
    exact Fin.ext (by
      simpa [← Nat.xor_assoc] using congrArg ((pathGrid P l.val).val ^^^ ·) (h1.symm.trans h2))
  · simp only [blockOfVertex] at hv
    omega

private theorem isOnPath_pred (hr : 0 < r) (P : XorPath r) {v u₁ u₂ : XorDagVertex r}
    (hv : xorPreds r v = some (u₁, u₂)) (hon : isOnPath P v = true)
    (hnot1 : ∀ x : GridCol r, v ≠ .grid ⟨1, layer1_lt hr⟩ x) :
    isOnPath P u₁ = true ∨ isOnPath P u₂ = true := by
  rcases v with ⟨⟨_ | _ | k', hk⟩, x⟩ | ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
  · cases hv
  · exact absurd rfl (hnot1 x)
  · obtain ⟨_, rfl⟩ := of_decide_eq_true hon
    cases hv
    have hpg := pathGrid_step P (show k' + 1 < 2 ^ (r - 2) * r by omega)
    cases hb : P.steps ⟨k' + 1, by omega⟩ <;> simp [isOnPath, hpg, hb]
  · have hon' : P.xTop.val / 2 ^ (r - d) = i := of_decide_eq_true hon
    rw [xorPreds] at hv
    split_ifs at hv with hd1 <;> cases hv
    · have : (P.xTop.val / 2 ^ (r - (d + 1))) / 2 = i := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show r - (d + 1) + 1 = r - d by omega, hon']
      grind [isOnPath]
    · rw [show r - d = 1 by omega, pow_one] at hon'
      have hge1 : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
      simp only [isOnPath, hge1, true_and, decide_eq_true_eq, Fin.ext_iff, pathGrid_top]
      omega

/-! ### 4. Stone truth assignments, red-variable lookup, and falsified-clause lemma -/

/-- Truth assignment induced by stone embedding `π`, path `P`, and unused-stone coloring `ρ`. -/
noncomputable def stoneAssign (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r) :
    StoneV r → Bool
  | .inl (v, j) => (π v).val.testBit j.val
  | .inr s => Function.extend π (fun v => !(isOnPath P v)) ρ s

/-- Bit-variable evaluation of `stoneAssign`. -/
@[simp]
theorem stoneAssign_inl (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    (v : XorDagVertex r) (j : Fin (stoneBits r)) :
    stoneAssign π P ρ (.inl (v, j)) = (π v).val.testBit j.val := by rfl

/-- Red-variable evaluation of `stoneAssign` on a stone assigned to vertex `v`. -/
@[simp]
theorem stoneAssign_inr_image (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    (v : XorDagVertex r) : stoneAssign π P ρ (.inr (π v)) = !(isOnPath P v) := by
  simp [stoneAssign, π.injective.extend_apply]

/-- Red-variable evaluation of `stoneAssign` on a stone outside the image of `π`. -/
theorem stoneAssign_inr_notMem (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    {s : StoneId r} (hs : ∀ v, π v ≠ s) : stoneAssign π P ρ (.inr s) = ρ s :=
  Function.extend_apply' (fun v => !(isOnPath P v)) ρ s fun ⟨v, hv⟩ => hs v hv

/-- Vertex whose stone's red-variable is queried by `var`, if any. -/
noncomputable def redVertOfVar (π : StoneEmb r) : StoneV r → Option (XorDagVertex r)
  | .inl _ => none
  | .inr stone => Function.extend π some (fun _ => none) stone

/-- `redVertOfVar π var = some v` holds iff `var` is the red-variable of vertex `v`'s stone. -/
@[simp]
theorem redVertOfVar_eq_some_iff (π : StoneEmb r) {var : StoneV r} {v : XorDagVertex r} :
    redVertOfVar π var = some v ↔ var = .inr (π v) := by
  cases var with
  | inl _ => simp [redVertOfVar]
  | inr stone =>
    simp only [redVertOfVar, Function.extend_def]
    split_ifs with hex
    · rw [Option.some.injEq, Sum.inr.injEq, ← π.injective.eq_iff, hex.choose_spec, eq_comm]
    · simp [show stone ≠ π v from fun h => hex ⟨v, h.symm⟩]

/-- Any variable not mapped to a vertex stone by `redVertOfVar π` has path-independent
`stoneAssign`. -/
theorem stoneAssign_eq_of_redVertOfVar_none (π : StoneEmb r) (P Q : XorPath r) (ρ : StoneColor r)
    {var : StoneV r} (h : redVertOfVar π var = none) :
    stoneAssign π P ρ var = stoneAssign π Q ρ var :=
  match var, h with
  | .inl _, _ => rfl
  | .inr stone, h =>
    have hnot : ∀ v, π v ≠ stone := fun v hv =>
      Option.some_ne_none v (((redVertOfVar_eq_some_iff π (v := v)).2 (hv ▸ rfl)).symm.trans h)
    (stoneAssign_inr_notMem π P ρ hnot).trans (stoneAssign_inr_notMem π Q ρ hnot).symm

/-- Overwrite the binary stone address of the active layer-1 vertex on `P'` with `s₀`. -/
noncomputable def overwriteAssign (π : StoneEmb r) (P' : XorPath r) (ρ : StoneColor r)
    (hl1 : 1 < 2 ^ (r - 2) * r + 1) (s₀ : StoneId r) : StoneV r → Bool
  | .inl (v, j) =>
      if v = .grid ⟨1, hl1⟩ (pathGrid P' 1) then s₀.val.testBit j.val
      else stoneAssign π P' ρ (.inl (v, j))
  | .inr s => stoneAssign π P' ρ (.inr s)

/-- Bit-variable evaluation of `overwriteAssign`. -/
@[simp]
theorem overwriteAssign_inl (π : StoneEmb r) (P' : XorPath r) (ρ : StoneColor r)
    (hl1 : 1 < 2 ^ (r - 2) * r + 1) (s₀ : StoneId r) (v : XorDagVertex r) (j : Fin (stoneBits r)) :
    overwriteAssign π P' ρ hl1 s₀ (.inl (v, j)) =
      if v = .grid ⟨1, hl1⟩ (pathGrid P' 1) then s₀.val.testBit j.val
      else (π v).val.testBit j.val := by rfl

/-- Red-variable evaluation of `overwriteAssign` matches `stoneAssign`. -/
@[simp]
theorem overwriteAssign_inr (π : StoneEmb r) (P' : XorPath r) (ρ : StoneColor r)
    (hl1 : 1 < 2 ^ (r - 2) * r + 1) (s₀ s : StoneId r) :
    overwriteAssign π P' ρ hl1 s₀ (.inr s) = stoneAssign π P' ρ (.inr s) := by rfl

private theorem binaryStoneCNF_falsifies_layer1_of_color (hr : 0 < r) (P : XorPath r)
    (f : XorDagVertex r → StoneId r) {σ : StoneV r → Bool}
    (hbit : ∀ v j, σ (.inl (v, j)) = (f v).val.testBit j.val)
    (hred : ∀ v, σ (.inr (f v)) = !(isOnPath P v)) {c : Clause (StoneV r)}
    (hc : c ∈ stoneCNF hr) (heval : c.eval σ = false) :
    ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1),
      (.inr (f (.grid ⟨1, hl1⟩ (pathGrid P 1))), true) ∈ c ∧
      ∀ l ∈ stoneNeq (stoneBits r) (.grid ⟨1, hl1⟩ (pathGrid P 1))
          (f (.grid ⟨1, hl1⟩ (pathGrid P 1))), l ∈ c := by
  have hl1 : 1 < 2 ^ (r - 2) * r + 1 := layer1_lt hr
  have hneq : ∀ v s, (∀ j : Fin (stoneBits r), σ (.inl (v, j)) = s.val.testBit j.val) → s = f v :=
    fun v s hs => Fin.ext (eq_of_forall_testBit_lt s.isLt (f v).isLt
      fun j => (hs j).symm.trans (hbit v j))
  rcases mem_binaryStoneCNF_iff.1 hc with
    ⟨v, hvnone, s, rfl⟩ | ⟨v, u₁, u₂, hxp, s₃, s₁, s₂, rfl⟩ | ⟨s, rfl⟩
  · simp only [stoneSourceClause_eval_false_iff, stoneNeq_eval_false_iff] at heval
    rcases v with ⟨⟨_ | _, _⟩, x⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩
    · simp [hneq _ s heval.1, hred, isOnPath_grid_zero] at heval
    · cases hvnone
    · rw [xorPreds] at hvnone
      split_ifs at hvnone
  · simp only [stoneInternalClause_eval_false_iff, stoneNeq_eval_false_iff] at heval
    have h3 := hneq v s₃ heval.1
    simp only [h3, hneq u₁ s₁ heval.2.1, hneq u₂ s₂ heval.2.2.1, hred, Bool.not_eq_false',
      Bool.not_eq_true'] at heval
    obtain ⟨x, rfl⟩ : ∃ x, v = .grid ⟨1, hl1⟩ x := by_contra fun hnot =>
      (isOnPath_pred hr P hxp heval.2.2.2.2.2 fun x heq => hnot ⟨x, heq⟩).elim (by grind) (by grind)
    obtain ⟨_, rfl⟩ := of_decide_eq_true heval.2.2.2.2.2
    exact ⟨hl1, by simp [stoneInternalClause, h3],
      fun l hl => by simp [stoneInternalClause, h3, hl]⟩
  · simp only [stoneSinkClause_eval_false_iff, stoneNeq_eval_false_iff] at heval
    simp [hneq _ s heval.1, hred, isOnPath_sink] at heval

/-- Any clause of `binaryStoneCNF` falsified by `stoneAssign π P ρ` must be an internal clause at
the active layer-1 vertex `.grid 1 (pathGrid P 1)`. -/
theorem stoneAssign_falsifies_layer1 (hr : 0 < r) (π : StoneEmb r) (P : XorPath r)
    (ρ : StoneColor r) {c : Clause (StoneV r)} (hc : c ∈ stoneCNF hr)
    (heval : c.eval (stoneAssign π P ρ) = false) :
    ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1),
      (.inr (π (.grid ⟨1, hl1⟩ (pathGrid P 1))), true) ∈ c ∧
      ∀ l ∈ stoneNeq (stoneBits r) (.grid ⟨1, hl1⟩ (pathGrid P 1))
          (π (.grid ⟨1, hl1⟩ (pathGrid P 1))), l ∈ c :=
  binaryStoneCNF_falsifies_layer1_of_color hr P π (fun _ _ => rfl) (stoneAssign_inr_image π P ρ)
    hc heval

/-- A single clause of `binaryStoneCNF` cannot be falsified simultaneously under both polarities of
an unused stone `s₀` written onto the active layer-1 vertex. -/
theorem deadRed_overwrite_contradiction (hr : 0 < r) (π : StoneEmb r) (P' : XorPath r)
    (ρ₁ ρ₂ : StoneColor r) {s₀ : StoneId r} (hs₀_not : ∀ v, π v ≠ s₀)
    (hρ₁ : ρ₁ s₀ = false) (hρ₂ : ρ₂ s₀ = true) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {c : Clause (StoneV r)} (hc_mem : c ∈ stoneCNF hr)
    (hc₁ : c.eval (overwriteAssign π P' ρ₁ hl1 s₀) = false)
    (hc₂ : c.eval (overwriteAssign π P' ρ₂ hl1 s₀) = false) : False := by
  let v₁ : XorDagVertex r := .grid ⟨1, hl1⟩ (pathGrid P' 1)
  obtain ⟨hl1', hmem, _⟩ := binaryStoneCNF_falsifies_layer1_of_color hr P'
    (fun v => if v = v₁ then s₀ else π v)
    (fun v j => by split_ifs <;> simp [overwriteAssign, v₁, *])
    (fun v => by
      split_ifs with hv
      · simp [hv, v₁, stoneAssign_inr_notMem π P' ρ₁ hs₀_not, hρ₁, isOnPath]
      · simp) hc_mem hc₁
  exact Bool.false_ne_true (hc₂.symm.trans
    ((Clause.eval_eq_true_iff (overwriteAssign π P' ρ₂ hl1 s₀) c).2
      ⟨_, by simpa [v₁] using hmem, by simp [stoneAssign_inr_notMem π P' ρ₂ hs₀_not, hρ₂]⟩))

/-! ### 5. Bit-mixing involution and clean-block path rerouting -/

/-- Bitwise merge of two `r`-bit columns: bits `0` and `≥ l` come from `a`,
and bits `1..l-1` come from `b`. -/
def mixMask (r l : ℕ) (a b : GridCol r) : GridCol r :=
  ⟨a.val ^^^ (((2 ^ (l - 1) - 1) <<< 1) &&& (a.val ^^^ b.val)),
    Nat.xor_lt_two_pow a.isLt (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow a.isLt b.isLt))⟩

private theorem mixMask_testBit {l : ℕ} (a b : GridCol r) (i : Fin r) :
    (mixMask r l a b).val.testBit i.val =
      if i.val = 0 ∨ l ≤ i.val then a.val.testBit i.val else b.val.testBit i.val := by
  simp only [mixMask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, ge_iff_le]
  split_ifs with h <;> grind

private theorem mixMask_mixMask {l : ℕ} (a b : GridCol r) :
    mixMask r l (mixMask r l a b) (mixMask r l b a) = a :=
  Fin.ext (eq_of_forall_testBit_lt (mixMask r l _ _).isLt a.isLt fun i => by
    simp only [mixMask_testBit]
    split_ifs <;> rfl)

/-- Involutive bit-mixing bijection on pairs of `r`-bit columns. -/
def mixPairEquiv (r l : ℕ) : GridCol r × GridCol r ≃ GridCol r × GridCol r where
  toFun p := (mixMask r l p.1 p.2, mixMask r l p.2 p.1)
  invFun p := (mixMask r l p.1 p.2, mixMask r l p.2 p.1)
  left_inv := fun ⟨a, b⟩ => Prod.ext (mixMask_mixMask a b) (mixMask_mixMask b a)
  right_inv := fun ⟨a, b⟩ => Prod.ext (mixMask_mixMask a b) (mixMask_mixMask b a)

/-- First component of `mixPairEquiv r l p` is `mixMask r l p.1 p.2`. -/
@[simp]
theorem mixPairEquiv_fst (r l : ℕ) (p : GridCol r × GridCol r) :
    (mixPairEquiv r l p).1 = mixMask r l p.1 p.2 := by rfl

/-- Reroute `P` through clean block `jStar` to column `y`, travel straight down column `y` to
layer `r`, and transition inside block `0` to layer-1 target column `v_x`. -/
def reroutePath (P : XorPath r) (jStar : ℕ) (y v_x : GridCol r) : XorPath r where
  xTop := P.xTop
  steps k :=
    if (jStar + 1) * r ≤ k.val then P.steps k
    else if jStar * r ≤ k.val then
      Bool.xor ((pathGrid P ((jStar + 1) * r)).val.testBit (k.val % r)) (y.val.testBit (k.val % r))
    else if r < k.val then false
    else if 1 ≤ k.val then Bool.xor (y.val.testBit (k.val % r)) (v_x.val.testBit (k.val % r))
    else false

private theorem pathGrid_reroutePath_of_ge (P : XorPath r) (jStar : ℕ) (y v_x : GridCol r)
    {l : ℕ} (hl : (jStar + 1) * r ≤ l) : pathGrid (reroutePath P jStar y v_x) l = pathGrid P l :=
  pathGrid_eq_of_steps_eq_ge (reroutePath P jStar y v_x) P rfl
    (fun _ hk => by simp [reroutePath, hk]) l hl

/-- Rerouting through clean block `jStar` preserves `isOnPath` strictly above block `jStar`. -/
theorem isOnPath_reroutePath_gt {P : XorPath r} {jStar : ℕ} {y v_x : GridCol r}
    {v : XorDagVertex r} (hv : jStar < blockOfVertex r v) :
    isOnPath (reroutePath P jStar y v_x) v = isOnPath P v := by
  cases v with
  | grid l x =>
    simp only [isOnPath, pathGrid_reroutePath_of_ge P jStar y v_x (le_grid_level_of_block_lt hv)]
  | tree _ _ => rfl

private theorem pathGrid_reroutePath_topBlock (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) :
    pathGrid (reroutePath P jStar y v_x) (jStar * r) = y := by
  let z := pathGrid P ((jStar + 1) * r)
  have h := pathGrid_block_xor hr hj (Q := ⟨z, fun _ => false⟩)
    ⟨z.val ^^^ y.val, Nat.xor_lt_two_pow z.isLt y.isLt⟩
    ((pathGrid_reroutePath_of_ge P jStar y v_x le_rfl).trans (pathGrid_constFalse z _).symm)
    fun k h1 h2 => by simp [reroutePath, not_le.2 h2, h1, Nat.testBit_xor, z]
  exact Fin.ext (by simpa [pathGrid_constFalse, ← Nat.xor_assoc] using h)

/-- Between layers `r + 1` and `jStar * r`, `reroutePath P jStar y v_x` stays on column `y`. -/
theorem pathGrid_reroutePath_col (hr : 0 < r) (P : XorPath r) {jStar : ℕ}
    (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) {l : ℕ} (h1 : r + 1 ≤ l) (h2 : l ≤ jStar * r) :
    pathGrid (reroutePath P jStar y v_x) l = y :=
  (pathGrid_eq_of_steps_false (reroutePath P jStar y v_x) (a := r + 1) (b := jStar * r)
    (by nlinarith) (fun k hk1 hk2 => by
      simp [reroutePath, show ¬ (jStar + 1) * r ≤ k.val by nlinarith,
        show ¬ jStar * r ≤ k.val by omega, show r < k.val by omega]) h1 h2).trans
    (pathGrid_reroutePath_topBlock hr P hj y v_x)

/-- Inside block `0` (`1 ≤ l ≤ r`), `reroutePath P jStar y v_x` visits `mixMask r l v_x y`. -/
theorem pathGrid_reroutePath_low (hr : 0 < r) (P : XorPath r) {jStar : ℕ} (hj2 : 2 ≤ jStar)
    (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ r) :
    pathGrid (reroutePath P jStar y v_x) l = mixMask r l v_x y := by
  refine Fin.ext (eq_of_forall_testBit_lt (pathGrid _ l).isLt (mixMask r l v_x y).isLt fun i => ?_)
  rw [pathGrid_testBit_of_steps_xor (reroutePath P jStar y v_x) ⟨y, fun _ => false⟩ (a := 1)
    (b := r + 1) (by nlinarith) (by omega) ⟨y.val ^^^ v_x.val, Nat.xor_lt_two_pow y.isLt v_x.isLt⟩
    (fun k hk1 hk2 => by
      simp [reroutePath, show ¬ (jStar + 1) * r ≤ k.val by nlinarith,
        show ¬ jStar * r ≤ k.val by nlinarith, show ¬ r < k.val by omega, hk1, Nat.testBit_xor])
    ((pathGrid_reroutePath_col hr P hj y v_x le_rfl (by nlinarith)).trans
      (pathGrid_constFalse y _).symm) l (by omega) h1 i.val, pathGrid_constFalse, mixMask_testBit]
  have hiff : (∃ k < r + 1, l ≤ k ∧ k % r = i.val) ↔ i.val = 0 ∨ l ≤ i.val :=
    ⟨fun ⟨k, hk2, hk1, hmod⟩ => if hkr : k = r then Or.inl (by simpa [hkr] using hmod.symm)
      else Or.inr ((Nat.mod_eq_of_lt (by omega : k < r) ▸ hmod) ▸ hk1),
     fun h => h.elim (fun hi0 => ⟨r, Nat.lt_succ_self r, h2, by simp [hi0]⟩)
       (fun hli => ⟨i.val, by omega, hli, Nat.mod_eq_of_lt i.isLt⟩)⟩
  simp only [hiff, Nat.testBit_xor]
  grind

/-- At grid layer `1`, `reroutePath P jStar y v_x` lands at target column `v_x`. -/
theorem pathGrid_reroutePath_one (hr : 0 < r) (P : XorPath r) {jStar : ℕ} (hj2 : 2 ≤ jStar)
    (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) :
    pathGrid (reroutePath P jStar y v_x) 1 = v_x := by
  rw [pathGrid_reroutePath_low hr P hj2 hj y v_x le_rfl hr]
  exact Fin.ext (eq_of_forall_testBit_lt (mixMask r 1 v_x y).isLt v_x.isLt fun i => by
    simp only [mixMask_testBit, show i.val = 0 ∨ 1 ≤ i.val by omega, ↓reduceIte])

end Helpers

end Cslib.Logic.PL.Regular.Internal
