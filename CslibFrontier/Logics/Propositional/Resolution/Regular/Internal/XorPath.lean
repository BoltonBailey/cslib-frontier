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
    (h : ∀ j : Fin q, a.testBit j.val = b.testBit j.val) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < q
  · exact h ⟨i, hi⟩
  · have hpow : 2 ^ q ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hpow),
      Nat.testBit_eq_false_of_lt (hb.trans_le hpow)]

/-- Grid layer `1` is a valid layer index whenever `0 < r`. -/
theorem layer1_lt (hr : 0 < r) : 1 < 2 ^ (r - 2) * r + 1 := by
  have : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
  omega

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

private theorem pos_of_lt_gridTop {l : ℕ} (hl : l < 2 ^ (r - 2) * r) : 0 < r := by
  cases r
  · simp only [zero_tsub, pow_zero, mul_zero, Nat.not_lt_zero] at hl
  · exact Nat.succ_pos _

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

@[local simp]
private theorem pathGrid_top (P : XorPath r) : pathGrid P (2 ^ (r - 2) * r) = P.xTop := by
  rw [pathGrid]
  simp only [lt_irrefl, ↓reduceDIte]

private theorem pathGrid_of_ge_top (P : XorPath r) {l : ℕ} (hl : 2 ^ (r - 2) * r ≤ l) :
    pathGrid P l = P.xTop := by
  rw [pathGrid]
  simp only [not_lt.2 hl, ↓reduceDIte]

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
  cases P.steps ⟨l, hl⟩
  · simp
  · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]

private theorem pathGrid_eq_of_steps_eq_ge (P Q : XorPath r) (htop : P.xTop = Q.xTop)
    {m : ℕ} (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), m ≤ k.val → P.steps k = Q.steps k) :
    ∀ l, m ≤ l → pathGrid P l = pathGrid Q l := by
  intro l hl
  by_cases hle : l ≤ 2 ^ (r - 2) * r
  · revert hl
    induction hle using Nat.decreasingInduction with
    | self =>
      intro _
      simp only [pathGrid_top, htop]
    | of_succ k hk ih =>
      intro hmk
      rw [pathGrid_step P hk, pathGrid_step Q hk, hsteps ⟨k, hk⟩ hmk, ih (by omega)]
  · rw [pathGrid_of_ge_top P (not_le.1 hle).le, pathGrid_of_ge_top Q (not_le.1 hle).le, htop]

private theorem pathGrid_eq_of_steps_false (P : XorPath r) {a b : ℕ} (hb : b ≤ 2 ^ (r - 2) * r)
    (hfalse : ∀ k : Fin (2 ^ (r - 2) * r), a ≤ k.val → k.val < b → P.steps k = false) :
    ∀ l, a ≤ l → l ≤ b → pathGrid P l = pathGrid P b := by
  intro l ha hlb
  revert ha
  induction hlb using Nat.decreasingInduction with
  | self =>
    intro _
    rfl
  | of_succ k hk ih =>
    intro hak
    have hk' : k < 2 ^ (r - 2) * r := lt_of_lt_of_le hk hb
    rw [pathGrid_step P hk', hfalse ⟨k, hk'⟩ hak hk]
    simpa only [Bool.false_eq_true, ↓reduceIte] using ih (by omega)

private theorem pathGrid_xor_of_steps_eq {P Q : XorPath r} {m : ℕ} (hm : m ≤ 2 ^ (r - 2) * r)
    {δ : GridCol r} (hbase : (pathGrid P m).val = (pathGrid Q m).val ^^^ δ.val)
    (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), k.val < m → P.steps k = Q.steps k) :
    ∀ l ≤ m, (pathGrid P l).val = (pathGrid Q l).val ^^^ δ.val := by
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self => exact hbase
  | of_succ k hk ih =>
    have hk' : k < 2 ^ (r - 2) * r := lt_of_lt_of_le hk hm
    rw [pathGrid_step P hk', pathGrid_step Q hk', hsteps ⟨k, hk'⟩ hk]
    cases Q.steps ⟨k, hk'⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
    · simp only [↓reduceIte, ih]
      rw [Nat.xor_assoc, Nat.xor_comm δ.val, ← Nat.xor_assoc]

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
  split_ifs
  · simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rfl

/-- For a valid block `j < 2 ^ (r - 2)`, `shiftBlock P j` is injective in the mask `δ`. -/
theorem shiftBlock_inj (hr : 0 < r) (P : XorPath r) {j : ℕ} (hj : j < 2 ^ (r - 2)) :
    Function.Injective (shiftBlock P j) := by
  intro δ₁ δ₂ h
  refine Fin.ext (eq_of_forall_testBit_lt δ₁.isLt δ₂.isLt fun i => ?_)
  have hk : j * r + i.val < 2 ^ (r - 2) * r := by nlinarith [i.isLt]
  have hdiv : (j * r + i.val) / r = j := by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt i.isLt,
      Nat.zero_add]
  have hmod : (j * r + i.val) % r = i.val := by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hstep := congrArg (fun Q : XorPath r => Q.steps ⟨j * r + i.val, hk⟩) h
  simp only [shiftBlock, hdiv, hmod, ↓reduceIte] at hstep
  exact (by decide : ∀ a b c : Bool, Bool.xor a b = Bool.xor a c → b = c) _ _ _ hstep

private theorem pathGrid_shiftBlock_of_ge (P : XorPath r) (j : ℕ) (δ : GridCol r)
    {l : ℕ} (hl : (j + 1) * r ≤ l) : pathGrid (shiftBlock P j δ) l = pathGrid P l :=
  pathGrid_eq_of_steps_eq_ge (shiftBlock P j δ) P rfl (fun k hk => by
    have hdiv : k.val / r ≠ j := fun heq => by
      have := Nat.div_add_mod k.val r
      have := Nat.mod_lt k.val (pos_of_lt_gridTop k.isLt)
      rw [heq, mul_comm r j] at *
      nlinarith
    simp only [shiftBlock, hdiv, ↓reduceIte]) l hl

private theorem pathGrid_testBit_of_steps_xor (P Q : XorPath r)
    {a b : ℕ} (hb : b ≤ 2 ^ (r - 2) * r) (hlen : b - a ≤ r) (δ : GridCol r)
    (hsteps : ∀ k : Fin (2 ^ (r - 2) * r), a ≤ k.val → k.val < b →
      P.steps k = (Q.steps k ^^ δ.val.testBit (k.val % r)))
    (htop : pathGrid P b = pathGrid Q b) :
    ∀ l, a ≤ l → l ≤ b → ∀ i,
      (pathGrid P l).val.testBit i =
        ((pathGrid Q l).val.testBit i ^^
          (decide (∃ k < b, l ≤ k ∧ k % r = i) && δ.val.testBit i)) := by
  intro l ha hlb
  revert ha
  induction hlb using Nat.decreasingInduction with
  | self =>
    intro _ i
    have hnot : ¬ ∃ k < b, b ≤ k ∧ k % r = i := fun ⟨_, h2, h1, _⟩ => by omega
    simp [htop, hnot]
  | of_succ m hm ih =>
    intro ham i
    have htop_m : m < 2 ^ (r - 2) * r := lt_of_lt_of_le hm hb
    rw [pathGrid_testBit_step P htop_m i, pathGrid_testBit_step Q htop_m i, ih (by omega) i,
      hsteps ⟨m, htop_m⟩ ham hm]
    by_cases hi : i = m % r
    · subst hi
      have hex : ∃ k < b, m ≤ k ∧ k % r = m % r := ⟨m, hm, le_rfl, rfl⟩
      have hnot : ¬ ∃ k < b, m + 1 ≤ k ∧ k % r = m % r := by
        rintro ⟨k, hk2, hk1, hmod⟩
        have := Nat.div_add_mod k r
        have := Nat.div_add_mod m r
        rcases le_or_gt (k / r) (m / r) with hdiv | hdiv
        · have h1 := Nat.mul_le_mul_left r hdiv
          omega
        · have h1 := Nat.mul_le_mul_left r hdiv
          rw [Nat.mul_succ] at h1
          omega
      rw [decide_eq_true hex, decide_eq_false hnot]
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false, Bool.and_true, decide_true]
      cases Q.steps ⟨m, htop_m⟩ <;> cases δ.val.testBit (m % r) <;>
        cases (pathGrid Q (m + 1)).val.testBit (m % r) <;> rfl
    · have heq : (∃ k < b, m + 1 ≤ k ∧ k % r = i) ↔ (∃ k < b, m ≤ k ∧ k % r = i) :=
        ⟨fun ⟨k, h2, h1, h3⟩ => ⟨k, h2, by omega, h3⟩,
         fun ⟨k, h2, h1, h3⟩ => ⟨k, h2, by grind, h3⟩⟩
      simp only [hi, decide_false, Bool.and_false, Bool.xor_false, heq]

private theorem pathGrid_shiftBlock_of_le (hr : 0 < r) (P : XorPath r)
    {j : ℕ} (hj : j < 2 ^ (r - 2)) (δ : GridCol r) {l : ℕ} (hl : l ≤ j * r) :
    (pathGrid (shiftBlock P j δ) l).val = (pathGrid P l).val ^^^ δ.val := by
  have hbase : (pathGrid (shiftBlock P j δ) (j * r)).val = (pathGrid P (j * r)).val ^^^ δ.val := by
    refine eq_of_forall_testBit_lt (pathGrid _ _).isLt
      (Nat.xor_lt_two_pow (pathGrid P (j * r)).isLt δ.isLt) fun i => ?_
    rw [pathGrid_testBit_of_steps_xor (shiftBlock P j δ) P (a := j * r) (b := (j + 1) * r)
      (by nlinarith) (by rw [Nat.add_one_mul, Nat.add_sub_cancel_left]) δ
      (fun k hk1 hk2 => by
        have hdiv : k.val / r = j := by rw [Nat.div_eq_of_lt_le] <;> nlinarith
        simp only [shiftBlock, hdiv, ↓reduceIte])
      (pathGrid_shiftBlock_of_ge P j δ le_rfl) (j * r) le_rfl (by nlinarith) i.val,
      Nat.testBit_xor, decide_eq_true (exists_mod_in_block j i), Bool.true_and]
  exact pathGrid_xor_of_steps_eq (by nlinarith) hbase (fun k hk => by
    have hdiv : k.val / r ≠ j := Nat.ne_of_lt (Nat.div_lt_of_lt_mul (mul_comm j r ▸ hk))
    simp only [shiftBlock, hdiv, ↓reduceIte]) l hl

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
  simp only [isOnPath, xorSink, Nat.sub_zero, decide_eq_true_eq]
  exact Nat.div_eq_of_lt P.xTop.isLt

private theorem le_grid_level_of_block_lt {j : ℕ} {l : Fin (2 ^ (r - 2) * r + 1)}
    {x : GridCol r} (hv : j < blockOfVertex r (.grid l x)) : (j + 1) * r ≤ l.val := by
  have hr : 0 < r := by
    cases r
    · simp only [blockOfVertex, Nat.div_zero] at hv
      omega
    · exact Nat.succ_pos _
  simp only [blockOfVertex] at hv
  have hmul : r * (j + 1) ≤ r * (l.val / r) := Nat.mul_le_mul_left r hv
  have := Nat.div_add_mod l.val r
  have := Nat.mod_lt l.val hr
  rw [mul_comm r (j + 1), mul_comm r (l.val / r)] at hmul
  rw [mul_comm r (l.val / r)] at *
  omega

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
  cases v with
  | tree _ _ =>
    simp only [blockOfVertex] at hv
    omega
  | grid l x =>
    have hlt : l.val < j * r := Nat.lt_mul_of_div_lt hv hr
    simp only [isOnPath, decide_eq_true_eq] at h₁ h₂
    have hval₁ := (congrArg Fin.val h₁.2).trans (pathGrid_shiftBlock_of_le hr P hj δ₁ hlt.le)
    have hval₂ := (congrArg Fin.val h₂.2).trans (pathGrid_shiftBlock_of_le hr P hj δ₂ hlt.le)
    refine Fin.ext ?_
    calc δ₁.val = (pathGrid P l.val).val ^^^ ((pathGrid P l.val).val ^^^ δ₁.val) := by
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      _ = (pathGrid P l.val).val ^^^ ((pathGrid P l.val).val ^^^ δ₂.val) := by rw [← hval₁, hval₂]
      _ = δ₂.val := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem isOnPath_pred (hr : 0 < r) (P : XorPath r) {v u₁ u₂ : XorDagVertex r}
    (hv : xorPreds r v = some (u₁, u₂)) (hon : isOnPath P v = true)
    (hnot1 : ∀ x : GridCol r, v ≠ .grid ⟨1, layer1_lt hr⟩ x) :
    isOnPath P u₁ = true ∨ isOnPath P u₂ = true := by
  rcases v with ⟨⟨_ | _ | k', hk⟩, x⟩ | ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
  · simp only [xorPreds, reduceCtorEq] at hv
  · exact absurd rfl (hnot1 x)
  · simp only [isOnPath, decide_eq_true_eq] at hon
    obtain ⟨_, rfl⟩ := hon
    simp only [xorPreds, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have hpg := pathGrid_step P (show k' + 1 < 2 ^ (r - 2) * r by omega)
    cases hb : P.steps ⟨k' + 1, by omega⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpg
      exact Or.inl (by simp [isOnPath, hpg.symm])
    · simp only [hb, ↓reduceIte] at hpg
      exact Or.inr (by simp [isOnPath, hpg.symm])
  · simp only [isOnPath, decide_eq_true_eq] at hon
    rw [xorPreds] at hv
    split_ifs at hv with hd1
    · simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hpow : 2 ^ (r - d) = 2 ^ (r - (d + 1)) * 2 := by
        rw [show r - d = (r - (d + 1)) + 1 by omega, pow_succ]
      have hdiv2 : (P.xTop.val / 2 ^ (r - (d + 1))) / 2 = i := by
        rw [Nat.div_div_eq_div_mul, ← hpow, hon]
      rcases (by omega : P.xTop.val / 2 ^ (r - (d + 1)) = 2 * i ∨
          P.xTop.val / 2 ^ (r - (d + 1)) = 2 * i + 1) with hm | hm <;>
        simp [isOnPath, hm]
    · simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rw [show r - d = 1 by omega, pow_one] at hon
      have hge1 : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
      rcases (by omega : P.xTop.val = 2 * i ∨ P.xTop.val = 2 * i + 1) with hm | hm
      · exact Or.inl (by simp [isOnPath, hge1, Fin.ext_iff, hm])
      · exact Or.inr (by simp [isOnPath, hge1, Fin.ext_iff, hm])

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
  dsimp only [stoneAssign]
  exact π.injective.extend_apply _ _ v

/-- Red-variable evaluation of `stoneAssign` on a stone outside the image of `π`. -/
theorem stoneAssign_inr_notMem (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    {s : StoneId r} (hs : ∀ v, π v ≠ s) : stoneAssign π P ρ (.inr s) = ρ s := by
  dsimp only [stoneAssign]
  exact Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hs v hv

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
    simp only [redVertOfVar, Sum.inr.injEq]
    constructor
    · intro h
      by_cases hex : ∃ w, π w = stone
      · obtain ⟨w, rfl⟩ := hex
        rw [π.injective.extend_apply some (fun _ => none) w] at h
        exact congrArg π (Option.some.inj h)
      · rw [Function.extend_apply' _ _ _ hex] at h
        cases h
    · rintro rfl
      exact π.injective.extend_apply some (fun _ => none) v

/-- Any variable not mapped to a vertex stone by `redVertOfVar π` has path-independent
`stoneAssign`. -/
theorem stoneAssign_eq_of_redVertOfVar_none (π : StoneEmb r) (P Q : XorPath r) (ρ : StoneColor r)
    {var : StoneV r} (h : redVertOfVar π var = none) :
    stoneAssign π P ρ var = stoneAssign π Q ρ var := by
  cases var with
  | inl p => rfl
  | inr stone =>
    have hnot : ∀ v, π v ≠ stone := fun v hv => by
      have := (redVertOfVar_eq_some_iff π (var := .inr stone) (v := v)).2 (congrArg Sum.inr hv.symm)
      rw [h] at this
      cases this
    rw [stoneAssign_inr_notMem π P ρ hnot, stoneAssign_inr_notMem π Q ρ hnot]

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

private theorem xorPreds_eq_none_grid {v : XorDagVertex r} (h : xorPreds r v = none) :
    ∃ x, v = .grid 0 x := by
  rcases v with ⟨⟨_ | _, hk⟩, x⟩ | ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
  · exact ⟨x, rfl⟩
  · simp only [xorPreds, reduceCtorEq] at h
  · rw [xorPreds] at h
    split_ifs at h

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
  have hneq : ∀ v s, (∀ j : Fin (stoneBits r), σ (.inl (v, j)) = s.val.testBit j.val) →
      s = f v := fun v s hs =>
    Fin.ext (eq_of_forall_testBit_lt s.isLt (f v).isLt fun j => (hs j).symm.trans (hbit v j))
  rcases mem_binaryStoneCNF_iff.1 hc with
    ⟨v, hvnone, s, rfl⟩ | ⟨v, u₁, u₂, hxp, s₃, s₁, s₂, rfl⟩ | ⟨s, rfl⟩
  · simp only [stoneSourceClause_eval_false_iff, stoneNeq_eval_false_iff] at heval
    obtain ⟨x, rfl⟩ := xorPreds_eq_none_grid hvnone
    have hs := hneq _ s heval.1
    have := heval.2
    rw [hs, hred, isOnPath_grid_zero] at this
    exact absurd this (by decide)
  · simp only [stoneInternalClause_eval_false_iff, stoneNeq_eval_false_iff] at heval
    obtain ⟨hs₃_eq, hs₁_eq, hs₂_eq, hr₁, hr₂, hr₃⟩ := heval
    have hs₃ := hneq v s₃ hs₃_eq
    have hs₁ := hneq u₁ s₁ hs₁_eq
    have hs₂ := hneq u₂ s₂ hs₂_eq
    simp only [hs₁, hs₂, hs₃, hred, Bool.not_eq_false', Bool.not_eq_true'] at hr₁ hr₂ hr₃
    have hv_eq : ∃ x, v = .grid ⟨1, hl1⟩ x := by_contra fun hnot =>
      (isOnPath_pred hr P hxp hr₃ fun x heq => hnot ⟨x, heq⟩).elim (by grind) (by grind)
    obtain ⟨x, rfl⟩ := hv_eq
    simp only [isOnPath, decide_eq_true_eq] at hr₃
    obtain ⟨_, rfl⟩ := hr₃
    exact ⟨hl1, by simp [stoneInternalClause, hs₃],
      fun l hl => by simp [stoneInternalClause, hs₃, hl]⟩
  · simp only [stoneSinkClause_eval_false_iff, stoneNeq_eval_false_iff] at heval
    have hs := hneq (xorSink r hr) s heval.1
    have := heval.2
    rw [hs, hred, isOnPath_sink] at this
    exact absurd this (by decide)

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
  let f : XorDagVertex r → StoneId r := fun v => if v = v₁ then s₀ else π v
  obtain ⟨hl1', hmem, _⟩ := binaryStoneCNF_falsifies_layer1_of_color hr P' f
    (fun v j => by by_cases hv : v = v₁ <;> simp [overwriteAssign, f, v₁, hv])
    (fun v => by
      by_cases hv : v = v₁
      · subst hv
        simp [f, v₁, stoneAssign_inr_notMem π P' ρ₁ hs₀_not, hρ₁, isOnPath]
      · simp [f, hv]) hc_mem hc₁
  have hfeq : f (.grid ⟨1, hl1'⟩ (pathGrid P' 1)) = s₀ := by simp [f, v₁]
  rw [hfeq] at hmem
  have htrue : c.eval (overwriteAssign π P' ρ₂ hl1 s₀) = true :=
    (Clause.eval_eq_true_iff _ _).2 ⟨_, hmem, by
      simp [stoneAssign_inr_notMem π P' ρ₂ hs₀_not, hρ₂]⟩
  rw [hc₂] at htrue
  exact absurd htrue (by decide)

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
  by_cases h : i.val = 0 ∨ l ≤ i.val
  · have hcond : (decide (1 ≤ i.val) && decide (i.val - 1 < l - 1)) = false := by
      rcases h with h0 | hl
      · simp [h0]
      · simp [show ¬ i.val - 1 < l - 1 by omega]
    simp [h, hcond]
  · have hcond : (decide (1 ≤ i.val) && decide (i.val - 1 < l - 1)) = true := by
      simp [show 1 ≤ i.val by omega, show i.val - 1 < l - 1 by omega]
    simp only [h, hcond, Bool.true_and, ↓reduceIte]
    cases a.val.testBit i.val <;> cases b.val.testBit i.val <;> rfl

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
  pathGrid_eq_of_steps_eq_ge (reroutePath P jStar y v_x) P rfl (fun k hk => by
    dsimp only [reroutePath]
    exact ite_eq_left_iff.2 fun h => absurd hk h) l hl

/-- Rerouting through clean block `jStar` preserves `isOnPath` strictly above block `jStar`. -/
theorem isOnPath_reroutePath_gt {P : XorPath r} {jStar : ℕ} {y v_x : GridCol r}
    {v : XorDagVertex r} (hv : jStar < blockOfVertex r v) :
    isOnPath (reroutePath P jStar y v_x) v = isOnPath P v := by
  cases v with
  | grid l x =>
    simp only [isOnPath, pathGrid_reroutePath_of_ge P jStar y v_x (le_grid_level_of_block_lt hv)]
  | tree _ _ => rfl

private theorem pathGrid_constFalse (x : GridCol r) (l : ℕ) :
    pathGrid (⟨x, fun _ => false⟩ : XorPath r) l = x := by
  by_cases hlt : l ≤ 2 ^ (r - 2) * r
  · exact (pathGrid_eq_of_steps_false ⟨x, fun _ => false⟩ le_rfl (fun _ _ _ => rfl) l
      (Nat.zero_le l) hlt).trans (pathGrid_top _)
  · exact pathGrid_of_ge_top _ (by omega)

private theorem pathGrid_reroutePath_topBlock (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) :
    pathGrid (reroutePath P jStar y v_x) (jStar * r) = y := by
  let z := pathGrid P ((jStar + 1) * r)
  let Q : XorPath r := ⟨z, fun _ => false⟩
  let δ : GridCol r := ⟨z.val ^^^ y.val, Nat.xor_lt_two_pow z.isLt y.isLt⟩
  refine Fin.ext (eq_of_forall_testBit_lt (pathGrid _ _).isLt y.isLt fun i => ?_)
  rw [pathGrid_testBit_of_steps_xor (reroutePath P jStar y v_x) Q (a := jStar * r)
    (b := (jStar + 1) * r) (by nlinarith) (by rw [Nat.add_one_mul, Nat.add_sub_cancel_left]) δ
    (fun k hk1 hk2 => by
      simp only [reroutePath, not_le.2 hk2, hk1, ↓reduceIte, Q, δ, Bool.false_xor,
        Nat.testBit_xor, z])
    ((pathGrid_reroutePath_of_ge P jStar y v_x le_rfl).trans (pathGrid_constFalse z _).symm)
    (jStar * r) le_rfl (by nlinarith) i.val, pathGrid_constFalse,
    decide_eq_true (exists_mod_in_block jStar i)]
  simp only [Bool.true_and, δ, Nat.testBit_xor]
  cases z.val.testBit i.val <;> cases y.val.testBit i.val <;> rfl

/-- Between layers `r + 1` and `jStar * r`, `reroutePath P jStar y v_x` stays on column `y`. -/
theorem pathGrid_reroutePath_col (hr : 0 < r) (P : XorPath r) {jStar : ℕ}
    (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) {l : ℕ} (h1 : r + 1 ≤ l) (h2 : l ≤ jStar * r) :
    pathGrid (reroutePath P jStar y v_x) l = y :=
  (pathGrid_eq_of_steps_false (reroutePath P jStar y v_x) (a := r + 1) (b := jStar * r)
    (by nlinarith) (fun k hk1 hk2 => by
      simp only [reroutePath, show ¬ (jStar + 1) * r ≤ k.val by nlinarith,
        show ¬ jStar * r ≤ k.val by omega, show r < k.val by omega, ↓reduceIte]) l h1 h2).trans
    (pathGrid_reroutePath_topBlock hr P hj y v_x)

/-- Inside block `0` (`1 ≤ l ≤ r`), `reroutePath P jStar y v_x` visits `mixMask r l v_x y`. -/
theorem pathGrid_reroutePath_low (hr : 0 < r) (P : XorPath r) {jStar : ℕ} (hj2 : 2 ≤ jStar)
    (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ r) :
    pathGrid (reroutePath P jStar y v_x) l = mixMask r l v_x y := by
  let Q : XorPath r := ⟨y, fun _ => false⟩
  let δ : GridCol r := ⟨y.val ^^^ v_x.val, Nat.xor_lt_two_pow y.isLt v_x.isLt⟩
  refine Fin.ext (eq_of_forall_testBit_lt (pathGrid _ l).isLt (mixMask r l v_x y).isLt fun i => ?_)
  rw [pathGrid_testBit_of_steps_xor (reroutePath P jStar y v_x) Q (a := 1) (b := r + 1)
    (by nlinarith) (by omega) δ
    (fun k hk1 hk2 => by
      simp only [reroutePath, show ¬ (jStar + 1) * r ≤ k.val by nlinarith,
        show ¬ jStar * r ≤ k.val by nlinarith, show ¬ r < k.val by omega, hk1, ↓reduceIte,
        Q, δ, Bool.false_xor, Nat.testBit_xor])
    ((pathGrid_reroutePath_col hr P hj y v_x le_rfl (by nlinarith)).trans
      (pathGrid_constFalse y _).symm) l h1 (by omega) i.val, pathGrid_constFalse, mixMask_testBit]
  have hiff : (∃ k < r + 1, l ≤ k ∧ k % r = i.val) ↔ i.val = 0 ∨ l ≤ i.val := by
    refine ⟨fun ⟨k, hk2, hk1, hmod⟩ => ?_, fun h => h.elim
      (fun hi0 => ⟨r, Nat.lt_succ_self r, h2, by rw [Nat.mod_self, hi0]⟩)
      (fun hli => ⟨i.val, by omega, hli, Nat.mod_eq_of_lt i.isLt⟩)⟩
    by_cases hkr : k = r
    · left
      subst hkr
      simpa only [Nat.mod_self] using hmod.symm
    · rw [Nat.mod_eq_of_lt (by omega : k < r)] at hmod
      exact Or.inr (by omega)
  simp only [hiff, δ, Nat.testBit_xor]
  by_cases h : i.val = 0 ∨ l ≤ i.val
  · simp only [h, decide_true, Bool.true_and, ↓reduceIte]
    cases y.val.testBit i.val <;> cases v_x.val.testBit i.val <;> rfl
  · simp only [h, decide_false, Bool.false_and, Bool.xor_false, ↓reduceIte]

/-- At grid layer `1`, `reroutePath P jStar y v_x` lands at target column `v_x`. -/
theorem pathGrid_reroutePath_one (hr : 0 < r) (P : XorPath r) {jStar : ℕ} (hj2 : 2 ≤ jStar)
    (hj : jStar < 2 ^ (r - 2)) (y v_x : GridCol r) :
    pathGrid (reroutePath P jStar y v_x) 1 = v_x := by
  rw [pathGrid_reroutePath_low hr P hj2 hj y v_x le_rfl hr]
  exact Fin.ext (eq_of_forall_testBit_lt (mixMask r 1 v_x y).isLt v_x.isLt fun i => by
    simp only [mixMask_testBit, show i.val = 0 ∨ 1 ≤ i.val by omega, ↓reduceIte])

end Helpers

end Cslib.Logic.PL.Regular.Internal
