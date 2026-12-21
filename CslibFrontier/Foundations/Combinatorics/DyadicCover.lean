/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Canonical Dyadic Interval Cover

Standalone canonical maximal dyadic interval decomposition (`DyadicBlock`, `dyadicCover`) shared by
multidimensional dyadic box queries and `#14000` (fuzzy PSI, motivated by oblivious-protocol-routing
and prefix-decomposition constructions in [RichardsonRosulekXu2024]; Sections 4.1 and 4.4 of ePrint
2024/1642 describe bucket hashing and garbled distance comparisons rather than defining this
maximal dyadic cover verbatim). Maximal aligned dyadic blocks
`B = ⟨step, idx⟩ ↦ [idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]` contained in `[lo, hi]` partition
`[lo, hi]`, and `dyadicCover` constructs them directly from the `2 * (Nat.log 2 (hi - lo + 1) + 1)`
canonical endpoint candidates (`card_dyadicCover_le_log`).

## Main definitions

* `Cslib.DyadicCover.DyadicBlock`: named `(step, idx)` record for an aligned dyadic block
  `[idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]`.
* `Cslib.DyadicCover.InBlock`: membership `x / 2 ^ B.step = B.idx` of `x` in dyadic block `B`.
* `Cslib.DyadicCover.BlockSub`: inclusion of `B` in `[lo, hi]`.
* `Cslib.DyadicCover.IsCanonicalBlock`: maximal dyadic blocks of `[lo, hi]`.
* `Cslib.DyadicCover.dyadicCover`: computable finset of canonical dyadic blocks covering
  `[lo, hi]`.

## Main results

* `Cslib.DyadicCover.dyadicCover_partition`: `lo ≤ x ∧ x ≤ hi` holds iff `x` lies in a unique
  block of `dyadicCover lo hi`.
* `Cslib.DyadicCover.card_dyadicCover_le_log`: `(dyadicCover lo hi).card` is at most
  `2 * (Nat.log 2 (hi - lo + 1) + 1)`.
-/

public section

namespace Cslib.DyadicCover

/-- An aligned dyadic block `[idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]`. -/
@[ext]
structure DyadicBlock where
  /-- Dyadic scale exponent `step` (`width = 2 ^ step`). -/
  step : ℕ
  /-- Aligned block index at scale `step`. -/
  idx : ℕ
  deriving Repr

instance : DecidableEq DyadicBlock := fun a b =>
  decidable_of_iff (a.step = b.step ∧ a.idx = b.idx)
    ⟨fun h => DyadicBlock.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `x` lies in the aligned dyadic block `B`, i.e. in
`[B.idx * 2 ^ B.step, (B.idx + 1) * 2 ^ B.step - 1]`. -/
@[expose] def InBlock (x : ℕ) (B : DyadicBlock) : Prop := x / 2 ^ B.step = B.idx

instance (x : ℕ) (B : DyadicBlock) : Decidable (InBlock x B) :=
  inferInstanceAs (Decidable (x / 2 ^ B.step = B.idx))

/-- The aligned dyadic block `B` is contained in the integer interval `[lo, hi]`. -/
@[expose] def BlockSub (lo hi : ℕ) (B : DyadicBlock) : Prop :=
  lo ≤ B.idx * 2 ^ B.step ∧ (B.idx + 1) * 2 ^ B.step ≤ hi + 1

instance (lo hi : ℕ) (B : DyadicBlock) : Decidable (BlockSub lo hi B) :=
  inferInstanceAs (Decidable (lo ≤ B.idx * 2 ^ B.step ∧ (B.idx + 1) * 2 ^ B.step ≤ hi + 1))

/-- A canonical block of `[lo, hi]`: contained in `[lo, hi]`, while its parent is not. -/
@[expose] def IsCanonicalBlock (lo hi : ℕ) (B : DyadicBlock) : Prop :=
  BlockSub lo hi B ∧ ¬ BlockSub lo hi ⟨B.step + 1, B.idx / 2⟩

instance (lo hi : ℕ) (B : DyadicBlock) : Decidable (IsCanonicalBlock lo hi B) :=
  inferInstanceAs (Decidable (BlockSub lo hi B ∧ ¬ BlockSub lo hi ⟨B.step + 1, B.idx / 2⟩))

private theorem canonical_idx_cases {lo hi : ℕ} {B : DyadicBlock} (h : IsCanonicalBlock lo hi B) :
    B.idx = (lo + 2 ^ B.step - 1) / 2 ^ B.step ∨ B.idx = (hi + 1) / 2 ^ B.step - 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [BlockSub, pow_succ] at h1 h2 h3
  have hp : 0 < 2 ^ B.step := Nat.two_pow_pos _
  generalize 2 ^ B.step = p at hp h1 h2 h3 ⊢
  obtain ⟨q, hq | hq⟩ : ∃ q, B.idx = 2 * q ∨ B.idx = 2 * q + 1 := ⟨B.idx / 2, by omega⟩
  all_goals rw [hq] at h1 h2 h3 ⊢
  · exact Or.inr (Nat.eq_sub_of_add_eq (Nat.div_eq_of_lt_le h2 (by grind)).symm)
  · exact Or.inl (Nat.div_eq_of_lt_le (by grind) (by grind)).symm

/-- Computable canonical dyadic decomposition of `[lo, hi]`: filters the
`2 * (Nat.log 2 (hi - lo + 1) + 1)` endpoint candidates at scales `s ≤ Nat.log 2 (hi - lo + 1)`
by `IsCanonicalBlock lo hi`. -/
@[expose] def dyadicCover (lo hi : ℕ) : Finset DyadicBlock :=
  ((Finset.range (Nat.log 2 (hi - lo + 1) + 1)).biUnion
    (fun s => {⟨s, (lo + 2 ^ s - 1) / 2 ^ s⟩, ⟨s, (hi + 1) / 2 ^ s - 1⟩})).filter
    (IsCanonicalBlock lo hi)

/-- Semantic form of `BlockSub`: every point of the block lies in `[lo, hi]`. -/
theorem blockSub_iff {lo hi : ℕ} {B : DyadicBlock} :
    BlockSub lo hi B ↔ ∀ y, y / 2 ^ B.step = B.idx → lo ≤ y ∧ y ≤ hi := by
  have hp : 0 < 2 ^ B.step := Nat.two_pow_pos _
  refine ⟨fun ⟨h1, h2⟩ y hy => by grind [Nat.div_add_mod y (2 ^ B.step), Nat.mod_lt y hp],
    fun h => ?_⟩
  have h1 := (h _ (Nat.mul_div_cancel B.idx hp)).1
  have h2 := (h ((B.idx + 1) * 2 ^ B.step - 1) (Nat.div_eq_of_lt_le (by grind) (by grind))).2
  grind [BlockSub]

/-- Membership in `dyadicCover` is exactly canonicity. -/
theorem mem_dyadicCover {lo hi : ℕ} {B : DyadicBlock} :
    B ∈ dyadicCover lo hi ↔ IsCanonicalBlock lo hi B := by
  simp only [dyadicCover, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton, DyadicBlock.ext_iff]
  refine ⟨And.right, fun h => ⟨⟨B.step, ?_, ?_⟩, h⟩⟩
  · exact Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) (by grind [IsCanonicalBlock, BlockSub]))
  · rcases canonical_idx_cases h with e | e <;> simp [e]

/-- Every block of `dyadicCover lo hi` has size at most `hi - lo + 1`. -/
theorem pow_le_of_mem_dyadicCover {lo hi : ℕ} {B : DyadicBlock} (h : B ∈ dyadicCover lo hi) :
    2 ^ B.step ≤ hi - lo + 1 := by
  have := (mem_dyadicCover.1 h).1
  grind [BlockSub]

/-- Every point of a block of `dyadicCover lo hi` lies in `[lo, hi]`. -/
theorem mem_Icc_of_mem_dyadicCover {lo hi x : ℕ} {B : DyadicBlock} (h : B ∈ dyadicCover lo hi)
    (hx : InBlock x B) : lo ≤ x ∧ x ≤ hi :=
  blockSub_iff.1 (mem_dyadicCover.1 h).1 x hx

private theorem blockSub_mono {lo hi x s t : ℕ} (hst : s ≤ t)
    (h : BlockSub lo hi ⟨t, x / 2 ^ t⟩) : BlockSub lo hi ⟨s, x / 2 ^ s⟩ :=
  blockSub_iff.2 fun y hy => blockSub_iff.1 h y <| by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hy]

private theorem exists_not_blockSub (lo hi x : ℕ) :
    ∃ s, ¬ BlockSub lo hi ⟨s + 1, x / 2 ^ (s + 1)⟩ :=
  ⟨hi, fun ⟨_, h⟩ => by
    have := Nat.lt_two_pow_self (n := hi + 1)
    grind⟩

/-- **Exact disjoint partition**: a point lies in `[lo, hi]` iff it lies in exactly one block of
`dyadicCover lo hi` (its unique canonical ancestor). -/
theorem dyadicCover_partition (lo hi x : ℕ) :
    (lo ≤ x ∧ x ≤ hi) ↔ ∃! B, B ∈ dyadicCover lo hi ∧ InBlock x B := by
  classical
  refine ⟨fun hx => ?_, fun ⟨_, ⟨hmem, hin⟩, _⟩ => mem_Icc_of_mem_dyadicCover hmem hin⟩
  have hex := exists_not_blockSub lo hi x
  refine ⟨⟨Nat.find hex, x / 2 ^ Nat.find hex⟩, ⟨mem_dyadicCover.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · cases h0 : Nat.find hex with
    | zero => simp only [BlockSub, pow_zero, Nat.div_one, mul_one]; omega
    | succ t => exact not_not.1 (Nat.find_min hex (h0 ▸ Nat.lt_succ_self t))
  · simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using Nat.find_spec hex
  · rintro ⟨s, idx⟩ ⟨hmem, hin⟩
    obtain ⟨h1, h2⟩ := mem_dyadicCover.1 hmem
    rw [← hin, Nat.div_div_eq_div_mul, ← pow_succ] at h2
    obtain rfl : s = Nat.find hex := le_antisymm
      (le_of_not_gt fun hlt => Nat.find_spec hex (blockSub_mono hlt (hin ▸ h1)))
      (Nat.find_min' hex h2)
    exact DyadicBlock.ext rfl hin.symm

/-- **Logarithmic cover size**: `dyadicCover lo hi` filters at most two candidate blocks per scale,
hence output cardinality at most `2 * (Nat.log 2 (hi - lo + 1) + 1)`. -/
theorem card_dyadicCover_le_log (lo hi : ℕ) :
    (dyadicCover lo hi).card ≤ 2 * (Nat.log 2 (hi - lo + 1) + 1) :=
  (Finset.card_filter_le _ _).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun _ _ => Finset.card_le_two).trans_eq (by simp [mul_comm])

/-- Straddling boundary check: `[7, 8]` decomposes into `{⟨0, 7⟩, ⟨0, 8⟩}`. -/
private example : dyadicCover 7 8 = {⟨0, 7⟩, ⟨0, 8⟩} := by
  decide

end Cslib.DyadicCover
