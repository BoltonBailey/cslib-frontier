/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Tactic.EncLen

/-!
# The tally language of the xor of majorities of cells

At level `m` the cells are the words `delimit u ++ v` with `u` and `v` words of length `m + 1` that
are not all `true`, so that there are `levelSize m = 2 ^ (m + 1) - 1` words `u`, an odd number, and
as many words `v`. A level has `levelSize m` blocks of `levelSize m` cells, the block of `u` being
the cells with first word `u`. The language `Cslib.Complexity.xorMajorityLanguage A` of an oracle
`A` holds the levels `m` at which the xor of the majorities of the blocks is true, a block holding
its majority when at least `2 ^ m` of its cells are in `A`
(`Cslib.Complexity.mem_xorMajorityLanguage_iff`).

The delimiter makes the first word of a cell recoverable by a machine, which is what the machines in
`Cslib.Complexity.xorMajorityLanguage_mem_parityP_ppOracle` need. This is the language of
[Fortnow2026Oracle, Problem 5.5], with blocks of `2 ^ (m + 1) - 1` cells instead of `m ± 1`.

## Main definitions

* `Cslib.Complexity.levelSize`: the number of blocks, and of cells in a block, at a level.
* `Cslib.Complexity.levelWord`: the words, indexed by `Fin (levelSize m)`.
* `Cslib.Complexity.cellWord`: the cell of a position in the `xorMajority` input.
* `Cslib.Complexity.xorMajorityLanguage`: the tally language of an oracle.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Problem 5.5
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Encoding Finset

/-- The number of words that index the blocks of a level `m`, and the cells of a block:
`2 ^ (m + 1) - 1`, written as an odd number. -/
abbrev levelSize (m : ℕ) : ℕ := 2 * (2 ^ m - 1) + 1

theorem levelSize_eq (m : ℕ) : levelSize m = 2 ^ (m + 1) - 1 := by
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ]
  change 2 * (2 ^ m - 1) + 1 = _
  omega

/-- The words of `m + 1` bits that are not all `true`. -/
abbrev LevelWord (m : ℕ) := {u : Fin (m + 1) → Bool // u ≠ fun _ => true}

theorem card_levelWord (m : ℕ) : Fintype.card (LevelWord m) = levelSize m := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, levelSize_eq]
  simp

/-- The words of a level, numbered by `Fin (levelSize m)`. -/
noncomputable def levelEquiv (m : ℕ) : Fin (levelSize m) ≃ LevelWord m :=
  (Fintype.equivFinOfCardEq (card_levelWord m)).symm

/-- The word of a level that numbers a block, or a position in a block. -/
noncomputable def levelWord (m : ℕ) (i : Fin (levelSize m)) : List Bool :=
  List.ofFn (levelEquiv m i).val

@[simp] theorem length_levelWord (m : ℕ) (i : Fin (levelSize m)) :
    (levelWord m i).length = m + 1 := List.length_ofFn

theorem levelWord_injective (m : ℕ) : Function.Injective (levelWord m) := fun _ _ h =>
  (levelEquiv m).injective (Subtype.ext (List.ofFn_injective h))

theorem levelWord_ne_replicate (m : ℕ) (i : Fin (levelSize m)) :
    levelWord m i ≠ List.replicate (m + 1) true := fun h => (levelEquiv m i).property
  (List.ofFn_injective (h.trans (List.ofFn_const (m + 1) true).symm))

/-- **The cell at a position of the `xorMajority` input**: the position `(i, j)` is the cell
`delimit (levelWord m i) ++ levelWord m j`. -/
noncomputable def cellWord (m : ℕ) (c : Fin (levelSize m * levelSize m)) : List Bool :=
  delimit (levelWord m (finProdFinEquiv.symm c).1) ++ levelWord m (finProdFinEquiv.symm c).2

theorem cellWord_pair (m : ℕ) (i j : Fin (levelSize m)) :
    cellWord m (finProdFinEquiv (i, j)) = delimit (levelWord m i) ++ levelWord m j := by
  simp [cellWord]

theorem cellWord_injective (m : ℕ) : Function.Injective (cellWord m) := fun c d h => by
  obtain ⟨hu, hv⟩ := delimit_append_inj_iff.mp h
  have h1 := levelWord_injective m hu
  have h2 := levelWord_injective m hv
  exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)

theorem length_cellWord (m : ℕ) (c : Fin (levelSize m * levelSize m)) :
    (cellWord m c).length = 3 * (m + 1) + 1 := by
  enc_len [cellWord, length_levelWord]

open Classical in
/-- **The tally language of an oracle**: the levels `m` at which the xor of the majorities of the
blocks of cells in `A` is true. -/
noncomputable def xorMajorityLanguage (A : Set (List Bool)) : Set ℕ :=
  {m | xorMajority (levelSize m) (levelSize m) (fun c => decide (cellWord m c ∈ A)) = true}

/-- **Counting through the words of a level.** The number of words of a level with a property is the
number of words of `m + 1` bits, not all `true`, with that property. -/
theorem card_filter_levelWord (m : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    #{i : Fin (levelSize m) | P (levelWord m i)} =
      #{v : Fin (m + 1) → Bool | v ≠ (fun _ => true) ∧ P (List.ofFn v)} := by
  classical
  refine Finset.card_bij (fun i _ => (levelEquiv m i).val) (fun i hi => ?_)
    (fun i _ j _ h => (levelEquiv m).injective (Subtype.ext h)) fun v hv => ?_
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨(levelEquiv m i).property, hi⟩
  · simp only [mem_filter, mem_univ, true_and] at hv
    exact ⟨(levelEquiv m).symm ⟨v, hv.1⟩, by simpa [levelWord] using hv.2, by simp⟩

open Classical in
/-- **The majority of a block, in terms of the oracle.** -/
theorem majority_block_eq_true_iff (A : Set (List Bool)) (m : ℕ) (i : Fin (levelSize m)) :
    majority (levelSize m) (block (fun c => decide (cellWord m c ∈ A)) i) = true ↔
      2 ^ m ≤ #{j : Fin (levelSize m) | delimit (levelWord m i) ++ levelWord m j ∈ A} := by
  classical
  rw [majority_eq_true_iff]
  have hK : (levelSize m + 1) / 2 = 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    change (2 * (2 ^ m - 1) + 1 + 1) / 2 = 2 ^ m
    omega
  rw [hK]
  simp only [weight, block_apply, cellWord_pair, decide_eq_true_eq]

open Classical in
/-- **The tally language, by counting.** A level is in the language of `A` when an odd number of
the blocks have at least `2 ^ m` of their cells in `A`. -/
theorem mem_xorMajorityLanguage_iff (A : Set (List Bool)) (m : ℕ) :
    m ∈ xorMajorityLanguage A ↔
      Odd #{i : Fin (levelSize m) |
        2 ^ m ≤ #{j : Fin (levelSize m) | delimit (levelWord m i) ++ levelWord m j ∈ A}} := by
  classical
  simp only [xorMajorityLanguage, Set.mem_ofPred_eq, xorMajority, parity, parityOn,
    decide_eq_true_eq, Nat.odd_iff]
  simp only [majority_block_eq_true_iff]

end Cslib.Complexity
