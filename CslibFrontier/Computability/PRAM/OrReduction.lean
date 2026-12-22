/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Specification
public import CslibFrontier.Computability.PRAM.Block
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# In-place OR reduction on a power-of-two block

## Main results

`orReduce_spec` identifies the first word after reducing `2 ^ e` flags under
either write rule. The supplied program needs one processor per pair in the
first stage. Its `Program.run` counters are bounded by `8 * e` steps and
`7 * (2 ^ e - 1) + e` work. Each pair needs three registers, so the peak is at most
`M + 3 * (2 ^ e / 2)` live words. A singleton executes no instructions, even with zero
processors or a root address too large for a word.
-/

public section

namespace Cslib.PRAM

variable {P M w e : ℕ}

private def lower (b : Block (2 ^ (e + 1)) M) : Block (2 ^ e) M :=
  ⟨b.base, (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ e)) _).trans
    b.bounds⟩

private def upper (b : Block (2 ^ (e + 1)) M) : Block (2 ^ e) M :=
  ⟨b.base + 2 ^ e, by simpa [pow_succ, Nat.mul_two, Nat.add_assoc] using b.bounds⟩

private def combine (b : Block (2 ^ (e + 1)) M) (i : Fin (2 ^ e)) : Expr :=
  .bin .or (.readAt ((lower b).cell i)) (.readAt ((upper b).cell i))

/-- Corresponding entries of the two halves are combined in the lower half.
Each subsequent stage halves the active prefix. If a stage has more pairs than
processors, it combines only the first `P` pairs. -/
def orReduce : (e : ℕ) → Block (2 ^ e) M → Program P
  | 0, _ => .skip
  | e + 1, b =>
    .seq (.stage ((lower b).write (combine b))) (orReduce e (lower b))

private theorem halves (b : Block (2 ^ (e + 1)) M) (i : Fin (2 ^ e)) :
    (lower b).cell i ∈ Set.range b.cell ∧ (upper b).cell i ∈ Set.range b.cell := by
  rw [b.mem_range_cell, b.mem_range_cell]
  simp only [Block.cell, lower, upper, pow_succ]
  omega

private theorem exists_half (b : Block (2 ^ (e + 1)) M) (p : Fin M → Prop) :
    (∃ i, p ((lower b).cell i) ∨ p ((upper b).cell i)) ↔ ∃ i, p (b.cell i) := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · obtain ⟨j, eq⟩ := (halves b i).1
      exact ⟨j, eq.symm ▸ hi⟩
    · obtain ⟨j, eq⟩ := (halves b i).2
      exact ⟨j, eq.symm ▸ hi⟩
  · rintro ⟨i, hi⟩
    by_cases lt : i.val < 2 ^ e
    · exact ⟨⟨i.val, lt⟩, Or.inl hi⟩
    · have bound : i.val < 2 ^ e * 2 := i.isLt.trans_eq (pow_succ _ _)
      let j : Fin (2 ^ e) := ⟨i.val - 2 ^ e, by omega⟩
      have eq : (upper b).cell j = b.cell i := by
        apply Fin.ext
        simp only [upper, Block.cell, j]
        omega
      exact ⟨j, Or.inr (eq.symm ▸ hi)⟩

private theorem boolean_or_spec {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a ||| b) ≤ 1 ∧ ((a ||| b) = 1 ↔ a = 1 ∨ b = 1) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

private theorem combine_eval (b : Block (2 ^ (e + 1)) M) (memory : Memory M w)
    (width : b.base + 2 ^ (e + 1) ≤ 2 ^ w) (i : Fin (2 ^ e)) :
    Evaluates memory (combine b i)
      ((memory ((lower b).cell i)).val ||| (memory ((upper b).cell i)).val) 5 2 := by
  have read (a : Fin M) (ha : a ∈ Set.range b.cell) :
      Evaluates memory (.readAt a) (memory a).val 2 1 :=
    Evaluates.readAt memory a (((b.mem_range_cell a).mp ha).2.trans_le width)
  exact Evaluates.bin (op := .or) (read _ (halves b i).1) (read _ (halves b i).2)
    (Nat.or_lt_two_pow (memory _).property (memory _).property)

/-- The first word is the OR of the original flags. The program changes no
cell outside the block. Only a nontrivial reduction accesses the block. -/
theorem orReduce_spec (b : Block (2 ^ e) M) (memory : Memory M w)
    (lanes : 2 ^ e / 2 ≤ P) (width : 0 < e → b.base + 2 ^ e ≤ 2 ^ w)
    (bits : ∀ i, (memory (b.cell i)).val ≤ 1) (rule : WriteRule) :
    let root := b.cell ⟨0, Nat.two_pow_pos e⟩
    (orReduce e b : Program P).FramedSpec rule memory (Set.range b.cell)
      ⟨8 * e, 7 * (2 ^ e - 1) + e, M + 3 * (2 ^ e / 2)⟩
      (fun m => (m root).val ≤ 1 ∧ ((m root).val = 1 ↔ ∃ i, (memory (b.cell i)).val = 1)) := by
  dsimp only
  induction e generalizing memory with
  | zero =>
    refine ⟨_, Program.run_skip rule memory, Modifies.refl _ _,
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩, bits _, ?_⟩
    refine ⟨fun h => ⟨_, h⟩, ?_⟩
    rintro ⟨i, h⟩
    rw [Fin.fin_one_eq_zero i] at h
    exact h
  | succ e ih =>
    specialize width (Nat.succ_pos _)
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)] at lanes
    have bound : (lower b).base + 2 ^ e ≤ b.base + 2 ^ (e + 1) := by
      simp only [lower, pow_succ]
      omega
    have sub := Block.cells_subset_of_bounds (small := lower b) (large := b) le_rfl bound
    have lo := bound.trans width
    have first := (lower b).write_spec lanes (fun i => ((lower b).cell_bounds i).2.trans_le lo)
      (combine_eval b memory width) rule
    have bit (a : Fin M) (ha : a ∈ Set.range b.cell) : (memory a).val ≤ 1 := by
      obtain ⟨j, rfl⟩ := ha
      exact bits j
    have pair (i : Fin (2 ^ e)) :=
      boolean_or_spec (bit _ (halves b i).1) (bit _ (halves b i).2)
    let root := b.cell ⟨0, Nat.two_pow_pos _⟩
    have composed := first.seqWithin Set.Subset.rfl (q := orReduce e (lower b))
        (post := fun m => (m root).val ≤ 1 ∧
          ((m root).val = 1 ↔ ∃ i, (memory (b.cell i)).val = 1)) fun {mid} installed => by
      have rest := ih (lower b) mid ((Nat.div_le_self _ 2).trans lanes) (fun _ => lo)
        (fun i => by rw [installed]; exact (pair i).1)
      refine rest.map (fun {_} result => ⟨result.1, result.2.trans ?_⟩)
      rw [← exists_half b (fun a => (memory a).val = 1)]
      exact exists_congr fun i => by rw [installed]; exact (pair i).2
    refine composed.mono sub ?_ (fun {_} h => h)
    have : 0 < 2 ^ e := Nat.two_pow_pos _
    simp [Usage.le_iff, pow_succ]
    omega

end Cslib.PRAM
