/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness

/-!
# Nečiporuk length lower bounds for finite-monoid programs

This module gives an original finite-monoid specialization of the subfunction-counting technique of
[Nechiporuk1966] and [Jukna, Section 15.1][Jukna2012] for `Cslib.BranchingPrograms.MonoidProgram`
over finite monoids [BarringtonTherien1988] (including Barrington's width-5 permutation programs
over `Equiv.Perm (Fin 5)` [Barrington1989]). General deterministic `BranchingProgram` Nečiporuk
bounds live in `CslibFrontier.Computability.BranchingProgram.Nechiporuk`.

Fixing all inputs outside a variable block `B : Finset ι` collapses the `ℓ_B + 1` maximal
contiguous runs of instructions querying outside `B` into a single tuple in `M ^ (ℓ_B + 1)`, so
the number of distinct subfunctions of `f` on `B` is at most `|M| ^ (ℓ_B + 1)`
(`card_subfunctions_le_pow_monoidProgram`). Combining this across the `m` disjoint `2 t`-bit
blocks of `Circuits.Boolean.elementDistinctness m (t + t)` (`m ≤ 2 ^ t`) yields the sharp power
inequality `2 ^ (m * (m - 1) * t) ≤ |M| ^ (P.toList.length + m)`
(`two_pow_le_card_pow_monoidProgram_elementDistinctness`) and its linear-in-length form
`m * (m - 1) * t ≤ ⌈log₂ |M|⌉ * (P.toList.length + m)`
(`mul_le_length_monoidProgram_elementDistinctness`), an `Ω(n² / log n)` length lower bound for
fixed finite monoids.

## Main results

* `Cslib.BranchingPrograms.card_subfunctions_le_pow_monoidProgram`: at most `|M| ^ (ℓ_B + 1)`
  subfunctions on a block `B` queried by `ℓ_B` instructions of a program over a finite monoid `M`.
* `Cslib.BranchingPrograms.two_pow_le_card_pow_monoidProgram_elementDistinctness`: sharp power
  bound `2 ^ (m * (m - 1) * t) ≤ |M| ^ (P.toList.length + m)` on `elementDistinctness`.
* `Cslib.BranchingPrograms.mul_le_length_monoidProgram_elementDistinctness`: linear-in-length
  `Ω(n² / log n)` bound `m * (m - 1) * t ≤ ⌈log₂ |M|⌉ * (P.toList.length + m)` on
  `elementDistinctness`.

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of
  NC¹*][BarringtonTherien1988]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Section 15.1][Jukna2012]
* [E. I. Nechiporuk, *On a Boolean function*][Nechiporuk1966]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Cslib.Circuits.Boolean

private def outsideSegs {ι M : Type*} [DecidableEq ι] [Monoid M] (B : Finset ι) (z : ι → Bool) :
    List (Instruction ι Bool M) → M × List M
  | [] => (1, [])
  | I :: l =>
    let p := outsideSegs B z l
    if I.var ∈ B then (1, p.1 :: p.2) else (I.eval z * p.1, p.2)

private theorem length_outsideSegs {ι M : Type*} [DecidableEq ι] [Monoid M] (B : Finset ι)
    (z : ι → Bool) (l : List (Instruction ι Bool M)) :
    (outsideSegs B z l).2.length = l.countP fun I => decide (I.var ∈ B) := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    by_cases hI : I.var ∈ B <;> simp [outsideSegs, hI, ih]

private def evalWithSegs {ι M : Type*} [DecidableEq ι] [Monoid M] (B : Finset ι) (x : ι → Bool) :
    List (Instruction ι Bool M) → M × List M → M
  | [], (m₀, _) => m₀
  | I :: l, (m₀, ms) =>
    if I.var ∈ B then
      match ms with
      | [] => m₀ * I.eval x
      | m₁ :: ms' => m₀ * I.eval x * evalWithSegs B x l (m₁, ms')
    else
      evalWithSegs B x l (m₀, ms)

private theorem evalWithSegs_mul_left {ι M : Type*} [DecidableEq ι] [Monoid M] (B : Finset ι)
    (x : ι → Bool) (l : List (Instruction ι Bool M)) (g m₀ : M) (ms : List M) :
    evalWithSegs B x l (g * m₀, ms) = g * evalWithSegs B x l (m₀, ms) := by
  induction l generalizing m₀ ms with
  | nil => rfl
  | cons I l ih =>
    simp only [evalWithSegs]
    split_ifs with hI
    · cases ms with
      | nil => exact mul_assoc g m₀ (I.eval x)
      | cons m₁ ms' => dsimp only; rw [mul_assoc g m₀ (I.eval x), mul_assoc g]
    · exact ih m₀ ms

private theorem evalWithSegs_outsideSegs {ι M : Type*} [DecidableEq ι] [Monoid M] (B : Finset ι)
    (x z : ι → Bool) (l : List (Instruction ι Bool M)) :
    evalWithSegs B x l (outsideSegs B z l) = (l.map (·.eval (B.piecewise x z))).prod := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    by_cases hI : I.var ∈ B <;>
      simp [outsideSegs, evalWithSegs, hI, ih, evalWithSegs_mul_left, Instruction.eval,
        Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem]

/-- Original finite-monoid specialization of the Nečiporuk subfunction counting step
([Nechiporuk1966], [Jukna, Section 15.1][Jukna2012]): if `P : MonoidProgram ι Bool M`
decides `f` over a finite monoid `M`, then on any variable block `B` queried by `ℓ_B` instructions
of `P`, `#(BitString.subfunctions f B) ≤ |M| ^ (ℓ_B + 1)`. -/
theorem card_subfunctions_le_pow_monoidProgram {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Monoid M] [Fintype M] (P : MonoidProgram ι Bool M) {S : Set M} {f : (ι → Bool) → Bool}
    (hP : P.Decides S f) (B : Finset ι) :
    #(BitString.subfunctions f B) ≤
      Fintype.card M ^ ((P.toList.countP fun I => decide (I.var ∈ B)) + 1) := by
  classical
  let ℓ := P.toList.countP fun I => decide (I.var ∈ B)
  let tup : (ι → Bool) → (Fin (ℓ + 1) → M) := fun z i =>
    let p := outsideSegs B z P.toList
    Fin.cases p.1 (fun j => p.2[j.val]'(j.isLt.trans_eq (length_outsideSegs B z P.toList).symm)) i
  let decode : (Fin (ℓ + 1) → M) → ((ι → Bool) → Bool) := fun t x =>
    decide (evalWithSegs B x P.toList (t 0, List.ofFn fun j : Fin ℓ => t j.succ) ∈ S)
  have hdecode (z : ι → Bool) : decode (tup z) = fun x => f (B.piecewise x z) := by
    funext x
    have hsegs :
        (tup z 0, List.ofFn fun j : Fin ℓ => tup z j.succ) = outsideSegs B z P.toList :=
      Prod.ext rfl (List.ext_getElem (by rw [List.length_ofFn, length_outsideSegs])
        fun j _ _ => by simp only [List.getElem_ofFn, tup, Fin.cases_succ])
    simp only [decode, hsegs, evalWithSegs_outsideSegs, ← MonoidProgram.eval_eq_prod]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hP]
  calc #(BitString.subfunctions f B)
      ≤ #(univ.image decode) := card_le_card fun g hg => by
          obtain ⟨z, rfl⟩ := BitString.mem_subfunctions.1 hg
          exact mem_image.2 ⟨tup z, mem_univ _, hdecode z⟩
    _ ≤ #(univ : Finset (Fin (ℓ + 1) → M)) := card_image_le
    _ = Fintype.card M ^ (ℓ + 1) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]

private theorem sum_countP_disjoint {α ι : Type*} [DecidableEq α] (l : List α) (s : Finset ι)
    {Y : ι → Finset α} (hY : (s : Set ι).PairwiseDisjoint Y) :
    ∑ i ∈ s, l.countP (fun a => decide (a ∈ Y i)) ≤ l.length := by
  induction l with
  | nil => simp only [List.countP_nil, sum_const_zero, List.length_nil, le_rfl]
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons, sum_add_distrib]
    have hhit : (∑ i ∈ s, if decide (a ∈ Y i) then 1 else 0) ≤ 1 := by
      rw [← card_filter]
      refine card_le_one.2 fun i hi j hj => ?_
      by_contra hij
      exact Finset.disjoint_left.1 (hY (mem_filter.1 hi).1 (mem_filter.1 hj).1 hij)
        (of_decide_eq_true (mem_filter.1 hi).2) (of_decide_eq_true (mem_filter.1 hj).2)
    exact Nat.add_le_add ih hhit

/-- Sharp power-form unconditional length lower bound for finite-monoid programs deciding
`elementDistinctness m (t + t)`: for `m ≤ 2 ^ t` and any finite monoid `M`,
`2 ^ (m * (m - 1) * t) ≤ Fintype.card M ^ (P.toList.length + m)` (avoiding `Nat.clog 2` rounding
loss on `|M|`). -/
theorem two_pow_le_card_pow_monoidProgram_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    {M : Type*} [Monoid M] [Fintype M] (P : MonoidProgram (Fin (m * (t + t))) Bool M)
    {S : Set M} (hP : P.Decides S (elementDistinctness m (t + t))) :
    2 ^ (m * (m - 1) * t) ≤ Fintype.card M ^ (P.toList.length + m) := by
  let ℓ : Fin m → ℕ := fun j => P.toList.countP fun I => decide (I.var ∈ blockBits (t + t) j)
  have hblk (j : Fin m) : 2 ^ (t * (m - 1)) ≤ Fintype.card M ^ (ℓ j + 1) :=
    (two_pow_le_card_subfunctions_elementDistinctness hm j).trans
      (card_subfunctions_le_pow_monoidProgram P hP (blockBits (t + t) j))
  have hsum_len : ∑ j : Fin m, ℓ j ≤ P.toList.length := by
    have h := sum_countP_disjoint (P.toList.map Instruction.var) univ
      (pairwiseDisjoint_blockBits (t + t))
    rw [List.length_map] at h
    simpa only [ℓ, List.countP_map, Function.comp_def] using h
  calc 2 ^ (m * (m - 1) * t)
      = ∏ _j : Fin m, 2 ^ (t * (m - 1)) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
        congr 1; ring
    _ ≤ ∏ j : Fin m, Fintype.card M ^ (ℓ j + 1) := prod_le_prod fun j _ => hblk j
    _ = Fintype.card M ^ (∑ j : Fin m, (ℓ j + 1)) := prod_pow_eq_pow_sum ..
    _ ≤ Fintype.card M ^ (P.toList.length + m) :=
        Nat.pow_le_pow_right Fintype.card_pos (by
          simpa [sum_add_distrib, Nat.add_comm] using Nat.add_le_add_right hsum_len m)

/-- Linear-in-length `Ω(n² / log n)` finite-monoid / Barrington length lower bound on
`elementDistinctness`: for `m ≤ 2 ^ t` and any finite monoid `M`,
`m * (m - 1) * t ≤ Nat.clog 2 (Fintype.card M) * (P.toList.length + m)`.
At `t = ⌈log₂ m⌉` (`n = 2 m ⌈log₂ m⌉`) and `M = Equiv.Perm (Fin 5)` (`⌈log₂ 120⌉ = 7`), this gives
length `≥ m * (m - 1) * ⌈log₂ m⌉ / 7 - m = Ω(n² / log₂ n)`. -/
theorem mul_le_length_monoidProgram_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    {M : Type*} [Monoid M] [Fintype M] (P : MonoidProgram (Fin (m * (t + t))) Bool M)
    {S : Set M} (hP : P.Decides S (elementDistinctness m (t + t))) :
    m * (m - 1) * t ≤ Nat.clog 2 (Fintype.card M) * (P.toList.length + m) :=
  (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    (two_pow_le_card_pow_monoidProgram_elementDistinctness hm P hP).trans <|
      (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _).trans_eq (pow_mul 2 _ _).symm

end Cslib.BranchingPrograms
