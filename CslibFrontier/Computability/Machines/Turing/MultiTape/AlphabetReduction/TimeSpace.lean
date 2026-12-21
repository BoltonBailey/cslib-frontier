/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Alphabet reduction: time and space

A function computed by a machine with `k` work tapes over a finite alphabet `Γ`, whose input and
output are binary (embedded in `Γ` by `ι : Bool ↪ Γ`), is computed by a machine with `k` work
tapes over `Bool` whose work tapes hold only the blank and `true`, within `3 * w` times the time
and `2 * w + 1` times the space, for `w = ⌈log₂ (|Γ| + 1)⌉`. The machine is
`Turing.MultiTapeTM.alphabetReduce` with Reischuk's block code
`Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero`.

## The model

The machines are those of `Turing.MultiTapeTM`, with the conventions of this library:

* **Tapes.** A read-only input tape holds the input between two blank end cells; its head starts
  on the first input symbol and moves both ways, stopping at the end cells. There are `k` work
  tapes, infinite in both directions and initially blank, each with one head starting at cell
  `0`. A write-only output tape receives at most one symbol per step.
* **Alphabet.** One alphabet `Γ` serves all tapes. A work-tape cell holds a symbol of `Γ` or the
  blank `none`, which is not in `Γ`; there is no start symbol.
* **Halting.** A machine halts by a transition to no state; a halted configuration stays fixed.
* **Time and space** (`Turing.MultiTapeTM.ComputesInTimeAndSpace`). Computing `y` from `x` within
  time `t` and space `s` means halting with output `y` within `t` steps, with no computation path
  visiting more than `s` work-tape cells: the cells each head occupies, its start cell included,
  summed over the tapes. The bounds are per input, not per input length.
* **What is computed.** A function, through encodings of its inputs and outputs as binary
  strings; a language is the case of its characteristic function.

## Comparison with the sources

The theorem here is proved for the model above only. It is not registered as any of the results
below: no correspondence between their machine models and this one is proved, and the
comparison is tracked in #4711.

**[Reischuk, Theorem 1.4.10][Reischuk1999]** (*Alphabet-Reduktion*): every language in
`DTimeSpace_k(T, S)` is accepted by an `O(T)`-time- and `O(S)`-space-bounded `k`-tape DTM that uses
only a two-element alphabet such as `{β, 1}` in its storage. For comparison, against his
definitions:

* **Tape shape.** A `k`-tape TM has as storage `k` linear tapes with one head each (Section
  1.1.2, p. 11). A linear work tape has the natural numbers or the integers as its cells, and is
  then infinite in one direction or in both (p. 9). Our work tapes are the two-way case. The
  simulator uses cells to the left of each block, including negative cells at the first block, so
  a one-way tape would need the blocks shifted; that variant is not proved here.
* **Input tape.** Nothing in Section 1.4 says whether the machines of Theorem 1.4.10 have a
  separate input tape. His general rule (Section 1.1.2) is that machines with several linear
  tapes have none: the first tape holds the input and another the output, so his `k` tapes would
  include the input tape. Our machines have a separate read-only input tape and a write-only
  output tape besides the `k` work tapes. How his tape count relates to ours is therefore not
  determined by his text, and no correspondence is claimed.
* **Storage alphabet.** His proof writes each symbol, the blank included, as `log |Σ|` bits with
  the blank `β` for `0`. That is `Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero`,
  and the theorem states that the work tapes hold only the blank and `true`.
* **Time.** A `T`-time-bounded machine computes for at most `T(|X|)` steps on every input `X`
  (Definition 1.4.2), as our time bound does, with `t` a function of the input.
* **Space.** His space counts the storage cells a head enters (Definition 1.1.2, pp. 7–8), as
  ours does, except that a cell entered and never left, with its blank unchanged, is not counted;
  ours counts every cell a head occupies, its start cell included. On the same computation the
  two differ by at most one cell per tape, so a machine using space `S` in his measure uses at
  most `S + k` here, and the simulator then uses at most `(2 * w + 1) * (S + k)` in either
  measure. For fixed `k` this is `O(S)` when `S ≥ 1`. His convention lets a computation use no
  storage at all; here every start cell counts, so space `0` is possible only with no work
  tapes.
* **Input alphabet.** His `Σ_E` is arbitrary. Here one alphabet serves all tapes, so the
  simulator, over `Bool`, reads binary input, embedded in `Γ` by `ι`.
* **Acceptance.** His theorem is about languages; ours computes functions.
* **Constants.** In the model above the bounds are `3 * w * T` and `(2 * w + 1) * S`, which is
  `(2 * w + 1) * (S + k)` in his space measure on the same computation, with
  `w = ⌈log₂ (|Γ| + 1)⌉`, where `|Γ| + 1` is the size of his `Σ`, which includes the blank.

**[Arora and Barak, Claim 1.8][AroraBarak07]**: for `f : {0, 1}* → {0, 1}` and time-constructible
`T`, a function computed in time `T(n)` by a machine over `Γ` is computed in time
`4 ⌈log |Γ|⌉ T(n)` by one over `{0, 1, □, ▷}`. Their machines have `k` tapes infinite in one
direction with the start symbol `▷` in the first cell, a head moving left from it staying in
place; the first tape is the read-only input tape and the last is the output tape, which is
read-write. Their `Γ` contains `□` and `▷`. The result here is the same reduction in the model
above, not in theirs, and no conversion between the two models is proved, so their claim is
covered only in part:

* our tapes are infinite in both directions, so there is no start symbol;
* their `k` counts the input and output tapes, ours only the work tapes, the output tape being
  separate and write-only;
* neither time-constructibility of `T` nor a Boolean range of `f` is needed;
* for comparison only: their alphabet for a machine over our `Γ` is `Γ ∪ {□, ▷}`, so our
  `3 ⌈log₂ (|Γ| + 1)⌉ T` is numerically within their `4 ⌈log |Γ ∪ {□, ▷}|⌉ T`, and our storage
  uses two values, not four. This does not convert one machine model into the other.

**The Isabelle/HOL entry [Multitape Alphabet Reduction][SalamonWehar2026]** proves the reduction
for nondeterministic machines on `k` tapes (the input included) that are infinite in one direction
with a left-end marker, over `{□, ▷, 0, 1}`. It processes one tape at a time, so a step takes
`k (5w + 2) + 2` steps for `w = ⌈log₂ |Γ|⌉`, within `(6k + 1) w`. Here all heads move together, so
a step takes `3w` steps for any number of tapes.

## Main results

* `Turing.MultiTapeTM.ComputesInTimeAndSpace.alphabetReduce`: a computation of the original
  machine within time `t` and space `s` gives one of the simulator within `3 * w * t` and
  `(2 * w + 1) * s`.
* `Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet`: a function computed by
  a machine with `k` work tapes over a finite alphabet `Γ`, with finitely many states, is computed
  by a machine with `k` work tapes over `Bool`, with finitely many states, whose work tapes hold
  only the blank and `true`, within `3 ⌈log₂ (|Γ| + 1)⌉` times the time and
  `2 ⌈log₂ (|Γ| + 1)⌉ + 1` times the space.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.of_finite_alphabet`: the same, as computability.

## References

* [K. R. Reischuk, *Komplexitätstheorie (Band I: Grundlagen)*][Reischuk1999]
* [A. Z. Salamon, M. Wehar, *Multitape Alphabet Reduction*, Archive of Formal
  Proofs][SalamonWehar2026]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07]
-/

public section

namespace Turing.MultiTapeTM

open AlphabetReduction

variable {k w : ℕ} [NeZero w] {Γ Q : Type*} {tm : MultiTapeTM k Γ Q} {ι : Bool ↪ Γ}
  {b : BlockCode Γ w} {x : List Bool}

omit [NeZero w] in
private lemma filterMap_partialInv_map (y : List Bool) :
    (y.map ι).filterMap (Function.partialInv ι) = y := by
  simp [List.filterMap_map, Function.partialInv_left ι.injective]

/-- **Alphabet reduction, computations.** A computation of `tm` from `x.map ι` to `y.map ι` within
time `t` and space `s` is a computation of the simulator from `x` to `y` within time `3 * w * t`
and space `(2 * w + 1) * s`. -/
theorem ComputesInTimeAndSpace.alphabetReduce {y : List Bool} {t s : ℕ}
    (h : tm.ComputesInTimeAndSpace (x.map ι) (y.map ι) t s) :
    (tm.alphabetReduce ι b).ComputesInTimeAndSpace x y (3 * w * t) ((2 * w + 1) * s) := by
  obtain ⟨hhalt, hout⟩ := ComputesInTimeAndSpace.runFrom_of_le h le_rfl
  obtain ⟨hhalt', hout'⟩ := alphabetReduce_runFrom (b := b) hhalt
  rw [hout, filterMap_partialInv_map] at hout'
  have hspace := h.2.2
  refine computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨(MultiTapeNTM.ComputationPath.ofDeterministic _ x (3 * w * t)).toRunPath, rfl, hhalt',
      hout', le_rfl, ?_⟩
  -- each simulator head stays within `w` cells of a block of a cell visited by `tm`
  set P := MultiTapeNTM.ComputationPath.ofDeterministic tm (x.map ι) t
  calc _ ≤ ∑ i, ((MultiTapeNTM.RunPath.visitedByTapeHead P.toRunPath i).biUnion
          fun p => Finset.Icc (w * p - w) (w * p + w)).card :=
        MultiTapeNTM.RunPath.space_le_sum_card _ fun c' ⟨m, hm⟩ i => by
          rw [← hm, runPath_apply_eq_runFrom]
          obtain ⟨v, hv, hmem⟩ := workTapePos_runFrom_mem (tm := tm) (b := b) t
            (Nat.lt_succ_iff.mp m.isLt) i
          exact Finset.mem_biUnion.mpr ⟨_, (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mpr
            ⟨_, ⟨⟨v, Nat.lt_succ_of_le hv⟩, rfl⟩, rfl⟩, hmem⟩
    _ ≤ ∑ i, (2 * w + 1) * P.spaceUsedByTape i := Finset.sum_le_sum fun i _ => by
        refine Finset.card_biUnion_le.trans_eq
          ((Finset.sum_const_nat (m := 2 * w + 1) fun p _ => ?_).trans (Nat.mul_comm _ _))
        rw [Int.card_Icc]
        omega
    _ = (2 * w + 1) * P.space := (Finset.mul_sum ..).symm
    _ ≤ (2 * w + 1) * s := Nat.mul_le_mul_left _ (hspace P)

/-- **Alphabet reduction** in the native model. A function computed within
time `t` and space `s` by a machine with `k` work tapes and finitely many states over a finite
alphabet `Γ`, on inputs and outputs embedded by `ι : Bool ↪ Γ`, is computed by a machine with `k`
work tapes over `Bool` and finitely many states within time `3 * ⌈log₂ (|Γ| + 1)⌉ * t` and space
`(2 * ⌈log₂ (|Γ| + 1)⌉ + 1) * s`, whose work tapes hold only the blank and `true`. Compare
[Reischuk, Theorem 1.4.10][Reischuk1999]; this is not registered as that theorem, since no
correspondence between his machine model and this one is proved (#4711). The module docstring
gives the comparison. -/
theorem exists_computesFunInTimeAndSpace_of_finite_alphabet {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {Γ Q : Type} [Fintype Γ] [Finite Q]
    (ι : Bool ↪ Γ) (tm : MultiTapeTM k Γ Q) {t s : α → ℕ}
    (h : ∀ a, tm.ComputesInTimeAndSpace ((encIn a).map ι) ((encOut (f a)).map ι) (t a) (s a)) :
    ∃ (State : Type) (_ : Finite State) (tm' : MultiTapeTM k Bool State),
      tm'.ComputesFunInTimeAndSpace encIn encOut f
        (fun a => 3 * Nat.clog 2 (Fintype.card Γ + 1) * t a)
        (fun a => (2 * Nat.clog 2 (Fintype.card Γ + 1) + 1) * s a) ∧
      ∀ x t' i z, (tm'.runFrom (tm'.initCfg x) t').workTapes i z ≠ some false := by
  have hpos : 0 < Nat.clog 2 (Fintype.card Γ + 1) := by
    refine Nat.clog_pos one_lt_two ?_
    have := Fintype.card_le_of_embedding ι
    simp only [Fintype.card_bool] at this
    omega
  have : NeZero (Nat.clog 2 (Fintype.card Γ + 1)) := ⟨hpos.ne'⟩
  have hb :=
    AlphabetReduction.BlockCode.blankZero_twoValued (Γ := Γ) _ (Nat.le_pow_clog one_lt_two _)
  exact ⟨_, inferInstance, tm.alphabetReduce ι (AlphabetReduction.BlockCode.blankZero _ _),
    fun a => (h a).alphabetReduce, alphabetReduce_workTapes_ne hb⟩

/-- **Alphabet reduction**, as computability: the machine of
`Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet`, without its number of
work tapes. -/
theorem ComputableInTimeAndSpace.of_finite_alphabet {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {Γ Q : Type} [Fintype Γ] [Finite Q]
    (ι : Bool ↪ Γ) (tm : MultiTapeTM k Γ Q) {t s : α → ℕ}
    (h : ∀ a, tm.ComputesInTimeAndSpace ((encIn a).map ι) ((encOut (f a)).map ι) (t a) (s a)) :
    ComputableInTimeAndSpace f encIn encOut (fun a => 3 * Nat.clog 2 (Fintype.card Γ + 1) * t a)
      fun a => (2 * Nat.clog 2 (Fintype.card Γ + 1) + 1) * s a :=
  let ⟨State, hState, tm', h', _⟩ := exists_computesFunInTimeAndSpace_of_finite_alphabet ι tm h
  ⟨k, State, hState, tm', h'⟩

end Turing.MultiTapeTM
