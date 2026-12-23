/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Probability.SaksZhou.NisanCore
public import Cslib.Crypto.Primitives.PRG.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import CslibFrontier.Crypto.Primitives.PRG.Deterministic

/-!
# Nisan's generator for read-once branching programs

Nisan's generator [Nisan1992] stretches a seed consisting of a block `x : X` and `k` seeds
`h₁, …, h_k` of a pairwise independent family `h i : X → X` into `2 ^ k` blocks
(`Cslib.Crypto.PRG.Nisan.blocks`, defined in and re-exported from
`CslibFrontier.Probability.SaksZhou.NisanCore`):

`G₀(x) = x`, `G_{k+1}(x; h₁, …, h_{k+1}) = G_k(x; h₂, …, h_{k+1}) ++ G_k(h₁ x; h₂, …, h_{k+1})`.

So block `b = (b₁ … b_k)` in binary is `h_k^{b_k} (⋯ (h₂^{b₂} (h₁^{b₁} x)))`, the first seed
choosing the most significant bit and acting first. The recursion peels off the first hash seed;
presentations that peel off the last one, `G_k(x; h₁, …, h_k) = G_{k-1}(x; h₁, …, h_{k-1}) ++
G_{k-1}(h_k x; h₁, …, h_{k-1})`, define the same generator on the reversed tuple of hash seeds
`(h_k, …, h₁)`, which is uniform exactly when `(h₁, …, h_k)` is. For every read-once branching
program of width `w` and length `2 ^ k` over the alphabet `X`, its acceptance probabilities on the
output of the generator, for a uniform seed, and on uniform words differ by at most
`(2 ^ k - 1) w / (2 √|X|)` (`Cslib.Crypto.PRG.Nisan.abs_dens_eval_blocks_sub_le`), and the same
holds for every time-dependent transition function `δ` with `w` states, run as the indexed fold
`List.foldlIdx δ` (`Cslib.Crypto.PRG.Nisan.abs_dens_foldlIdx_blocks_sub_le`).
As a generator (`Cslib.Crypto.PRG.Nisan.generator`), it is secure against the tests computed by
read-once branching programs of width `w` (`Cslib.Crypto.PRG.IsReadOnceTest`) with that error
(`Cslib.Crypto.PRG.Nisan.secure_generator`). With `X` the bit strings of length `n` and the
Toeplitz hash family, seeds of `O(n k)` bits fool programs on `2 ^ k n` bits
(`CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits`): for width `w`, length `R` and error `ε` this is
the seed length `O(log (w R / ε) log R)` of Nisan's theorem [Arora and Barak, Section 16.7.4,
Theorem 16.48, printed p. 313 (PDF p. 329)][AroraBarak07], [Vadhan, Section 8.2.1][Vadhan2012];
in this parametrized form it is the seed length of [Hatami and Hoza, Theorem 3.8][HatamiHoza2024]
(locator not verified), which the remark after that theorem attributes to Nisan as well.

## Main definitions

* `Cslib.Crypto.PRG.Nisan.blocks`: the `2 ^ k` blocks of Nisan's generator (re-exported from
  `CslibFrontier.Probability.SaksZhou.NisanCore`).
* `Cslib.Crypto.PRG.Nisan.generator`: Nisan's generator, as a generator.
* `Cslib.Crypto.PRG.IsReadOnceTest`: the tests computed by read-once branching programs of
  width `w`.

## Main results

* `Cslib.Crypto.PRG.Nisan.blocks_apply_eq_foldl`: one block of the generator, from the binary
  digits of its index (re-exported from `CslibFrontier.Probability.SaksZhou.NisanCore`).
* `Cslib.Crypto.PRG.Nisan.abs_dens_foldlIdx_blocks_sub_le`: Nisan's generator fools time-dependent
  transition functions with `w` states (re-exported from
  `CslibFrontier.Probability.SaksZhou.NisanCore`).
* `Cslib.Crypto.PRG.Nisan.dens_hashSeeds_far_le`: for most hash seeds, the generated blocks fool
  the transition function from every start state, in `ℓ¹` (re-exported from
  `CslibFrontier.Probability.SaksZhou.NisanCore`).
* `Cslib.Crypto.PRG.Nisan.abs_dens_eval_blocks_sub_le`: Nisan's generator fools read-once branching
  programs of width `w`.
* `Cslib.Crypto.PRG.Nisan.secure_generator`: it is secure against read-once branching programs.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07],
  Section 16.7.4, Theorem 16.48 (printed pp. 313-317, PDF pp. 329-333; statement on printed
  p. 313 / PDF p. 329)
* [P. Hatami, W. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Section 8.2.1
-/

@[expose] public section

namespace Cslib.Crypto.PRG

open Cslib.BranchingPrograms

/-- The tests on words of length `L` over `X` computed by read-once branching programs of width
`w`, that is with the states `Fin w`. As admissible adversaries of
`Cslib.Crypto.PRG.Generator.Secure`, they express security against computations of length `L` with
`log w` bits of memory reading their input once, in order. -/
def IsReadOnceTest {L : ℕ} {X : Type*} (w : ℕ) (adversary : Adversary (Fin L → X)) : Prop :=
  ∃ P : ReadOnceProgram L (Fin w) X, adversary = fun x => PMF.pure (P.eval x)

namespace Nisan

open Cslib.Probability Finset
open scoped NNReal

variable {ι X S : Type*}

/-! ### The generator -/

/-- Nisan's generator with the hash family `h` and `k` hash seeds: the seed is a block and `k` hash
seeds, the output is `2 ^ k` blocks. -/
def generator (h : ι → X → X) (k : ℕ) : Generator (X × (Fin k → ι)) (Fin (2 ^ k) → X) :=
  ⟨fun z => blocks h k z.1 z.2⟩

@[simp] theorem generator_apply (h : ι → X → X) (k : ℕ) (z : X × (Fin k → ι)) :
    generator h k z = blocks h k z.1 z.2 :=
  rfl

/-! ### Fooling read-once branching programs -/

/-- **Nisan's generator fools read-once branching programs** [Nisan1992]: for a pairwise independent
family `h i : X → X` and every read-once branching program `P` of length `2 ^ k` over `X` with
states `S`, the probability that `P` accepts the output of Nisan's generator on a uniform seed
differs from the probability that it accepts a uniform word by at most
`(2 ^ k - 1) |S| / (2 √|X|)`. -/
theorem abs_dens_eval_blocks_sub_le [Fintype ι] [Fintype X] [DecidableEq X] [Fintype S]
    {h : ι → X → X} (hh : IsPairwiseIndependentHash h) (k : ℕ) (P : ReadOnceProgram (2 ^ k) S X) :
    |(dens {z : X × (Fin k → ι) | P.eval (blocks h k z.1 z.2) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      (2 ^ k - 1) * Fintype.card S / (2 * √(Fintype.card X)) := by
  simp only [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
  exact abs_dens_foldlIdx_blocks_sub_le hh P.stepAt P.start P.accept k

/-- **Nisan's generator is secure against read-once branching programs** [Nisan1992]: for a
pairwise independent family `h i : X → X`, no read-once branching program of width `w` and length
`2 ^ k` distinguishes the output of Nisan's generator with `k` hash seeds from a uniform word with
advantage more than `(2 ^ k - 1) w / (2 √|X|)`. -/
theorem secure_generator [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X] [DecidableEq X]
    {h : ι → X → X} (hh : IsPairwiseIndependentHash h) (k w : ℕ) :
    (generator h k).Secure (IsReadOnceTest w)
      ((2 ^ k - 1) * w / (2 * NNReal.sqrt (Fintype.card X))) := by
  rintro _ ⟨P, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have hk : (1 : ℝ≥0) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h := abs_dens_eval_blocks_sub_le hh k P
  rw [Fintype.card_fin] at h
  simp only [generator_apply, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hk, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_natCast, Real.coe_sqrt]
  exact h

end Nisan

end Cslib.Crypto.PRG
