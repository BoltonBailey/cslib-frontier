/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.NextBit
public import CslibFrontier.Probability.Extractor.Trevisan.Design
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.PMFSwap

/-!
# The Nisan–Wigderson generator and its reconstruction

An `(ℓ, n, a)`-design with `m` blocks is a family of `m` subsets of `Fin ℓ`, each with `n` elements,
any two of which share at most `a` elements. Given such a design and a Boolean function `f` on `n`
bits, the Nisan–Wigderson generator stretches a seed `z` of `ℓ` bits to the `m` bits
`f (z|S₀) … f (z|Sₘ₋₁)`, where `z|S` lists the bits of `z` in `S` in increasing order of position
[NisanWigderson1994], [Arora and Barak, Chapter 20][AroraBarak09].

Its analysis is a reconstruction. Suppose that a test accepts generated outputs with probability
at least `ε` more than uniform ones. By the next-bit theorem
(`Cslib.Crypto.PRG.Generator.exists_half_add_div_le_predictionExperiment`), the predictor built
from the test guesses some bit `i` from the bits before it with probability at least
`1 / 2 + ε / m`. This probability is an average over seeds, and a seed consists of the input
`x = z|Sᵢ` of bit `i` together with the bits outside `Sᵢ`, so for some choice of the bits outside
`Sᵢ` the predictor still guesses `f x` from the earlier bits with probability at least
`1 / 2 + ε / m`. Once the bits outside `Sᵢ` are fixed, each earlier bit `j < i` depends on `x`
only through the at most `a` positions of `Sᵢ ∩ Sⱼ`, so as a function of `x` it is given by a
table of at most `2 ^ a` values of `f`. For a deterministic test, fixing the random choices of the
predictor as well yields a function that agrees with `f` on at least a `1 / 2 + ε / m` fraction
of the inputs and is computed by the test from `i` functions of at most `a` input bits each. A
lower bound on the size of circuits approximating `f` thus becomes a lower bound on the size of
circuits distinguishing the generator; this file is the finite core of that argument, without a
model of computation.

Designs with good parameters exist (`Cslib.Crypto.PRG.NisanWigderson.Design.nonempty_four_mul_sq`).

## Main definitions

* `Cslib.Crypto.PRG.NisanWigderson.Design`: an `(ℓ, n, a)`-design with `m` blocks (re-exported from
  `CslibFrontier.Probability.Extractor.Trevisan.Design`).
* `Cslib.Crypto.PRG.NisanWigderson.Design.restrict`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.extend`: reading a block of a string, and overwriting it
  (re-exported from `CslibFrontier.Probability.Extractor.Trevisan.Design`).
* `Cslib.Crypto.PRG.NisanWigderson.Design.overlap`: the positions of one block lying in another
  (re-exported from `CslibFrontier.Probability.Extractor.Trevisan.Design`).
* `Cslib.Crypto.PRG.NisanWigderson.generator`: the Nisan–Wigderson generator.
* `Cslib.Crypto.PRG.NisanWigderson.hardwiredExperiment`: the prediction experiment for bit `i`
  with the seed bits outside the `i`-th block fixed.

## Main results

* `Cslib.Crypto.PRG.NisanWigderson.predictionExperiment_generator`: the prediction experiment is
  the average of the hardwired experiments, so
  `Cslib.Crypto.PRG.NisanWigderson.exists_predictionExperiment_le_hardwiredExperiment` some
  hardwiring does at least as well.
* `Cslib.Crypto.PRG.NisanWigderson.dependsOn_generator_extend`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.card_overlap_le`: with the bits outside block `i`
  fixed, output bit `j ≠ i` depends on at most `a` bits of the input of bit `i`.
* `Cslib.Crypto.PRG.NisanWigderson.exists_half_add_div_le_hardwiredExperiment`: the
  reconstruction for randomized tests, in the language of the next-bit test.
* `Cslib.Crypto.PRG.NisanWigderson.exists_half_add_div_le_card_nextBitGuess_eq`,
  `Cslib.Crypto.PRG.NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq`: the
  reconstruction for deterministic tests, as a statement about functions: `f` agrees on a
  `1 / 2 + ε / m` fraction of inputs with a function computed by the test from `i` functions of
  at most `a` input bits each.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 20
-/

@[expose] public section

namespace Cslib.Crypto.PRG.NisanWigderson

open Cslib.Probability.PMF Finset
open scoped ENNReal

variable {ℓ n a m : ℕ}

/-- The Nisan–Wigderson generator of a design `D` and a function `f` on `n` bits
[Arora and Barak, Chapter 20][AroraBarak09]: bit `i` of the output on a seed `z` is `f` applied to
the bits of `z` in the `i`-th block. -/
def generator (D : Design ℓ n a m) (f : (Fin n → Bool) → Bool) :
    Generator (Fin ℓ → Bool) (Fin m → Bool) :=
  ⟨fun z i => f (D.restrict i z)⟩

@[simp]
theorem generator_apply (D : Design ℓ n a m) (f : (Fin n → Bool) → Bool) (z : Fin ℓ → Bool)
    (i : Fin m) : generator D f z i = f (D.restrict i z) :=
  rfl

/-- With the bits outside the `i`-th block fixed to those of `w`, output bit `j` of the
generator depends on the bits `x` in the `i`-th block only through the positions in
`D.overlap i j`. For `j ≠ i` there are at most `a` of them (`Design.card_overlap_le`). -/
theorem dependsOn_generator_extend (D : Design ℓ n a m) (f : (Fin n → Bool) → Bool) (i j : Fin m)
    (w : Fin ℓ → Bool) :
    DependsOn (fun x => generator D f (D.extend i x w) j) (D.overlap i j) := fun _ _ h =>
  congrArg f (D.dependsOn_restrict_extend i j w h)

/-- The prediction experiment for bit `i` of the generator with the seed bits outside the `i`-th
block fixed to those of `w`: the input `x` of bit `i` is uniform, the predictor receives the
first `i` bits of the output on the seed `D.extend i x w`, and the experiment outputs `true`
exactly when the predictor's guess is `f x`. -/
noncomputable def hardwiredExperiment (D : Design ℓ n a m) (f : (Fin n → Bool) → Bool)
    (i : Fin m) (w : Fin ℓ → Bool) (predictor : Adversary (Fin i → Bool)) : PMF Bool := do
  let x ← uniformOfFintype (Fin n → Bool)
  (predictor (Fin.take i i.isLt.le (generator D f (D.extend i x w)))).map fun g =>
    decide (g = f x)

/-- The prediction experiment for bit `i` of the generator is the average, over a uniform `w`,
of the experiments with the seed bits outside the `i`-th block fixed to those of `w`. -/
theorem predictionExperiment_generator (D : Design ℓ n a m) (f : (Fin n → Bool) → Bool)
    (i : Fin m) (predictor : Adversary (Fin i → Bool)) :
    (generator D f).predictionExperiment i predictor =
      (do
        let w ← uniformOfFintype (Fin ℓ → Bool)
        hardwiredExperiment D f i w predictor) := by
  simp only [Generator.predictionExperiment_eq_bind, Generator.outputDist, monad_bind_eq_bind,
    PMF.bind_map]
  rw [D.uniformOfFintype_bind_eq i]
  simp [hardwiredExperiment, monad_bind_eq_bind]

/-- **Hardwiring.** Some choice of the seed bits outside the `i`-th block keeps the probability
that a predictor guesses bit `i` of the generator correctly. -/
theorem exists_predictionExperiment_le_hardwiredExperiment (D : Design ℓ n a m)
    (f : (Fin n → Bool) → Bool) (i : Fin m) (predictor : Adversary (Fin i → Bool)) :
    ∃ w, (generator D f).predictionExperiment i predictor true ≤
      hardwiredExperiment D f i w predictor true := by
  obtain ⟨w, -, hw⟩ := exists_bind_apply_le (uniformOfFintype (Fin ℓ → Bool))
    (fun w => hardwiredExperiment D f i w predictor) true
  exact ⟨w, (predictionExperiment_generator D f i predictor) ▸ hw⟩

/-- **The Nisan–Wigderson reconstruction** [Arora and Barak, Chapter 20][AroraBarak09]. If `0 < m`
and a test accepts outputs of the generator with probability at least `ε` more than uniform strings,
then for some position `i` and some choice `w` of the seed bits outside the `i`-th block, the
predictor built from the test guesses `f x` from the first `i` bits of the output on
`D.extend i x w` with probability at least `1 / 2 + ε / m`, for a uniform `x`. By
`dependsOn_generator_extend` and `Design.card_overlap_le`, each of these `i` bits depends on at most
`a` bits of `x`. -/
theorem exists_half_add_div_le_hardwiredExperiment (D : Design ℓ n a m)
    (f : (Fin n → Bool) → Bool) (adversary : Adversary (Fin m → Bool)) (hm : 0 < m) {ε : ℝ}
    (hε : ε ≤ ((generator D f).realExperiment adversary true).toReal -
      (Generator.idealExperiment adversary true).toReal) :
    ∃ i w, 1 / 2 + ε / m ≤
      (hardwiredExperiment D f i w (nextBitPredictor adversary i) true).toReal :=
  let ⟨i, hi⟩ := (generator D f).exists_half_add_div_le_predictionExperiment adversary hm hε
  let ⟨w, hw⟩ :=
    exists_predictionExperiment_le_hardwiredExperiment D f i (nextBitPredictor adversary i)
  ⟨i, w, hi.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hw)⟩

/-- The hardwired experiment against the predictor built from a deterministic test, with the
random choices of the predictor drawn first. -/
theorem hardwiredExperiment_nextBitPredictor_pure (D : Design ℓ n a m)
    (f : (Fin n → Bool) → Bool) (test : (Fin m → Bool) → Bool) (i : Fin m) (w : Fin ℓ → Bool) :
    hardwiredExperiment D f i w (nextBitPredictor (fun y => PMF.pure (test y)) i) =
      (do
        let r ← uniformOfFintype Bool
        let u ← uniformOfFintype (Fin m → Bool)
        (uniformOfFintype (Fin n → Bool)).map fun x => decide
          (nextBitGuess test i r u (Fin.take i i.isLt.le (generator D f (D.extend i x w))) =
            f x)) := by
  simp only [hardwiredExperiment, nextBitPredictor_pure, monad_bind_eq_bind, ← PMF.bind_pure_comp,
    PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  pmf_swap

/-- **The Nisan–Wigderson reconstruction for deterministic tests**, with explicit hardwiring. If
`0 < m` and a deterministic test accepts outputs of the generator with probability at least `ε`
more than uniform strings, then for some position `i`, seed `w`, bit `r` and string `u`, the
guess `nextBitGuess test i r u` on the first `i` bits of the output on `D.extend i x w` equals
`f x` for at least a `1 / 2 + ε / m` fraction of the inputs `x`. -/
theorem exists_half_add_div_le_card_nextBitGuess_eq (D : Design ℓ n a m)
    (f : (Fin n → Bool) → Bool) (test : (Fin m → Bool) → Bool) (hm : 0 < m) {ε : ℝ}
    (hε : ε ≤ ((generator D f).realExperiment (fun y => PMF.pure (test y)) true).toReal -
      (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal) :
    ∃ (i : Fin m) (w : Fin ℓ → Bool) (r : Bool) (u : Fin m → Bool), 1 / 2 + ε / m ≤
      (#{x | nextBitGuess test i r u (Fin.take i i.isLt.le (generator D f (D.extend i x w))) =
        f x} : ℝ) / 2 ^ n := by
  obtain ⟨i, w, h⟩ := exists_half_add_div_le_hardwiredExperiment D f _ hm hε
  rw [hardwiredExperiment_nextBitPredictor_pure] at h
  obtain ⟨r, -, hr⟩ := exists_bind_apply_le (uniformOfFintype Bool) _ true
  obtain ⟨u, -, hu⟩ := exists_bind_apply_le (uniformOfFintype (Fin m → Bool)) _ true
  refine ⟨i, w, r, u,
    h.trans ((ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hr.trans hu)).trans_eq ?_)⟩
  rw [toReal_uniformOfFintype_map_apply_true, dens_eq_card_div_card]
  simp

/-- **The Nisan–Wigderson reconstruction for deterministic tests**, as a statement about
functions. If `0 < m` and a deterministic test accepts outputs of the generator with probability
at least `ε` more than uniform strings, then for some position `i` there are a bit `r`, a string
`u`, and `i` functions `bit j` on `n` bits, each depending only on a set `s j` of at most `a`
positions, such that `nextBitGuess test i r u (fun j => bit j x) = f x` for at least a
`1 / 2 + ε / m` fraction of the inputs `x`. -/
theorem exists_dependsOn_half_add_div_le_card_nextBitGuess_eq (D : Design ℓ n a m)
    (f : (Fin n → Bool) → Bool) (test : (Fin m → Bool) → Bool) (hm : 0 < m) {ε : ℝ}
    (hε : ε ≤ ((generator D f).realExperiment (fun y => PMF.pure (test y)) true).toReal -
      (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal) :
    ∃ (i : Fin m) (s : Fin i → Finset (Fin n)) (bit : Fin i → (Fin n → Bool) → Bool) (r : Bool)
      (u : Fin m → Bool), (∀ j, #(s j) ≤ a) ∧ (∀ j, DependsOn (bit j) (s j)) ∧
      1 / 2 + ε / m ≤ (#{x | nextBitGuess test i r u (fun j => bit j x) = f x} : ℝ) / 2 ^ n :=
  let ⟨i, w, r, u, h⟩ := exists_half_add_div_le_card_nextBitGuess_eq D f test hm hε
  ⟨i, fun j => D.overlap i (Fin.castLE i.isLt.le j),
    fun j x => generator D f (D.extend i x w) (Fin.castLE i.isLt.le j), r, u,
    fun j => D.card_overlap_le (Fin.ne_of_gt j.isLt), fun _ => dependsOn_generator_extend D f _ _ w,
    h⟩

end Cslib.Crypto.PRG.NisanWigderson
