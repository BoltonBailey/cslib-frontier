/-
Copyright (c) 2026 Samuel Schlesinger, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.SplitHop
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential
import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
import CslibFrontier.Crypto.Primitives.PRG.NonlinearGenerators
import Cslib.Crypto.Primitives.PRG.Asymptotic
import Cslib.Probability.PMF
import Mathlib.Tactic.NormNum

/-!
# Pseudorandom Generator Tests (CTR-DRBG, LFSRs, LCGs, combination and filter generators)

Consolidated executable and algebraic tests for CTR-DRBG, LFSRs, LCGs, and combination and filter
generators.

The LFSR as a linear recurrence: [StinsonPaterson2019], Example 2.8 (pp. 36–37), the register of
`z (i + 4) = z i + z (i + 1)` over `𝔽₂` started from `(1, 0, 0, 0)`, puts out `100010011010111`
and first returns to its start after `15 = 2 ^ 4 − 1` clocks, so the bound of
`Cslib.Crypto.PRG.LFSR.periodic_bit` is reached; and without its hypothesis on the oldest tap,
`periodic_bit` fails.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.CtrDrbg

open Cslib.CtrDrbg

/-- The counter `V ↦ V + i + 1` on `Fin 8`. -/
def toyCounter : Counter (Fin 8) where
  next v i := v + Fin.castLE (by omega) i + 1
  injective := by decide

/-- A toy cipher: `x` under the key `(k₁, k₂)` is `x + k₁ + 2 k₂`. -/
def toyE (K : Fin 8 × Fin 8) (x : Fin 8) : Fin 8 := x + K.1 + 2 * K.2

/-- Under the zero key the cipher is the identity, so one request from `V = 3` outputs `V+1 = 4`
and moves to the key `(V+2, V+3) = (5, 6)` and the counter block `V+4 = 7`. -/
example : step toyCounter toyE ⟨(0, 0), 3⟩ = (4, ⟨(5, 6), 7⟩) := rfl

/-- Two requests: the second runs under the key `(5, 6)`, where the cipher adds `1`. -/
example :
    let r := run toyCounter toyE 2 ⟨(0, 0), 3⟩
    r.state 0 = ⟨(0, 0), 3⟩ ∧ r.state 1 = ⟨(5, 6), 7⟩ ∧ r.state 2 = ⟨(2, 3), 4⟩ ∧
      r.out 0 = 4 ∧ r.out 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The view keeps every counter block and earlier output, and the observation. -/
example :
    let v := (run toyCounter toyE 2 ⟨(0, 0), 3⟩).view true
    v.counters = ![3, 7, 4] ∧ v.outputs = ![4, 1] ∧ v.obs = true :=
  ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl, rfl⟩

end CslibFrontierTests.CtrDrbg

end

section

namespace CslibFrontierTests.Crypto.LFSR

open Cslib Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability Turing.MultiTapeTM
open Cslib.BitString (listDot)

/-- The tap positions `{4, 3, 2, 0}` of Figure 3.10 as a mask on positions `0, …, 7`. -/
def figureTaps : List Bool := [true, false, true, true, true, false, false, false]

/-- The register `1 0 0 1 0 1 1 0` of Figure 3.10, read from position `0`. -/
def figureSeed : List Bool := [false, true, true, false, true, false, false, true]

/-- The output `0110100100010100` printed in Figure 3.10. -/
def figureOutput : List Bool :=
  [false, true, true, false, true, false, false, true,
   false, false, false, true, false, true, false, false]

/-- The model reproduces the output printed in Figure 3.10. -/
example : LFSR.output figureTaps 16 figureSeed = figureOutput := by decide

/-- One clock cycle of the register of Figure 3.10: the feedback bit `b₄ ⊕ b₃ ⊕ b₂ ⊕ b₀ = 0`
enters at position `7`. -/
example : LFSR.step figureTaps figureSeed =
    [true, true, false, true, false, false, true, false] := by decide

/-- Bits `4, …, 11` of the output determine bits `4, …, 15`: the headline applied to the
figure. -/
example : figureOutput.drop 4 = LFSR.output figureTaps 12 ((figureOutput.drop 4).take 8) :=
  LFSR.drop_output_eq_output_take_drop figureTaps 4 16 figureSeed

/-- The recurrence on the figure: bit `12` is the feedback bit of bits `4, …, 11`. -/
example : figureOutput.getD 12 false = listDot figureTaps ((figureOutput.drop 4).take 8) :=
  LFSR.getD_output_add figureTaps (t := 4) (ℓ := 16) (state := figureSeed) (by decide)

/-- Started in the all-zero state, the register outputs only zeros (p. 75). The statements about
prediction hold for this seed too. -/
example : LFSR.output figureTaps 16 (List.replicate 8 false) = List.replicate 16 false := by
  decide

/-- Mask bits beyond the register length are ignored. -/
example : LFSR.output [true, true, true] 5 [true, false] =
    LFSR.output [true, true] 5 [true, false] := by
  decide

/-- A register without taps shifts in zeros. -/
example : LFSR.output [] 5 [true, true] = [true, true, false, false, false] := by decide

/-- The predictor wins Attack Game 3.2 at position `12` of the 16 output bits of the 8-bit
register of Figure 3.10. -/
example : (LFSR.generator figureTaps 8 16).predictionExperiment 12
    (LFSR.predictor figureTaps 8 12) = PMF.pure true :=
  LFSR.predictionExperiment_predictor figureTaps 12 (by decide)

/-- No test class that admits the test built from the predictor makes that register secure with
error below `1 / 2`. -/
example {Admissible : Adversary (BitString 16) → Prop}
    (h : Admissible (predictionTest 12 (LFSR.predictor figureTaps 8 12))) :
    ¬ (LFSR.generator figureTaps 8 16).Secure Admissible (1 / 3) := by
  intro hsecure
  have hadv : (LFSR.generator figureTaps 8 16).advantage
      (predictionTest 12 (LFSR.predictor figureTaps 8 12)) = 1 / 2 :=
    LFSR.advantage_predictionTest_predictor figureTaps 12 (by decide)
  have hle := hsecure _ h
  rw [hadv] at hle
  norm_num at hle

/-- Definition 3.3: no predictor class that admits the predictor makes the register of
Figure 3.10 unpredictable with error `1 / 3`. -/
example {Admissible : (i : Fin 16) → Adversary (Fin i → Bool) → Prop}
    (h : Admissible 12 (LFSR.predictor figureTaps 8 12)) :
    ¬ (LFSR.generator figureTaps 8 16).Unpredictable Admissible (1 / 3) := by
  intro hunpred
  have hadv : (LFSR.generator figureTaps 8 16).predictionAdvantage 12
      (LFSR.predictor figureTaps 8 12) = 1 / 2 :=
    LFSR.predictionAdvantage_predictor figureTaps 12 (by decide)
  have hle := hunpred 12 _ h
  rw [hadv] at hle
  norm_num at hle

/-- `h` of `getD_output_length` and of `getD_output_add` is needed: there is no output bit at
position `ℓ`. -/
example : (LFSR.output [true] 1 [true]).getD 1 false ≠ listDot [true] [true] := by decide

/-- `hk` of `take_output` is needed: beyond the seed the output continues with feedback bits. -/
example : (LFSR.output [true] 2 [true]).take 2 ≠ [true].take 2 := by decide

/-- `h` of `take_drop_output` is needed: a window that runs past the output is shorter than the
state. -/
example : ((LFSR.output [true] 1 [true, false]).drop 0).take 2 ≠
    (LFSR.step [true])^[0] [true, false] := by
  decide

/-- `hi` of `predictionExperiment_predictor` is needed: at position `0 < n` the predictor of a
one-bit register is wrong on the seed `1`. -/
example : (LFSR.generator [true] 1 2).predictionExperiment 0 (LFSR.predictor [true] 1 0) ≠
    PMF.pure true := by
  intro h
  have hmem : false ∈
      ((LFSR.generator [true] 1 2).predictionExperiment 0 (LFSR.predictor [true] 1 0)).support := by
    rw [Generator.predictionExperiment_eq_bind, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff]
    refine ⟨LFSR.generator [true] 1 2 ![true], ?_, ?_⟩
    · rw [Generator.outputDist, PMF.mem_support_map_iff]
      exact ⟨![true], by simp, rfl⟩
    · rw [LFSR.predictor, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff]
      decide
  rw [h, PMF.support_pure] at hmem
  exact Bool.false_ne_true hmem

/- ### The word generator -/

/-- The family with every position tapped and one extra output bit. -/
def allTaps (n : ℕ) : List Bool := List.replicate n true

/-- The masks of the family are computable in polynomial time. -/
theorem computableInPolyTime_allTaps : ComputableInPolyTime allTaps encUnary encBits := by
  unfold allTaps
  fun_prop

/-- The family is a polynomial-time generator. -/
theorem computableInPolyTime_wordGenerator_allTaps :
    ComputableInPolyTime (LFSR.wordGenerator allTaps (· + 1)) encBits encBits :=
  LFSR.computableInPolyTime_wordGenerator computableInPolyTime_allTaps (by fun_prop)

/-- Re-running it is one uniform polynomial-time program. -/
example : IsPPT encBool (LFSR.rerunDistinguisher allTaps (· + 1)) :=
  LFSR.isPPT_rerunDistinguisher computableInPolyTime_wordGenerator_allTaps

/-- The program accepts a generated word: bit `2` of `1 0 1` is the feedback bit `1 ⊕ 0`. -/
example : ProbComp.eval (LFSR.rerunDistinguisher allTaps (· + 1) 2
    (List.ofFn ![true, false, true])) = PMF.pure true :=
  (LFSR.eval_rerunDistinguisher_ofFn allTaps (ℓ := (· + 1)) (n := 2) (by decide)
    ![true, false, true]).trans
    (by simp [predictionTest, LFSR.predictor, allTaps, listDot, Fin.init])

/-- The program rejects the same word with bit `2` flipped. -/
example : ProbComp.eval (LFSR.rerunDistinguisher allTaps (· + 1) 2
    (List.ofFn ![true, false, false])) = PMF.pure false :=
  (LFSR.eval_rerunDistinguisher_ofFn allTaps (ℓ := (· + 1)) (n := 2) (by decide)
    ![true, false, false]).trans
    (by simp [predictionTest, LFSR.predictor, allTaps, listDot, Fin.init])

/-- The tests built from the predictor are admissible for the family. -/
example : IsPPTBitStringTest (length := (· + 1)) fun n =>
    predictionTest ⟨n, n.lt_succ_self⟩ (LFSR.predictor (allTaps n) n n) :=
  LFSR.isPPTBitStringTest_predictionTest_predictor computableInPolyTime_wordGenerator_allTaps
    fun n => n.lt_succ_self

/-- The family meets every condition of `PseudorandomGenerator` except security: it is computable
in polynomial time, has exact output length and stretches, and its finite family is not secure
against uniformly realizable tests. -/
example :
    ComputableInPolyTime (LFSR.wordGenerator allTaps (· + 1)) encBits encBits ∧
    (∀ word, (LFSR.wordGenerator allTaps (· + 1) word).length = word.length + 1) ∧
    (∀ n, n < n + 1) ∧
    ¬ (wordFamily (LFSR.wordGenerator allTaps (· + 1)) (· + 1)).Secure IsPPTBitStringTest :=
  ⟨computableInPolyTime_wordGenerator_allTaps, LFSR.length_wordGenerator allTaps (· + 1),
    fun n => n.lt_succ_self, fun h => LFSR.not_pseudorandomGenerator allTaps (· + 1)
      ⟨computableInPolyTime_wordGenerator_allTaps, LFSR.length_wordGenerator allTaps (· + 1),
        fun n => n.lt_succ_self, h⟩⟩

/-- The headline for that family, and for every other. -/
example : ¬ PseudorandomGenerator (LFSR.wordGenerator allTaps (· + 1)) (· + 1) :=
  LFSR.not_pseudorandomGenerator _ _

/-- The fixed taps of Figure 3.10 at every seed length, with twice as many output bits and one
more. -/
example : ¬ ComputationallyIndistinguishable
    (generatorEnsemble (LFSR.wordGenerator (fun _ => figureTaps) (2 * · + 1)))
    (fun n => BitString.uniformList (2 * n + 1)) :=
  LFSR.not_computationallyIndistinguishable
    (LFSR.computableInPolyTime_wordGenerator (by fun_prop) (by fun_prop)) (fun n => by omega)

/-- The stretch hypothesis is needed: with `ℓ n = n` the register outputs its seed, which is
uniform. -/
example (taps : ℕ → List Bool) : ComputationallyIndistinguishable
    (generatorEnsemble (LFSR.wordGenerator taps fun n => n))
    (fun n => BitString.uniformList n) := by
  have h : LFSR.wordGenerator taps (fun n => n) = id :=
    funext fun seed => LFSR.output_length _ seed
  have hgen : generatorEnsemble (LFSR.wordGenerator taps fun n => n) =
      fun n => BitString.uniformList n := by
    funext n
    rw [generatorEnsemble, h, PMF.map_id]
  rw [hgen]
  exact .refl _

end CslibFrontierTests.Crypto.LFSR

end

section

namespace CslibFrontierTests.Crypto.NonlinearGenerators

open Cslib.Crypto.PRG.NonlinearGenerators

/-- Stinson and Paterson's majority function (§4.8.1, p. 124) on all eight inputs. -/
example : majority 0 ![0, 0] = 0 ∧ majority 0 ![0, 1] = 0 ∧ majority 0 ![1, 0] = 0 ∧
    majority 0 ![1, 1] = 1 ∧ majority 1 ![0, 0] = 0 ∧ majority 1 ![0, 1] = 1 ∧
    majority 1 ![1, 0] = 1 ∧ majority 1 ![1, 1] = 1 := by
  decide

/-- The agreement count, computed directly, over two positions with the register's output
`a = (0, 1)`: summed over the `4^2` values of the other inputs, the true guess agrees `24` times,
`4^2 · 3N/4`, and a guess wrong in one place `16` times, `4^2 (N/4 + A/2)` with `A = 1`. -/
example : (∑ x : Fin 2 → Fin 2 → ZMod 2,
      (Finset.univ.filter fun i => majority (![0, 1] i) (x i) = ![0, 1] i).card) = 24 ∧
    (∑ x : Fin 2 → Fin 2 → ZMod 2,
      (Finset.univ.filter fun i => majority (![0, 1] i) (x i) = ![1, 1] i).card) = 16 := by
  decide

/-- The unknowns of linearization for `m = 4` cells and degree `2`: `4 + 6 = 10` monomials, as in
Stinson and Paterson's example (§4.8.2, p. 129). -/
example : Fintype.card (Monomials 4 2) = 10 := by
  rw [card_monomials]
  decide

/-- The same count by enumerating the subsets of four cells directly. -/
example : Fintype.card (Monomials 4 2) = 10 := by
  decide

/-- `correlation_attack` on the register `zₙ₊₂ = zₙ + zₙ₊₁` over three outputs: a wrong guess of the
initial contents never reaches the largest possible expected agreement, `4^3 · 3 · 3`. -/
example : 4 * ∑ x : Fin 3 → Fin 2 → ZMod 2,
      (Finset.univ.filter fun i : Fin 3 =>
        majority ((⟨2, ![1, 1]⟩ : LinearRecurrence (ZMod 2)).mkSol ![0, 1] i) (x i) =
          (⟨2, ![1, 1]⟩ : LinearRecurrence (ZMod 2)).mkSol ![1, 1] i).card ≠ 4 ^ 3 * (3 * 3) :=
  fun h => absurd ((correlation_attack _ _ _ (by decide)).1 h) (by decide)

end CslibFrontierTests.Crypto.NonlinearGenerators

namespace CslibFrontierTests.Crypto.LinearCongruential

open Cslib.Crypto.PRG Cslib.Crypto.PRG.LinearCongruential Turing.MultiTapeTM
open scoped NNReal

/-- A small generator with multiplier coprime to the modulus: `q = 16`, `a = 5`, `b = 3`,
`w = 4`. -/
def small : LinearCongruential := ⟨16, 5, 3, 4⟩

instance : NeZero small.q := ⟨by decide⟩
instance : NeZero java8.q := ⟨by decide⟩

/- ### Values -/

example : small.next 7 = 6 := by decide
example : small.prev 6 = 7 := by
  unfold prev BinaryGcd.modInv
  decide

example : ∀ s < 16, small.prev (small.next s) = s := fun _ hs => small.prev_next (by decide) hs

example : small.test 1 6 = true ∧ small.test 2 6 = false := by
  unfold test prev BinaryGcd.modInv
  decide

/-- Known output on state `25214903917` under `java8`: one iteration gives `205749139540596`,
whose top 26 bits are `49054417`. -/
example : java8.next 25214903917 = 205749139540596 ∧
    java8.next 25214903917 / java8.w = 49054417 := by decide

/- ### The advantage of the test -/

example : small.generator.advantage (fun y => PMF.pure (small.test y.1 y.2)) = 3 / 4 := by
  rw [advantage_generator_test small (by decide)]
  norm_num [small]

example : java8.generator.advantage (fun y => PMF.pure (java8.test y.1 y.2)) = 1 - 1 / 2 ^ 26 := by
  rw [advantage_generator_test java8 (by decide)]
  norm_num [java8]

/-- `G_lcg` is not secure against a class of tests that contains the test. -/
example (P : LinearCongruential) [NeZero P.q] (ha : P.a.Coprime P.q)
    {Admissible : Adversary (Fin ((P.q - 1) / P.w + 1) × Fin P.q) → Prop} {ε : ℝ≥0}
    (hA : Admissible fun y => PMF.pure (P.test y.1 y.2))
    (hε : (ε : ℝ) < 1 - 1 / (((P.q - 1) / P.w + 1 : ℕ) : ℝ)) :
    ¬ P.generator.Secure Admissible ε := fun h => by
  have := h _ hA
  rw [advantage_generator_test P ha] at this
  linarith

/-- Any family of linear congruential generators with `0 < w n < q n` and `a n` coprime to `q n`
is insecure against any adversary family class admitting the book's test. -/
example (P : ℕ → LinearCongruential) [∀ n, NeZero (P n).q] (ha : ∀ n, (P n).a.Coprime (P n).q)
    (hw : ∀ n, 0 < (P n).w) (hwq : ∀ n, (P n).w < (P n).q)
    {Admissible : (∀ n, Adversary (Fin (((P n).q - 1) / (P n).w + 1) × Fin (P n).q)) → Prop}
    (hA : Admissible fun n y => PMF.pure ((P n).test y.1 y.2)) :
    ¬ Family.Secure (fun n => (P n).generator) Admissible := by
  have hfun : (fun n => (P n).generator.rangeAdversary) =
      fun n y => PMF.pure ((P n).test y.1 y.2) :=
    funext fun n => funext fun y => congrArg PMF.pure ((P n).rangeTest_generator (ha n) y)
  refine Family.not_secure_of_two_mul_card_le _ (hfun ▸ hA)
    (Filter.Eventually.of_forall fun n => ?_)
  have := Nat.div_pos (Nat.le_sub_one_of_lt (hwq n)) (hw n)
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- The advantage is at least `1 / 2` when `0 < w < q`. -/
example (P : LinearCongruential) [NeZero P.q] (ha : P.a.Coprime P.q) (hw : 0 < P.w)
    (hwq : P.w < P.q) :
    1 / 2 ≤ P.generator.advantage (fun y => PMF.pure (P.test y.1 y.2)) := by
  rw [advantage_generator_test P ha]
  have h : 2 ≤ (P.q - 1) / P.w + 1 := by
    have := Nat.div_pos (Nat.le_sub_one_of_lt hwq) hw
    lia
  have h' : (2 : ℝ) ≤ (((P.q - 1) / P.w + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have : 1 / (((P.q - 1) / P.w + 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h'
  linarith

/-- The advantage is `0` when `w = 0` or `q ≤ w`: then `R` has one element. -/
example (P : LinearCongruential) [NeZero P.q] (ha : P.a.Coprime P.q) (h : P.w = 0 ∨ P.q ≤ P.w) :
    P.generator.advantage (fun y => PMF.pure (P.test y.1 y.2)) = 0 := by
  rw [advantage_generator_test P ha]
  have h' : (P.q - 1) / P.w = 0 := by
    rcases h with h | h
    · simp [h]
    · exact Nat.div_eq_of_lt (by have := NeZero.pos P.q; lia)
  simp [h']

/- ### Difference from the book: `w = q` -/

/-- `w = q`, which the book's "`w ≤ q`" allows: `R` has one element. -/
def flat : LinearCongruential := ⟨4, 1, 0, 4⟩

instance : NeZero flat.q := ⟨by decide⟩

/-- With `w = q` the test has advantage `0`. -/
example : flat.generator.advantage (fun y => PMF.pure (flat.test y.1 y.2)) = 0 := by
  rw [advantage_generator_test flat (by decide)]
  norm_num [flat]

/-- With `w = q` no test has any advantage: this `G_lcg` is a bijection, so it is not insecure. -/
example (A : Adversary (Fin ((flat.q - 1) / flat.w + 1) × Fin flat.q)) :
    flat.generator.advantage A = 0 := by
  have hb : Function.Bijective flat.generator := by decide
  have hu : flat.generator.outputDist = Cslib.Probability.PMF.uniformOfFintype _ :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hb)
  exact le_antisymm (flat.generator.secure_zero_of_outputDist_eq hu (fun _ => True) A trivial)
    (flat.generator.advantage_nonneg A)

/- ### Probe: `a` coprime to `q` -/

/-- `a = 2` is not coprime to `q = 4`. -/
def even : LinearCongruential := ⟨4, 2, 0, 1⟩

instance : NeZero even.q := ⟨by decide⟩

/-- Without coprimality no function recovers the state: the states `0` and `2` have the same
successor. -/
example : ¬ ∃ f : ℕ → ℕ, ∀ s < 4, f (even.next s) = s := fun ⟨f, h⟩ => by
  have h₀ := h 0 (by decide)
  have h₂ := h 2 (by decide)
  rw [show even.next 2 = even.next 0 by decide, h₀] at h₂
  exact absurd h₂ (by decide)

/-- Without coprimality the advantage formula itself fails: on `even`, `test` has advantage `0`
rather than `1 - 1 / |R| = 3 / 4`. -/
example : even.generator.advantage (fun y => PMF.pure (even.test y.1 y.2)) = 0 ∧
    even.generator.advantage (fun y => PMF.pure (even.test y.1 y.2)) ≠
      1 - 1 / (((even.q - 1) / even.w + 1 : ℕ) : ℝ) := by
  have hc₁ : (Finset.univ.filter fun s : Fin even.q =>
      true = even.test (even.generator s).1 (even.generator s).2).card = 1 := by
    unfold generator test prev BinaryGcd.modInv
    decide
  have hc₂ : (Finset.univ.filter fun y : Fin ((even.q - 1) / even.w + 1) × Fin even.q =>
      true = even.test y.1 y.2).card = 4 := by
    unfold test prev BinaryGcd.modInv
    decide
  have hreal :
      (even.generator.realExperiment (fun y => PMF.pure (even.test y.1 y.2)) true).toReal =
        1 / 4 := by
    simp only [Generator.realExperiment, Generator.outputDist, PMF.bind_map, Function.comp_def,
      PMF.bind_apply, PMF.pure_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, hc₁, one_nsmul,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num [even]
  have hideal :
      (Generator.idealExperiment
          (fun y : Fin ((even.q - 1) / even.w + 1) × Fin even.q =>
            PMF.pure (even.test y.1 y.2)) true).toReal = 1 / 4 := by
    simp only [Generator.idealExperiment, PMF.bind_apply, PMF.pure_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, hc₂,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num [even]
  have hadv : even.generator.advantage (fun y => PMF.pure (even.test y.1 y.2)) = 0 := by
    simp [Generator.advantage, hreal, hideal]
  refine ⟨hadv, ?_⟩
  rw [hadv]
  norm_num [even]

/- ### The search -/

/-- The search for a Java 8 seed tries `2 ^ 22 = 4194304` candidates, "about four million". -/
example : java8.w = 4194304 ∧ java8.q / java8.w = 2 ^ 26 := by decide

/-- On the small generator the search finds every seed. Here two outputs do not determine the seed
(`0` and `3` share them), so `seedSearch_eq` does not apply: its hypothesis is sufficient, not
necessary, and the third output is what separates the candidates. -/
example : ∀ s < 16, small.seedSearch (s / small.w) (small.next s / small.w)
    (small.next (small.next s) / small.w) = s := by decide

example : small.next 0 / small.w = small.next 3 / small.w ∧ (0 : ℕ) / small.w = 3 / small.w := by
  decide

/-- **Prediction** ([BonehShoup2023], p. 71): from the first three outputs of the Java 8 generator,
every later output. -/
example {s : ℕ} (hs : s < java8.q) (n : ℕ) :
    java8.next^[n] (java8.seedSearch (s / java8.w) (java8.next s / java8.w)
      (java8.next (java8.next s) / java8.w)) / java8.w = java8.next^[n] s / java8.w := by
  rw [seedSearch_java8 hs]

/- ### Probe: the hypotheses of `seedSearch_eq` -/

/-- A counter: `a = 1`, `b = 1`, with `q = 16` and `w = 4`. It meets every condition the book
puts on the parameters. -/
def counter : LinearCongruential := ⟨16, 1, 1, 4⟩

/-- The seeds `0` and `1` of the counter have the same first three outputs, and the search returns
`1` on the outputs of `0`: without `hshort` the search need not find the seed. -/
example : counter.seedSearch (0 / counter.w) (counter.next 0 / counter.w)
    (counter.next (counter.next 0) / counter.w) = 1 := by decide

/-- `hshort` fails for the counter at `d = d' = 1`. -/
example : ¬ ∀ d d' : ℤ, |d| < counter.w → |d'| < counter.w →
    (counter.q : ℤ) ∣ counter.a * d - d' → d = 0 := fun h => by
  have := h 1 1 (by decide) (by decide) (by decide)
  lia

/-- `w = 0`: `hshort` holds, and the search does not find the seed `1`. -/
def zeroDivisor : LinearCongruential := ⟨2, 1, 0, 0⟩

example : (∀ d d' : ℤ, |d| < zeroDivisor.w → |d'| < zeroDivisor.w →
    (zeroDivisor.q : ℤ) ∣ zeroDivisor.a * d - d' → d = 0) ∧
    zeroDivisor.seedSearch (1 / zeroDivisor.w) (zeroDivisor.next 1 / zeroDivisor.w)
      (zeroDivisor.next (zeroDivisor.next 1) / zeroDivisor.w) ≠ 1 := by
  refine ⟨fun d d' hd => ?_, by decide⟩
  have : |d| < 0 := hd
  exact absurd this (not_lt.mpr (abs_nonneg d))

/- ### Efficiency certificates at concrete encodings -/

/-- The test, on the parameters and a challenge `(r, s')`, all in binary. -/
example : ComputableInPolyTime (fun x : LinearCongruential × ℕ × ℕ => x.1.test x.2.1 x.2.2)
    (encProd encLinearCongruential (encProd encNat encNat)) encBool :=
  computableInPolyTime_test (by fun_prop) (by fun_prop) (by fun_prop)

/-- An input of the search: the divisor in unary, the other parameters and the three observed
outputs in binary. -/
structure SearchInput where
  /-- The divisor `w`, in unary: the search tries `w` candidates. -/
  w : ℕ
  /-- The modulus. -/
  q : ℕ
  /-- The multiplier. -/
  a : ℕ
  /-- The increment. -/
  b : ℕ
  /-- The first observed output. -/
  r₁ : ℕ
  /-- The second observed output. -/
  r₂ : ℕ
  /-- The third observed output. -/
  r₃ : ℕ

/-- The encoding of a search input: `w` in unary, then `q`, `a`, `b`, `r₁`, `r₂`, `r₃` in
binary. -/
private enc_structure encSearchInput : SearchInput where
  w : encUnary, q : encNat, a : encNat, b : encNat, r₁ : encNat, r₂ : encNat, r₃ : encNat

/-- The search runs in time polynomial in `w` and in the binary length of the rest. -/
example : ComputableInPolyTime
    (fun x : SearchInput => (⟨x.q, x.a, x.b, x.w⟩ : LinearCongruential).seedSearch x.r₁ x.r₂ x.r₃)
    encSearchInput encNat :=
  computableInPolyTime_seedSearch (P := fun x : SearchInput => ⟨x.q, x.a, x.b, x.w⟩)
    (encLinearCongruential_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

end CslibFrontierTests.Crypto.LinearCongruential

end

namespace CslibFrontierTests.Crypto.LFSRRecurrence

open Cslib.Crypto.PRG.LFSR

/-- The taps of [StinsonPaterson2019], Example 2.8: `z (i + 4) = z i + z (i + 1)`. -/
private def exampleTaps : List Bool := [true, true, false, false]

/-- The initialization vector `(1, 0, 0, 0)` of Example 2.8. -/
private def exampleSeed : List Bool := [true, false, false, false]

/-- The first 15 output bits are the book's `100010011010111`. -/
example : output exampleTaps 15 exampleSeed =
    [true, false, false, false, true, false, false, true, true, false, true, false, true, true,
      true] := by
  decide

/-- The register first returns to its start after `15 = 2 ^ 4 − 1` clocks, so the bound of
`periodic_bit` is reached. -/
example : (step exampleTaps)^[15] exampleSeed = exampleSeed ∧
    ∀ k ∈ Finset.Ioo 0 15, (step exampleTaps)^[k] exampleSeed ≠ exampleSeed := by
  decide

/-- With the tap of the oldest bit clear, `z (i + 2) = z (i + 1)` started from `(1, 0)` puts out
a `1` and then only `0`s: the register never returns to its start, so `periodic_bit` needs the
tap. The first clock already reaches `(0, 0)`, which the register then never leaves. -/
example : bit [false, true] [true, false] 0 = true ∧
    step [false, true] [true, false] = [false, false] ∧
    step [false, true] [false, false] = [false, false] := by
  decide

/-- So that output is not periodic at all: `periodic_bit` cannot drop the tap of the oldest bit. -/
example : ¬ ∃ p, 0 < p ∧ Function.Periodic (bit [false, true] [true, false]) p := by
  rintro ⟨p, hp, hper⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hp
  have h := hper 0
  rw [zero_add, bit, bit, Nat.add_comm 0 q, Function.iterate_succ_apply,
    show step [false, true] [true, false] = [false, false] by decide,
    Function.iterate_fixed (show step [false, true] [false, false] = [false, false] by decide)] at h
  exact absurd h (by decide)

/-- The known-plaintext attack on Example 2.8: from its first eight output bits, the Hankel matrix
is invertible over `𝔽₂`, so `coeffs_eq_of_isUnit` recovers the taps. -/
example : IsUnit (Cslib.LinearRecurringSeq.hankel
    (fun i => Cslib.BitString.bitEquiv.symm (bit exampleTaps exampleSeed i)) 4).det := by
  rw [isUnit_iff_ne_zero]
  decide

end CslibFrontierTests.Crypto.LFSRRecurrence
