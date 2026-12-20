/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.RealizePPT

/-!
# Yao's next-bit theorem for uniform pseudorandom generators

`CslibFrontier/Crypto/Primitives/PRG/NextBit.lean` relates prediction to distinguishing for
arbitrary tests and predictors on finite output types, without bounding the cost of the tests and
predictors that its reductions build. This module lifts that argument to uniform strict-PPT
`PseudorandomGenerator`s over arbitrary bit strings: the reductions are explicit programs with
strict-PPT certificates, and no closure hypothesis or non-uniform advice is used.

Two standard uniform next-bit formulations are covered and proved equivalent to
`PseudorandomGenerator`:

1. **Random-index prediction (`NextBitUnpredictableRandomIndex`)**: a single-stage `Distinguisher`
   receives the security parameter `1ⁿ` and a prefix `(G s).take i` for a uniformly sampled bit
   index `i < length n`, and attempts to guess `(G s)[i]`. Note that `(G s).take i` has length `i`,
   so the predictor observes the index from the prefix itself.
2. **Adversary-chosen index (`NextBitUnpredictable`, Boneh–Shoup Attack Game 3.2)**: a two-stage
   adversary `TwoStage Unit ℕ (List Bool) Bool σ` first chooses an index `i` (with saved state `σ`)
   and then, given a prefix `(G s).take i` of the generated word, attempts to guess `(G s)[i]`; if
   `length n ≤ i`, the challenger outputs a fair coin so out-of-range guesses yield zero advantage.

Both reductions (`wordNextBitPredictor` / `wordNextBitTwoStage` and `nextBitDistinguisher` /
`twoStageNextBitDistinguisher`) are certified strict PPT for a unary polynomial-time `length`,
which `PRG.polyTime_length` supplies for a polynomial-time length-regular generator. They reuse
`ProbComp.sampleDyadicIndex` (`isPPTOn_sampleDyadicIndex`) for padded uniform index sampling, and
the finite hybrid/predictor theorem
`PRG.Generator.toReal_predictionExperiment_nextBitPredictor` from
`CslibFrontier/Crypto/Primitives/PRG/NextBit.lean`.

## Main definitions

* `Cslib.Crypto.nextBitPredictionGame`: random-index next-bit game for a single-stage predictor.
* `Cslib.Crypto.NextBitUnpredictableRandomIndex`: uniform PPT unpredictability at a random bit.
* `Cslib.Crypto.wordNextBitPredictor`: uniform PPT next-bit predictor built from a PRG
  distinguisher, padding suffix bits uniformly.
* `Cslib.Crypto.nextBitDistinguisher`: uniform PPT PRG distinguisher built from a random-index
  predictor via `ProbComp.sampleDyadicIndex`.
* `Cslib.Crypto.nextBitExperiment`: Boneh–Shoup Attack Game 3.2 for two-stage predictors.
* `Cslib.Crypto.NextBitUnpredictable`: uniform PPT unpredictability against two-stage predictors.
* `Cslib.Crypto.wordNextBitTwoStage`, `Cslib.Crypto.twoStageNextBitDistinguisher`: uniform strict
  PPT two-stage reductions in both directions.

## Main results

* `Cslib.Crypto.isPPT_wordNextBitPredictor`, `Cslib.Crypto.isPPT_nextBitDistinguisher`,
  `Cslib.Crypto.isPPT_wordNextBitTwoStage`, `Cslib.Crypto.isPPT_twoStageNextBitDistinguisher`:
  uniform strict-PPT certificates for all four reductions, for a unary polynomial-time `length`
  (which `PRG.polyTime_length` supplies for a polynomial-time length-regular generator).
* `Cslib.Crypto.guessingAdvantage_nextBitPredictionGame_wordNextBitPredictor`,
  `Cslib.Crypto.advantage_nextBitDistinguisher_eq`,
  `Cslib.Crypto.guessingAdvantage_nextBitExperiment_wordNextBitTwoStage`,
  `Cslib.Crypto.guessingAdvantage_nextBitExperiment_eq`: exact concrete advantage relations.
* `Cslib.Crypto.computationallyIndistinguishable_of_nextBitUnpredictableRandomIndex`: one-way,
  random-position implication showing that a deterministic polynomial-time generator of positive
  fixed output length (`0 < length n`, not necessarily stretching) that is next-bit unpredictable
  at a challenger-chosen uniform position is computationally indistinguishable from uniform words.
* `Cslib.Crypto.pseudorandomGenerator_iff_nextBitUnpredictableRandomIndex`,
  `Cslib.Crypto.pseudorandomGenerator_iff_nextBitUnpredictable`: Yao's next-bit equivalence theorem
  in both the random-index and two-stage Attack Game 3.2 formulations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.5 (Attack Game 3.2, Theorems 3.4 and 3.6).
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 9.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Uniformity, binary-splitting, and padded-average helpers -/

private theorem getD_eq_headD_drop (l : List Bool) (i : ℕ) (d : Bool) :
    l.getD i d = (l.drop i).headD d := by
  rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

/-- For `i < m`, reading the prefix `word.take i` and the bit `word.getD i false` of a uniform
`m`-bit word is the same as sampling a uniform `i`-bit prefix and an independent fair bit. -/
theorem uniformList_bind_take_getD {α : Type*} (m i : ℕ) (hi : i < m)
    (k : List Bool → Bool → PMF α) :
    (BitString.uniformList m).bind (fun word => k (word.take i) (word.getD i false)) =
      (BitString.uniformList i).bind fun front =>
        (PMF.uniformOfFintype Bool).bind fun bit => k front bit := by
  have hm : m = i + ((m - (i + 1)) + 1) := by omega
  simp_rw [getD_eq_headD_drop]
  rw [hm]
  simpa only using (BitString.uniformList_bind_split i ((m - (i + 1)) + 1)
    (fun front back => k front (back.headD false))).trans (by
      refine congrArg _ (funext fun front => ?_)
      rw [BitString.uniformList_succ, PMF.bind_bind]
      refine congrArg _ (funext fun bit => ?_)
      rw [PMF.bind_map]
      simp only [Function.comp_def, List.headD_cons, PMF.bind_const])

/-- For any predictor `f` that sees only the first `i < m` bits of a uniform `m`-bit word, the
indicator that its guess equals bit `i` is a fair coin. -/
theorem uniformList_bind_take_getD_eq_uniform_bool {m i : ℕ} (hi : i < m)
    (f : List Bool → PMF Bool) :
    (BitString.uniformList m).bind
        (fun word => (f (word.take i)).map fun guess => decide (guess = word.getD i false)) =
      PMF.uniformOfFintype Bool := by
  rw [uniformList_bind_take_getD m i hi
    (fun front bit => (f front).map fun guess => decide (guess = bit))]
  refine (congrArg _ (funext fun front => ?_)).trans (PMF.bind_const _ _)
  simpa only [show ∀ a b : Bool, decide (a = b) = (a == b) by decide] using
    Game.uniform_bool_bind_map_beq_const (f front)

private theorem uniformList_map_suffix_eq_uniformOfFintype {m : ℕ} (i : Fin m)
    (x : Fin i → Bool) (r : Bool) :
    (BitString.uniformList (m - (i.val + 1))).map (fun suffix => List.ofFn x ++ r :: suffix) =
      (PMF.uniformOfFintype (Fin m → Bool)).map fun z =>
        List.ofFn fun j : Fin m =>
          if h : (j : ℕ) < i then x ⟨j, h⟩ else if j = i then r else z j := by
  let g : Fin (m - (i.val + 1)) → Fin m := fun k => ⟨i.val + 1 + k.val, by omega⟩
  have hg : Function.Injective g := fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab
    dsimp [g] at this
    omega)
  have hmap :
      (PMF.uniformOfFintype (Fin m → Bool)).map (fun z k => z (g k)) =
        PMF.uniformOfFintype (Fin (m - (i.val + 1)) → Bool) := by
    simpa only using PMF.uniformOfFintype_map_comp_dep (R := fun _ => Bool) hg
  have hlist (z : Fin m → Bool) :
      List.ofFn (fun j : Fin m =>
        if h : (j : ℕ) < i then x ⟨j, h⟩ else if j = i then r else z j) =
        List.ofFn x ++ r :: List.ofFn (fun k : Fin (m - (i.val + 1)) => z (g k)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_cons]
      omega
    · intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
      by_cases hlt : k < i.val
      · simp only [hlt, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      · have hge : (List.ofFn x).length ≤ k := by simp; omega
        rw [List.getElem_append_right hge]
        simp only [List.length_ofFn]
        by_cases heq : k = i.val
        · have hj : (⟨k, by simpa using hk₁⟩ : Fin m) = i := Fin.ext heq
          simp only [heq, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, Nat.sub_self,
            List.getElem_cons_zero]
        · have hjne : (⟨k, by simpa using hk₁⟩ : Fin m) ≠ i := fun h => heq (congrArg Fin.val h)
          have hpos : k - i.val = (k - (i.val + 1)) + 1 := by omega
          simp only [hlt, ↓reduceDIte, hjne, ↓reduceIte, hpos, List.getElem_cons_succ,
            List.getElem_ofFn, g]
          congr 2
          omega
  calc
    (BitString.uniformList (m - (i.val + 1))).map (fun suffix => List.ofFn x ++ r :: suffix)
        = (PMF.uniformOfFintype (Fin (m - (i.val + 1)) → Bool)).map
            (fun suffix => List.ofFn x ++ r :: List.ofFn suffix) := by
          simp only [BitString.uniformList, PMF.map_comp, Function.comp_def]
    _ = ((PMF.uniformOfFintype (Fin m → Bool)).map (fun z k => z (g k))).map
            (fun suffix => List.ofFn x ++ r :: List.ofFn suffix) := by rw [hmap]
    _ = (PMF.uniformOfFintype (Fin m → Bool)).map fun z =>
            List.ofFn x ++ r :: List.ofFn (fun k => z (g k)) := PMF.map_comp _ _ _
    _ = _ := by
          congr 1 with z : 1
          exact (hlist z).symm

private theorem succProbability_uniformOfFintype_bool :
    (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
  simp [Game.succProbability, ENNReal.toNNReal_ofNat]

private theorem guessingAdvantage_uniform_ite_fin {L D : ℕ} (games : Fin L → Game) [NeZero D]
    (hLD : L ≤ D) :
    (Game.guessingAdvantage
      ((PMF.uniformOfFintype (Fin D)).bind fun i =>
        if hi : i.val < L then games ⟨i.val, hi⟩ else PMF.uniformOfFintype Bool) : ℝ) =
      |∑ i : Fin L, ((Game.succProbability (games i) : ℝ) - 1 / 2)| / D := by
  let g : ℕ → ℝ := fun i =>
    if hi : i < L then (Game.succProbability (games ⟨i, hi⟩) : ℝ) - 1 / 2 else 0
  have hsum_eq :
      ∑ i : Fin D,
          (Game.succProbability (if hi : i.val < L then games ⟨i.val, hi⟩ else
            PMF.uniformOfFintype Bool) : ℝ) =
        ∑ i : Fin D, (1 / 2 + g i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < L
    · simp only [hi, ↓reduceDIte, g]
      ring
    · simp only [hi, ↓reduceDIte, succProbability_uniformOfFintype_bool, g]
      ring
  have hsum_range : ∑ i ∈ Finset.range L, g i =
      ∑ i : Fin L, ((Game.succProbability (games i) : ℝ) - 1 / 2) := by
    have hL : ∑ i : Fin L, ((Game.succProbability (games i) : ℝ) - 1 / 2) =
        ∑ i : Fin L, g i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, i.isLt]
    rw [hL, Fin.sum_univ_eq_sum_range]
  have hsum_g :
      ∑ i : Fin D, g i.val = ∑ i : Fin L, ((Game.succProbability (games i) : ℝ) - 1 / 2) := by
    rw [Fin.sum_univ_eq_sum_range g D, ← Finset.sum_range_add_sum_Ico _ hLD]
    have hhi : ∑ i ∈ Finset.Ico L D, g i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : ¬ i < L := by
        rw [Finset.mem_Ico] at hi
        omega
      simp only [g, hge, ↓reduceDIte]
    rw [hhi, add_zero, hsum_range]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  rw [Game.coe_guessingAdvantage, Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum,
    NNReal.coe_natCast, Fintype.card_fin, hsum_eq, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_g]
  rw [show (D * (1 / 2 : ℝ) + ∑ i : Fin L, ((Game.succProbability (games i) : ℝ) - 1 / 2)) / D -
      1 / 2 =
      (∑ i : Fin L, ((Game.succProbability (games i) : ℝ) - 1 / 2)) / D by field_simp; ring,
    abs_div, abs_of_pos hDpos]

/-! ### Section 1: Random-Index Next-Bit Prediction -/

/-- Random-index next-bit prediction game: draw a uniform `n`-bit seed `s`, set `word :=
generator s`, draw a uniform bit position `i < length n`, run `predictor n (word.take i)`, and
accept when the guess matches bit `i` of `word`. If `length n = 0`, output a fair coin. -/
@[expose] noncomputable def nextBitPredictionGame (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (predictor : Distinguisher) (n : ℕ) : Game :=
  if hl : 0 < length n then
    have : Nonempty (Fin (length n)) := ⟨⟨0, hl⟩⟩
    do
      let seed ← BitString.uniformList n
      let word := generator seed
      let i ← PMF.uniformOfFintype (Fin (length n))
      let guess ← ProbComp.eval (predictor n (word.take i.val))
      return decide (guess = word.getD i.val false)
  else
    PMF.uniformOfFintype Bool

/-- Uniform strict-PPT next-bit unpredictability at a random bit position. This is the
random-position form of [BonehShoup2023], Attack Game 3.2 and Definition 3.3 (printed p. 64), not
Definition 3.3 as printed: the challenger draws the position uniformly, and the single-stage
predictor does not choose it. Every uniform strict PPT predictor `Distinguisher` has negligible
guessing advantage in `nextBitPredictionGame`. -/
@[expose] def NextBitUnpredictableRandomIndex (generator : List Bool → List Bool)
    (length : ℕ → ℕ) : Prop :=
  ∀ predictor : Distinguisher, IsPPT encBool predictor →
    Negligible (fun n =>
      Game.guessingAdvantage (nextBitPredictionGame generator length predictor n))

/-- The uniform strict-PPT next-bit predictor constructed from a PRG distinguisher `adversary`:
given `(n, prefixBits)` with `prefixBits.length < length n`, sample a candidate bit `candidate`
and uniform suffix `suffix ← BitString.sampleList (length n - (prefixBits.length + 1))`, run
`adversary n (prefixBits ++ candidate :: suffix)`, and output `candidate` if it accepts or
`!candidate` if it rejects. -/
noncomputable def wordNextBitPredictor (length : ℕ → ℕ)
    (adversary : Distinguisher) : Distinguisher := fun n prefixBits => do
  if prefixBits.length < length n then
    let candidate ← ProbComp.uniform Bool
    let suffix ← BitString.sampleList (length n - (prefixBits.length + 1))
    let accept ← adversary n (prefixBits ++ candidate :: suffix)
    return if accept then candidate else !candidate
  else
    ProbComp.uniform Bool

/-- `wordNextBitPredictor length adversary` is uniformly strict PPT whenever `length` is unary
polynomial-time computable and `adversary` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_wordNextBitPredictor {length : ℕ → ℕ} {adversary : Distinguisher}
    (hl : ComputableInPolyTime length encUnary encUnary) (ha : IsPPT encBool adversary) :
    IsPPT encBool (wordNextBitPredictor length adversary) := by
  realize_ppt [wordNextBitPredictor]

theorem eval_wordNextBitPredictor (length : ℕ → ℕ) (adversary : Distinguisher)
    (n : ℕ) (prefixBits : List Bool) :
    ProbComp.eval (wordNextBitPredictor length adversary n prefixBits) =
      if prefixBits.length < length n then
        (PMF.uniformOfFintype Bool).bind fun candidate =>
          (BitString.uniformList (length n - (prefixBits.length + 1))).bind fun suffix =>
            (ProbComp.eval (adversary n (prefixBits ++ candidate :: suffix))).map
              fun accept => if accept then candidate else !candidate
      else PMF.uniformOfFintype Bool := by
  unfold wordNextBitPredictor
  by_cases hlt : prefixBits.length < length n
  · simp [hlt, ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList]
  · simp [hlt, ProbComp.eval_uniform]

private theorem eval_wordNextBitPredictor_ofFn {length : ℕ → ℕ}
    (adversary : Distinguisher) {n : ℕ} (i : Fin (length n)) (x : Fin i → Bool) :
    ProbComp.eval (wordNextBitPredictor length adversary n (List.ofFn x)) =
      PRG.nextBitPredictor (fun bits : BitString (length n) =>
        ProbComp.eval (adversary n (List.ofFn bits))) i x := by
  unfold wordNextBitPredictor
  simp only [List.length_ofFn, i.isLt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList, ProbComp.eval_pure, PRG.nextBitPredictor, PRG.guessOfDistinguisher,
    PMF.monad_bind_eq_bind]
  refine congrArg _ (funext fun r => ?_)
  have hmap := uniformList_map_suffix_eq_uniformOfFintype i x r
  have hstep :
      (BitString.uniformList (length n - (i.val + 1))).bind (fun suffix =>
          (ProbComp.eval (adversary n (List.ofFn x ++ r :: suffix))).bind fun a =>
            PMF.pure (if a = true then r else !r)) =
        ((BitString.uniformList (length n - (i.val + 1))).map
            (fun suffix => List.ofFn x ++ r :: suffix)).bind
          (fun w => (ProbComp.eval (adversary n w)).map fun a => if a = true then r else !r) := by
    rw [PMF.bind_map]
    refine congrArg _ (funext fun suffix => ?_)
    exact (PMF.bind_pure_comp _ _).symm
  rw [hstep, hmap, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_bind]

private noncomputable def wordNextBitStepGame (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (adversary : Distinguisher) (n : ℕ) (i : Fin (length n)) : Game :=
  (BitString.uniformList n).bind fun seed =>
    let word := generator seed
    (ProbComp.eval (wordNextBitPredictor length adversary n (word.take i.val))).map
      fun guess => decide (guess = word.getD i.val false)

private theorem eval_wordNextBitStepGame {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ word, (generator word).length = length word.length)
    (adversary : Distinguisher) {n : ℕ} (i : Fin (length n)) :
    wordNextBitStepGame generator length adversary n i =
      (PRG.wordFamily generator length n).predictionExperiment i
        (PRG.nextBitPredictor
          (fun bits : BitString (length n) => ProbComp.eval (adversary n (List.ofFn bits))) i) := by
  have heq :
      wordNextBitStepGame generator length adversary n i =
        (generatorEnsemble generator n).bind fun word =>
          (ProbComp.eval (wordNextBitPredictor length adversary n (word.take i.val))).map
            fun guess => decide (guess = word.getD i.val false) := by
    simp only [wordNextBitStepGame, generatorEnsemble, PMF.bind_map]
    rfl
  rw [heq, generatorEnsemble_eq_outputDist hlen, PRG.Generator.predictionExperiment, PMF.bind_map]
  refine congrArg _ (funext fun y : BitString (length n) => ?_)
  have htake : (List.ofFn y).take i.val = List.ofFn (Fin.take i i.isLt.le y) := by
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp [Fin.take]
  have hget : (List.ofFn y).getD i.val false = y i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [i.isLt]
  dsimp only [Function.comp_apply]
  rw [htake, hget, eval_wordNextBitPredictor_ofFn]
  rfl

private theorem succProbability_wordNextBitStepGame_toReal
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = length word.length)
    (adversary : Distinguisher) {n : ℕ} (i : Fin (length n)) :
    (Game.succProbability (wordNextBitStepGame generator length adversary n i) : ℝ) =
      1 / 2 + (PRG.wordFamily generator length n).hybridGap
        (fun bits : BitString (length n) => ProbComp.eval (adversary n (List.ofFn bits))) i := by
  rw [eval_wordNextBitStepGame hlen adversary i, Game.coe_succProbability]
  exact (PRG.wordFamily generator length n).toReal_predictionExperiment_nextBitPredictor
    (fun bits : BitString (length n) => ProbComp.eval (adversary n (List.ofFn bits))) i

private theorem sum_wordNextBitStepGame_sub_half
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = length word.length)
    (adversary : Distinguisher) (n : ℕ) :
    |∑ i : Fin (length n),
        ((Game.succProbability (wordNextBitStepGame generator length adversary n i) : ℝ) -
          1 / 2)| =
      (Game.advantage (ProbComp.eval (prgRealGame generator adversary n))
        (ProbComp.eval (prgIdealGame length adversary n)) : ℝ) := by
  have hterm (i : Fin (length n)) :
      (Game.succProbability (wordNextBitStepGame generator length adversary n i) : ℝ) - 1 / 2 =
        (PRG.wordFamily generator length n).hybridGap
          (fun bits : BitString (length n) => ProbComp.eval (adversary n (List.ofFn bits))) i := by
    rw [succProbability_wordNextBitStepGame_toReal hlen adversary i, add_sub_cancel_left]
  simp_rw [hterm, PRG.Generator.sum_hybridGap, PRG.wordFamily_realExperiment hlen,
    PRG.wordFamily_idealExperiment, ← eval_prgRealGame, ← eval_prgIdealGame, Game.coe_advantage,
    Game.coe_succProbability]

/-- Exact quantitative advantage of `wordNextBitPredictor`: when `0 < length n`, the random-index
prediction advantage is `1 / length n` times the distinguisher's PRG advantage. -/
theorem guessingAdvantage_nextBitPredictionGame_wordNextBitPredictor
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = length word.length)
    (adversary : Distinguisher) {n : ℕ} (hpos : 0 < length n) :
    Game.guessingAdvantage (nextBitPredictionGame generator length
      (wordNextBitPredictor length adversary) n) =
      Game.advantage (ProbComp.eval (prgRealGame generator adversary n))
        (ProbComp.eval (prgIdealGame length adversary n)) / (length n : ℝ≥0) := by
  have : NeZero (length n) := ⟨Nat.ne_of_gt hpos⟩
  have hgame : nextBitPredictionGame generator length (wordNextBitPredictor length adversary) n =
      (PMF.uniformOfFintype (Fin (length n))).bind fun i =>
        if hi : i.val < length n then
          wordNextBitStepGame generator length adversary n ⟨i.val, hi⟩
        else
          PMF.uniformOfFintype Bool := by
    simp only [nextBitPredictionGame, hpos, ↓reduceDIte, pmf_norm]
    pmf_swap with i
    simp only [i.isLt, ↓reduceDIte, wordNextBitStepGame]
    rfl
  apply NNReal.coe_injective
  rw [hgame, guessingAdvantage_uniform_ite_fin _ le_rfl,
    sum_wordNextBitStepGame_sub_half hlen adversary n, NNReal.coe_div, NNReal.coe_natCast]

/-- Uniform strict-PPT random-index next-bit distinguisher built from a single-stage `predictor`:
when `0 < length n`, draw a padded uniform index `i ← ProbComp.sampleDyadicIndex (length n - 1)`;
if `i < length n`, output `decide ((← predictor n (word.take i)) = word.getD i false)`, else output
a fair coin. -/
noncomputable def nextBitDistinguisher (length : ℕ → ℕ)
    (predictor : Distinguisher) : Distinguisher := fun n word => do
  if 0 < length n then
    let i ← ProbComp.sampleDyadicIndex (length n - 1)
    if i < length n then
      let guess ← predictor n (word.take i)
      return decide (guess = word.getD i false)
    else
      ProbComp.uniform Bool
  else
    ProbComp.uniform Bool

/-- `nextBitDistinguisher length predictor` is uniformly strict PPT whenever `length` is unary
polynomial-time computable and `predictor` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_nextBitDistinguisher {length : ℕ → ℕ} {predictor : Distinguisher}
    (hl : ComputableInPolyTime length encUnary encUnary) (hp : IsPPT encBool predictor) :
    IsPPT encBool (nextBitDistinguisher length predictor) := by
  realize_ppt [nextBitDistinguisher]

theorem eval_nextBitDistinguisher (length : ℕ → ℕ) (predictor : Distinguisher)
    (n : ℕ) (word : List Bool) :
    ProbComp.eval (nextBitDistinguisher length predictor n word) =
      if 0 < length n then
        (PMF.uniformOfFintype (Fin (dyadicSize (length n - 1)))).bind fun i =>
          if i.val < length n then
            (ProbComp.eval (predictor n (word.take i.val))).map
              fun guess => decide (guess = word.getD i.val false)
          else PMF.uniformOfFintype Bool
      else PMF.uniformOfFintype Bool := by
  unfold nextBitDistinguisher
  by_cases hpos : 0 < length n
  · simp only [hpos, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex,
      PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < length n
    · simp only [hi, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
      exact (PMF.bind_pure_comp _ _).symm
    · simp [hi, ProbComp.eval_uniform]
  · simp [hpos, ProbComp.eval_uniform]

/-- On uniform ideal inputs, `nextBitDistinguisher length predictor` accepts with probability
exactly `1 / 2`. -/
theorem eval_prgIdealGame_nextBitDistinguisher (length : ℕ → ℕ)
    (predictor : Distinguisher) (n : ℕ) :
    ProbComp.eval (prgIdealGame length (nextBitDistinguisher length predictor) n) =
      PMF.uniformOfFintype Bool := by
  rw [eval_prgIdealGame, distinguishingGame_eq_bind]
  by_cases hl : 0 < length n
  · simp only [nextBitDistinguisher, hl, ↓reduceIte, ProbComp.eval_sampleDyadicIndex, pmf_norm]
    rw [← PMF.bind_const (PMF.uniformOfFintype (Fin (dyadicSize (length n - 1))))
      (PMF.uniformOfFintype Bool)]
    pmf_swap with i
    by_cases hi : i.val < length n
    · simp only [hi, ↓reduceIte, pmf_norm]
      exact uniformList_bind_take_getD_eq_uniform_bool hi
        (fun w => ProbComp.eval (predictor n w))
    · simp only [hi, ↓reduceIte, ProbComp.eval_uniform, PMF.bind_const]
  · simp only [nextBitDistinguisher, hl, ↓reduceIte, ProbComp.eval_uniform, PMF.bind_const,
      pmf_norm]

/-- Exact quantitative advantage of `nextBitDistinguisher`: when `0 < length n`, its PRG advantage
equals `(length n / dyadicSize (length n - 1))` times `predictor`'s random-index guessing
advantage. -/
theorem advantage_nextBitDistinguisher_eq (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (predictor : Distinguisher) {n : ℕ} (hpos : 0 < length n) :
    Game.advantage
        (ProbComp.eval (prgRealGame generator (nextBitDistinguisher length predictor) n))
        (ProbComp.eval (prgIdealGame length (nextBitDistinguisher length predictor) n)) =
      ((length n : ℝ≥0) / dyadicSize (length n - 1)) *
        Game.guessingAdvantage (nextBitPredictionGame generator length predictor n) := by
  have : Nonempty (Fin (length n)) := ⟨⟨0, hpos⟩⟩
  let stepGame : Fin (length n) → Game := fun i =>
    (BitString.uniformList n).bind fun seed =>
      (ProbComp.eval (predictor n ((generator seed).take i.val))).map
        fun guess => decide (guess = (generator seed).getD i.val false)
  have hreal :
      ProbComp.eval (prgRealGame generator (nextBitDistinguisher length predictor) n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (length n - 1)))).bind fun i =>
          if hi : i.val < length n then stepGame ⟨i.val, hi⟩ else PMF.uniformOfFintype Bool := by
    rw [eval_prgRealGame, distinguishingGame_eq_bind]
    simp only [nextBitDistinguisher, hpos, ↓reduceIte, ProbComp.eval_sampleDyadicIndex, pmf_norm]
    pmf_swap with i
    by_cases hi : i.val < length n
    · simp only [hi, ↓reduceIte, ↓reduceDIte, stepGame, generatorEnsemble, pmf_norm]
      rfl
    · simp only [hi, ↓reduceIte, ↓reduceDIte, ProbComp.eval_uniform, PMF.bind_const]
  have hpred :
      nextBitPredictionGame generator length predictor n =
        (PMF.uniformOfFintype (Fin (length n))).bind fun i =>
          if hi : i.val < length n then stepGame ⟨i.val, hi⟩ else PMF.uniformOfFintype Bool := by
    simp only [nextBitPredictionGame, hpos, ↓reduceDIte, pmf_norm]
    pmf_swap with i
    simp only [i.isLt, ↓reduceDIte, stepGame, Fin.eta]
    rfl
  have hLD : length n ≤ dyadicSize (length n - 1) := by
    have hlt := Probability.lt_dyadicSize (length n - 1)
    omega
  have : NeZero (length n) := ⟨Nat.ne_of_gt hpos⟩
  have hDpos : (dyadicSize (length n - 1) : ℝ) ≠ 0 :=
    by exact_mod_cast (Probability.dyadicSize_pos (length n - 1)).ne'
  have hLpos : (length n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  apply NNReal.coe_injective
  rw [eval_prgIdealGame_nextBitDistinguisher, ← Game.guessingAdvantage, hreal,
    guessingAdvantage_uniform_ite_fin stepGame hLD, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_natCast, hpred,
    guessingAdvantage_uniform_ite_fin stepGame le_rfl]
  field_simp
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Consequently `nextBitDistinguisher` loses at most a factor of `2` in advantage relative to
`nextBitPredictionGame`. -/
theorem guessingAdvantage_nextBitPredictionGame_le (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (predictor : Distinguisher) {n : ℕ} (hpos : 0 < length n) :
    Game.guessingAdvantage (nextBitPredictionGame generator length predictor n) ≤
      2 * Game.advantage
        (ProbComp.eval (prgRealGame generator (nextBitDistinguisher length predictor) n))
        (ProbComp.eval (prgIdealGame length (nextBitDistinguisher length predictor) n)) := by
  rw [advantage_nextBitDistinguisher_eq generator length predictor hpos]
  have hDle : dyadicSize (length n - 1) ≤ 2 * length n := by
    have hle := Probability.dyadicSize_le (length n - 1)
    omega
  have hDpos : (0 : ℝ≥0) < dyadicSize (length n - 1) :=
    by exact_mod_cast Probability.dyadicSize_pos _
  have hLpos : (0 : ℝ≥0) < length n := by exact_mod_cast hpos
  calc Game.guessingAdvantage (nextBitPredictionGame generator length predictor n)
      ≤ ((2 * (length n : ℝ≥0)) / dyadicSize (length n - 1)) *
          Game.guessingAdvantage (nextBitPredictionGame generator length predictor n) := by
        refine le_mul_of_one_le_left zero_le ?_
        rw [one_le_div hDpos]
        exact_mod_cast hDle
    _ = 2 * (((length n : ℝ≥0) / dyadicSize (length n - 1)) *
          Game.guessingAdvantage (nextBitPredictionGame generator length predictor n)) := by
        ring

/-- Every `PseudorandomGenerator` is random-index next-bit unpredictable. -/
theorem PseudorandomGenerator.nextBitUnpredictableRandomIndex
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length) :
    NextBitUnpredictableRandomIndex generator length := by
  intro predictor hp
  have hD : IsPPT encBool (nextBitDistinguisher length predictor) :=
    isPPT_nextBitDistinguisher hG.polyTime_length hp
  have hadv : Negligible (fun n =>
      Game.advantage
        (ProbComp.eval (prgRealGame generator (nextBitDistinguisher length predictor) n))
        (ProbComp.eval (prgIdealGame length (nextBitDistinguisher length predictor) n))) := by
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hG.indistinguishable _ hD
  negligible using fun n => guessingAdvantage_nextBitPredictionGame_le generator length predictor
    (lt_of_le_of_lt (Nat.zero_le n) (hG.stretch n))

private lemma eval_wordNextBitPredictor_eq_nextBitPredictor (length : ℕ → ℕ)
    (adversary : Distinguisher) (n : ℕ) (prefixBits : List Bool) :
    ProbComp.eval (wordNextBitPredictor length adversary n prefixBits) =
      if h : prefixBits.length < length n then
        PRG.nextBitPredictor (fun bits => ProbComp.eval (adversary n (List.ofFn bits)))
          ⟨prefixBits.length, h⟩ (BitString.ofList prefixBits.length prefixBits)
      else PMF.uniformOfFintype Bool := by
  by_cases h : prefixBits.length < length n
  · simp only [h, ↓reduceDIte]
    have hof : List.ofFn (BitString.ofList prefixBits.length prefixBits) = prefixBits :=
      BitString.ofFn_ofList rfl
    conv_lhs => rw [← hof]
    exact eval_wordNextBitPredictor_ofFn adversary ⟨prefixBits.length, h⟩ _
  · simp [h, eval_wordNextBitPredictor]

private theorem isPPTTest_nextBitPredictor {length : ℕ → ℕ}
    {test : ∀ n, PRG.Adversary (BitString (length n))}
    (hl : ComputableInPolyTime length encUnary encUnary)
    (ht : IsPPTBitStringTest test) :
    IsPPTTest fun n prefixBits =>
      if h : prefixBits.length < length n then
        PRG.nextBitPredictor (test n) ⟨prefixBits.length, h⟩
          (BitString.ofList prefixBits.length prefixBits)
      else PMF.uniformOfFintype Bool := by
  rcases ht with ⟨adversary, ha, heval⟩
  refine ⟨wordNextBitPredictor length adversary, isPPT_wordNextBitPredictor hl ha,
    fun n prefixBits => ?_⟩
  rw [eval_wordNextBitPredictor_eq_nextBitPredictor]
  have htest : (fun bits : BitString (length n) =>
      ProbComp.eval (adversary n (List.ofFn bits))) = test n := funext (heval n)
  rw [htest]

/-- A deterministic polynomial-time generator with positive fixed output length (`0 < length n`)
that is random-index next-bit unpredictable produces outputs computationally indistinguishable from
uniform words.

This is the one-way, random-position generalization of [BonehShoup2023] (v0.6, Theorem 3.6, printed
p. 67): whereas the source assumes a length-stretching PRG and uses Attack Game 3.2 (where the
adversary chooses the bit position), this statement requires only positive fixed output length and
unpredictability at a challenger-chosen uniform position. The proof implements the source's
random-position hybrid reduction. -/
theorem computationallyIndistinguishable_of_nextBitUnpredictableRandomIndex
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length)
    (hpos : ∀ n, 0 < length n)
    (hunpred : NextBitUnpredictableRandomIndex generator length) :
    ComputationallyIndistinguishable (generatorEnsemble generator)
      (fun n => BitString.uniformList (length n)) := by
  intro adversary ha
  have hl := PRG.polyTime_length hg hlen
  obtain ⟨pred, hpred, hpredEq⟩ := isPPTTest_nextBitPredictor hl
    (test := fun n bits => ProbComp.eval (adversary n (List.ofFn bits)))
    ⟨adversary, ha, fun _ _ => rfl⟩
  have hpredWord : IsPPT encBool (wordNextBitPredictor length adversary) :=
    hpred.congr fun n prefixBits =>
      (hpredEq n prefixBits).trans (eval_wordNextBitPredictor_eq_nextBitPredictor _ _ _ _).symm
  have _ := hunpred _ hpredWord
  negligible using fun n => by
    have hLne : (length n : ℝ≥0) ≠ 0 := by exact_mod_cast (hpos n).ne'
    simpa only [eval_prgRealGame, eval_prgIdealGame] using ((div_eq_iff hLne).mp
      (guessingAdvantage_nextBitPredictionGame_wordNextBitPredictor
        hlen adversary (hpos n)).symm).le

/-- A polynomial-time length-stretching generator that is random-index next-bit unpredictable is a
`PseudorandomGenerator`. -/
theorem PseudorandomGenerator.of_nextBitUnpredictableRandomIndex
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length)
    (hstretch : ∀ n, n < length n)
    (hunpred : NextBitUnpredictableRandomIndex generator length) :
    PseudorandomGenerator generator length :=
  PseudorandomGenerator.of_indistinguishable hg hlen hstretch
    (computationallyIndistinguishable_of_nextBitUnpredictableRandomIndex hg hlen
      (fun n => lt_of_le_of_lt (Nat.zero_le n) (hstretch n)) hunpred)

/-- **Yao's next-bit theorem for a challenger-chosen uniform position.** For a deterministic
polynomial-time generator that maps every `n`-bit seed to exactly `length n` bits with
`n < length n`, security against uniform strict PPT distinguishers is equivalent to random-index
next-bit unpredictability. This variant of [BonehShoup2023], Section 3.5, Theorems 3.4 and 3.6
(pp. 64 and 67), samples the position uniformly from the whole output. The predictor built from a
distinguisher loses exactly a factor of `length n`. -/
theorem pseudorandomGenerator_iff_nextBitUnpredictableRandomIndex
    (generator : List Bool → List Bool) (length : ℕ → ℕ) :
    PseudorandomGenerator generator length ↔
      ComputableInPolyTime generator encBits encBits ∧
        (∀ word, (generator word).length = length word.length) ∧
        (∀ n, n < length n) ∧
        NextBitUnpredictableRandomIndex generator length :=
  ⟨fun h => ⟨h.polyTime, h.length_eq, h.stretch, h.nextBitUnpredictableRandomIndex⟩,
    fun ⟨hg, hlen, hstretch, hunpred⟩ =>
      PseudorandomGenerator.of_nextBitUnpredictableRandomIndex hg hlen hstretch hunpred⟩

/-! ### Section 2: Two-Stage Next-Bit Prediction (Boneh–Shoup Attack Game 3.2) -/

/-- Boneh–Shoup Attack Game 3.2 next-bit prediction experiment for a two-stage predictor: stage 1
chooses a bit position `i` and state `state`; stage 2 receives `state` and the generated prefix
`word.take i` and guesses bit `i` of `word`. Out-of-range positions (`length n ≤ i`) return a
fair coin so they yield zero advantage. -/
@[expose] noncomputable def nextBitExperiment {σ : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (adversary : TwoStage Unit ℕ (List Bool) Bool σ) (n : ℕ) : Experiment := do
  let (i, state) ← adversary.choose ()
  let seed ← BitString.sampleList n
  let word := generator seed
  if i < length n then
    let guess ← adversary.guess state (word.take i)
    return decide (guess = word.getD i false)
  else
    ProbComp.uniform Bool

/-- Uniform strict-PPT next-bit unpredictability ([BonehShoup2023], Attack Game 3.2 and
Definition 3.3, printed p. 64): every uniform strict PPT two-stage predictor choosing a position
`i : ℕ` (binary encoded) has negligible guessing advantage in `nextBitExperiment`. -/
@[expose] def NextBitUnpredictable (generator : List Bool → List Bool) (length : ℕ → ℕ) : Prop :=
  ∀ {σ : Type} (encσ : σ ↪ List Bool) (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ),
    TwoStage.IsPPT encUnit encNat encBits encBool encσ adversary →
      Negligible (fun n =>
        Game.guessingAdvantage (ProbComp.eval (nextBitExperiment generator length (adversary n) n)))

/-- The uniform strict-PPT two-stage next-bit predictor built from a PRG distinguisher `adversary`:
stage 1 draws a padded uniform bit index `i ← ProbComp.sampleDyadicIndex (length n - 1)`; stage 2
forwards prefix queries to `wordNextBitPredictor length adversary`. -/
noncomputable def wordNextBitTwoStage (length : ℕ → ℕ) (adversary : Distinguisher) (n : ℕ) :
    TwoStage Unit ℕ (List Bool) Bool Unit where
  choose _ := do
    let i ← ProbComp.sampleDyadicIndex (length n - 1)
    return (i, ())
  guess _ prefixBits := wordNextBitPredictor length adversary n prefixBits

theorem eval_wordNextBitTwoStage_choose (length : ℕ → ℕ) (adversary : Distinguisher)
    (n : ℕ) :
    ProbComp.eval ((wordNextBitTwoStage length adversary n).choose ()) =
      (PMF.uniformOfFintype (Fin (dyadicSize (length n - 1)))).map fun i => (i.val, ()) := by
  simp [wordNextBitTwoStage, ProbComp.eval_sampleDyadicIndex, PMF.map_comp, Function.comp_def]

theorem wordNextBitTwoStage_guess (length : ℕ → ℕ) (adversary : Distinguisher) (n : ℕ)
    (prefixBits : List Bool) :
    (wordNextBitTwoStage length adversary n).guess () prefixBits =
      wordNextBitPredictor length adversary n prefixBits := by
  unfold wordNextBitTwoStage
  rfl

/-- `wordNextBitTwoStage length adversary` is uniformly strict PPT whenever `length` is unary
polynomial-time computable and `adversary` is uniformly strict PPT. -/
theorem isPPT_wordNextBitTwoStage {length : ℕ → ℕ} {adversary : Distinguisher}
    (hl : ComputableInPolyTime length encUnary encUnary) (ha : IsPPT encBool adversary) :
    TwoStage.IsPPT encUnit encNat encBits encBool encUnit
      (wordNextBitTwoStage length adversary) where
  choose := by realize_ppt [wordNextBitTwoStage]
  guess := by realize_ppt [wordNextBitTwoStage]

/-- Exact quantitative advantage of `wordNextBitTwoStage`: when `0 < length n`, its two-stage
next-bit guessing advantage is `1 / dyadicSize (length n - 1)` times `adversary`'s PRG
advantage. -/
theorem guessingAdvantage_nextBitExperiment_wordNextBitTwoStage
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = length word.length)
    (adversary : Distinguisher) {n : ℕ} (hpos : 0 < length n) :
    Game.guessingAdvantage
        (ProbComp.eval
          (nextBitExperiment generator length (wordNextBitTwoStage length adversary n) n)) =
      Game.advantage (ProbComp.eval (prgRealGame generator adversary n))
        (ProbComp.eval (prgIdealGame length adversary n)) /
        (dyadicSize (length n - 1) : ℝ≥0) := by
  have hexp :
      ProbComp.eval
          (nextBitExperiment generator length (wordNextBitTwoStage length adversary n) n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (length n - 1)))).bind fun i =>
          if hi : i.val < length n then
            wordNextBitStepGame generator length adversary n ⟨i.val, hi⟩
          else
            PMF.uniformOfFintype Bool := by
    simp only [nextBitExperiment, wordNextBitTwoStage, ProbComp.eval_sampleDyadicIndex,
      BitString.eval_sampleList, pmf_norm]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < length n
    · simp only [hi, ↓reduceIte, ↓reduceDIte, wordNextBitStepGame, ProbComp.eval_bind,
        ProbComp.eval_pure]
      rfl
    · simp only [hi, ↓reduceIte, ↓reduceDIte, ProbComp.eval_uniform, PMF.bind_const]
  have hLD : length n ≤ dyadicSize (length n - 1) := by
    have hlt := Probability.lt_dyadicSize (length n - 1)
    omega
  apply NNReal.coe_injective
  rw [hexp, guessingAdvantage_uniform_ite_fin _ hLD,
    sum_wordNextBitStepGame_sub_half hlen adversary n, NNReal.coe_div, NNReal.coe_natCast]

/-- The uniform strict-PPT PRG distinguisher constructed from a two-stage next-bit predictor
`adversary`: run stage 1 `(i, state) ← (adversary n).choose ()`, cap `idx := min (length n) i` to
a unary bound in polynomial time, and if `idx < length n` run stage 2 on `word.take idx` and
compare with bit `idx`; otherwise flip a fair coin. -/
noncomputable def twoStageNextBitDistinguisher {σ : Type} (length : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) : Distinguisher := fun n word => do
  let (i, state) ← (adversary n).choose ()
  let idx := min (length n) i
  if idx < length n then
    let guess ← (adversary n).guess state (word.take idx)
    return decide (guess = word.getD idx false)
  else
    ProbComp.uniform Bool

/-- `twoStageNextBitDistinguisher length adversary` is uniformly strict PPT whenever `length` is
unary polynomial-time computable and `adversary` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_twoStageNextBitDistinguisher {σ : Type} {encσ : σ ↪ List Bool}
    {length : ℕ → ℕ} {adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hA : TwoStage.IsPPT encUnit encNat encBits encBool encσ adversary) :
    IsPPT encBool (twoStageNextBitDistinguisher length adversary) := by
  realize_ppt [twoStageNextBitDistinguisher]

theorem eval_twoStageNextBitDistinguisher_eq {σ : Type} (length : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) (n : ℕ) (word : List Bool) :
    ProbComp.eval (twoStageNextBitDistinguisher length adversary n word) =
      (ProbComp.eval ((adversary n).choose ())).bind fun p =>
        if p.1 < length n then
          (ProbComp.eval ((adversary n).guess p.2 (word.take p.1))).map
            fun guess => decide (guess = word.getD p.1 false)
        else
          PMF.uniformOfFintype Bool := by
  simp only [twoStageNextBitDistinguisher, ProbComp.eval_bind]
  refine congrArg _ (funext fun p => ?_)
  by_cases hi : p.1 < length n
  · have hmin : min (length n) p.1 = p.1 := Nat.min_eq_right hi.le
    simp only [hmin, hi, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm
  · have hmin : min (length n) p.1 = length n := Nat.min_eq_left (Nat.le_of_not_lt hi)
    simp only [hmin, hi, lt_irrefl, ↓reduceIte, ProbComp.eval_uniform]

/-- On uniform ideal inputs, `twoStageNextBitDistinguisher` accepts with probability `1 / 2`. -/
theorem eval_prgIdealGame_twoStageNextBitDistinguisher {σ : Type} (length : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) (n : ℕ) :
    ProbComp.eval (prgIdealGame length (twoStageNextBitDistinguisher length adversary) n) =
      PMF.uniformOfFintype Bool := by
  rw [eval_prgIdealGame, distinguishingGame_eq_bind]
  simp only [pmf_norm, eval_twoStageNextBitDistinguisher_eq]
  rw [← PMF.bind_const (ProbComp.eval ((adversary n).choose ())) (PMF.uniformOfFintype Bool)]
  pmf_swap with p
  by_cases hi : p.1 < length n
  · simp only [hi, ↓reduceIte]
    exact uniformList_bind_take_getD_eq_uniform_bool hi
      (fun w => ProbComp.eval ((adversary n).guess p.2 w))
  · simp only [hi, ↓reduceIte, PMF.bind_const]

/-- On generated inputs, `twoStageNextBitDistinguisher` agrees identically with
`nextBitExperiment`. -/
theorem eval_prgRealGame_twoStageNextBitDistinguisher {σ : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) (n : ℕ) :
    ProbComp.eval (prgRealGame generator (twoStageNextBitDistinguisher length adversary) n) =
      ProbComp.eval (nextBitExperiment generator length (adversary n) n) := by
  rw [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble]
  simp only [nextBitExperiment, eval_twoStageNextBitDistinguisher_eq, BitString.eval_sampleList,
    pmf_norm]
  pmf_swap with p seed
  by_cases hi : p.1 < length n
  · simp only [hi, ↓reduceIte, pmf_norm]
    rfl
  · simp only [hi, ↓reduceIte, ProbComp.eval_uniform]

/-- Exact zero-loss quantitative identity between Attack Game 3.2 and PRG distinguishing for
`twoStageNextBitDistinguisher`. -/
theorem guessingAdvantage_nextBitExperiment_eq {σ : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) (n : ℕ) :
    Game.guessingAdvantage (ProbComp.eval (nextBitExperiment generator length (adversary n) n)) =
      Game.advantage
        (ProbComp.eval
          (prgRealGame generator (twoStageNextBitDistinguisher length adversary) n))
        (ProbComp.eval
          (prgIdealGame length (twoStageNextBitDistinguisher length adversary) n)) := by
  rw [eval_prgRealGame_twoStageNextBitDistinguisher,
    eval_prgIdealGame_twoStageNextBitDistinguisher, Game.guessingAdvantage]

/-- Every `PseudorandomGenerator` is two-stage next-bit unpredictable (`NextBitUnpredictable`,
Boneh–Shoup Attack Game 3.2). -/
theorem PseudorandomGenerator.nextBitUnpredictable
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length) :
    NextBitUnpredictable generator length := by
  intro σ encσ adversary hA
  have hD : IsPPT encBool (twoStageNextBitDistinguisher length adversary) :=
    isPPT_twoStageNextBitDistinguisher hG.polyTime_length hA
  have hadv : Negligible (fun n =>
      Game.advantage
        (ProbComp.eval
          (prgRealGame generator (twoStageNextBitDistinguisher length adversary) n))
        (ProbComp.eval
          (prgIdealGame length (twoStageNextBitDistinguisher length adversary) n))) := by
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hG.indistinguishable _ hD
  refine hadv.congr fun n => ?_
  exact (guessingAdvantage_nextBitExperiment_eq generator length adversary n).symm

/-- A polynomial-time length-stretching generator that is two-stage next-bit unpredictable is a
`PseudorandomGenerator`. -/
theorem PseudorandomGenerator.of_nextBitUnpredictable
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length)
    (hstretch : ∀ n, n < length n)
    (hunpred : NextBitUnpredictable generator length) :
    PseudorandomGenerator generator length := by
  apply PseudorandomGenerator.of_indistinguishable hg hlen hstretch
  intro adversary ha
  have hl := PRG.polyTime_length hg hlen
  have hA : TwoStage.IsPPT encUnit encNat encBits encBool encUnit
      (wordNextBitTwoStage length adversary) :=
    isPPT_wordNextBitTwoStage hl ha
  have _ := hunpred encUnit _ hA
  negligible using fun n => by
    have hDne : (dyadicSize (length n - 1) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (Probability.dyadicSize_pos (length n - 1)).ne'
    simpa only [eval_prgRealGame, eval_prgIdealGame] using ((div_eq_iff hDne).mp
      (guessingAdvantage_nextBitExperiment_wordNextBitTwoStage hlen adversary
        (lt_of_le_of_lt (Nat.zero_le n) (hstretch n))).symm).le

/-- **Yao's next-bit theorem for an adversary-chosen position.** For a deterministic
polynomial-time generator that maps every `n`-bit seed to exactly `length n` bits with
`n < length n`, security against uniform strict PPT distinguishers is equivalent to two-stage
next-bit unpredictability. This is the stretching case of [BonehShoup2023], Section 3.5, Attack
Game 3.2, Definition 3.3 and Theorems 3.4 and 3.6 (pp. 64 and 67). The predictor built from a
distinguisher samples a padded dyadic range to keep a strict clock and loses a factor of
`dyadicSize (length n - 1)`. -/
theorem pseudorandomGenerator_iff_nextBitUnpredictable
    (generator : List Bool → List Bool) (length : ℕ → ℕ) :
    PseudorandomGenerator generator length ↔
      ComputableInPolyTime generator encBits encBits ∧
        (∀ word, (generator word).length = length word.length) ∧
        (∀ n, n < length n) ∧
        NextBitUnpredictable generator length :=
  ⟨fun h => ⟨h.polyTime, h.length_eq, h.stretch, h.nextBitUnpredictable⟩,
    fun ⟨hg, hlen, hstretch, hunpred⟩ =>
      PseudorandomGenerator.of_nextBitUnpredictable hg hlen hstretch hunpred⟩

end Cslib.Crypto
