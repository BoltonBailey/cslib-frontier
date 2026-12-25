/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract.Security
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Encrypt
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod

/-!
# Computational fuzzy extractor tests

Exercise the fuzzy-extractor definitions, the sketch-and-extract construction (Definitions 2.3-2.4
and Lemma 2.5), and the LWE decode-then-extract construction (Construction 4.1) on concrete
finite-field parameters. Distinguishers are `Experiment` programs. Includes positive instances
(zero-error sketch-and-extract, an end-to-end Lemma 2.5 instance on `BitString 7` pairing the
`[7, 4]` binary Hamming syndrome secure sketch with `Sketch = BitString 3`, `t = 1`, `m = 6`,
`mTilde = 3` and binary linear hashing to `BitString 1` for `CorrectHamming 1` and statistical and
computational error `1 / 4 < 1 / 2`, an infinite-sketch instantiation on `Sketch = List Bool`, a
decoder over `ZMod 5` that satisfies `DecoderCorrectWithError` with failure probability `1 / 5`,
the additive extractor on a uniform source, the LWE security bound for Construction 4.1 at
concrete dimensions against `LWE.advantage`, a concrete Hamming distance) and separating negative
fixtures (`revealingFuzzyExtractor`, `revealingSecureSketch`, and the unseeded identity map
`fun w _ => w`) that are perfectly reproducible/recoverable for every distance threshold `t` yet
fail security (`SecureSketch.Secure`, `IsAverageCaseExtractor` on a non-constant `Bool`-indexed
mixture with uniform source marginal, and `StatisticallySecure`) with advantage `1 / 2` on a
uniform 1-bit source (and `1 / 4` on the correlated `Bool`-indexed mixture). The asymptotic
security step `computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors` is applied to the
uniform source, for which its LWE
premise holds unconditionally, and to independent-coordinate sources under `DecisionLWE`.
The reusable-extractor tests use non-degenerate parameters (secret dimension at least `1`, modulus
greater than `1`). They check the reduction bounds of the common-matrix scheme and of the Section 5
scheme, the advantage lower bound of the Section 3.3 attack (end to end with `unitDecoder`, giving
advantage at least `3 / 5`), that the decoder-relative setup-correctness steps apply with
`δ = 1 / 5`, and that both reduction bounds are attained (advantage `0`) for a uniform source (and
uniform encryption errors). A word adversary that sends an encoded shift is uniform strict oracle
PPT, so the admitted class of `weaklyReusable_commonMatrixFuzzyExtractor` is inhabited, and the
theorem gives it negligible advantage under the FMR security hypothesis. The same adversary makes
one shift query, so `stronglyReusable_lweEncryptFuzzyExtractor` admits it at query bound `1`; for
uniform noise, where its `DecisionLWE` premise holds unconditionally, it has negligible
strong-reusability advantage.
-/

public section

namespace CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest

open Cslib Cslib.Crypto Cslib.Crypto.FuzzyExtractor Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete Hamming distance -/

/-- Concrete verification of `hammingDist w w' = 1` on two 3-symbol vectors over `ZMod 5`. -/
example : hammingDist ![(1 : ZMod 5), 2, 3] ![(1 : ZMod 5), 4, 3] = 1 := by
  decide

/-! ### Concrete sketch-and-extract instance (Lemma 2.5) -/

/-- Trivial exact secure sketch on `Fin 3 → ZMod 2` for zero-noise readings (`t = 0`). -/
def trivialSecureSketch : SecureSketch (Fin 3 → ZMod 2) Unit where
  sketch _ := return ()
  recover w' _ := return w'

theorem correct_trivialSecureSketch : trivialSecureSketch.Correct hammingDist 0 := by
  intro w w' hdis s _ wHat hwHat
  simp only [trivialSecureSketch, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwHat
  have hw : w = w' := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hdis)
  rw [hwHat, hw]

/-- Applying `sketchAndExtract` with the one-time-pad extractor `fun w x => w + x` yields a
zero-error Hamming fuzzy extractor at threshold `t = 0`. -/
theorem correctHamming_trivialSketchAndExtract :
    (trivialSecureSketch.sketchAndExtract (fun (w x : Fin 3 → ZMod 2) => w + x)).CorrectHamming
      0 :=
  correct_trivialSecureSketch.sketchAndExtract _

/-- On identical readings `w' = w`, the reproduction game of the sketch-and-extract instance
always outputs `true` with failure probability `0`. -/
example (w : Fin 3 → ZMod 2) :
    Game.failProbability
      ((trivialSecureSketch.sketchAndExtract
        (fun (v x : Fin 3 → ZMod 2) => v + x)).reproduceGame w w) = 0 := by
  have h := correctHamming_trivialSketchAndExtract.correctWithError_zero w w
    (by simp [hammingDist_self])
  exact le_antisymm h zero_le

/-- `trivialSecureSketch` outputs a constant sketch `()`, so it preserves every min-entropy bound
`m` (`SecureSketch.Secure m m`). -/
theorem secure_trivialSecureSketch (m : ℝ) : trivialSecureSketch.Secure m m := by
  intro W hW
  have hjoint : (trivialSecureSketch.jointSketch W).map Prod.swap = W.map ((), ·) := by
    simp only [SecureSketch.jointSketch, trivialSecureSketch, ProbComp.eval_pure, PMF.map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, Prod.swap_prod_mk]
  rw [hjoint, PMF.averageMinEntropy_map_const]
  exact hW

/-- Parity-check matrix of the `[7, 4]` binary Hamming code: column `j` is the 3-bit binary
representation of `j + 1`, so all `7` columns are nonzero and pairwise distinct. -/
private def hamming74H : Matrix (Fin 3) (Fin 7) Bool :=
  Matrix.of
    ![![true, false, true, false, true, false, true],
      ![false, true, true, false, false, true, true],
      ![false, false, false, true, true, true, true]]

/-- The `[7, 4]` binary Hamming syndrome secure sketch on `BitString 7` with `Sketch = BitString 3`
(`|Sketch| = 8`), correcting `t = 1` Hamming error by flipping the unique bit whose check column
matches the syndrome difference `hamming74H.mulVec w' + s`. -/
private def hamming74Sketch : SecureSketch (BitString 7) (BitString 3) where
  sketch w := pure (hamming74H.mulVec w)
  recover w' s :=
    let d := hamming74H.mulVec w' + s
    pure fun j => if (fun k => hamming74H k j) = d then !w' j else w' j

private theorem correct_hamming74Sketch : hamming74Sketch.Correct hammingDist 1 := by
  have hne : ∀ j : Fin 7, (fun k => hamming74H k j) ≠ 0 := by decide
  have hinj : ∀ i j : Fin 7, (fun k => hamming74H k i) = (fun k => hamming74H k j) → i = j := by
    decide
  intro w w' hdis s hs wHat hwHat
  simp only [hamming74Sketch, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs hwHat
  subst hs hwHat
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdis with h0 | h1
  · obtain rfl : w = w' := hammingDist_eq_zero.mp h0
    have hd : hamming74H.mulVec w + hamming74H.mulVec w = 0 := by
      ext k; simp [BooleanRing.add_self]
    funext j
    simp [hd, hne j]
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hdiff : ∀ j : Fin 7, w j ≠ w' j ↔ j = i := fun j => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        Finset.ext_iff.mp hi j
    have hadd : w' + w = Pi.single i (1 : Bool) := funext fun j => by
      by_cases hji : j = i
      · subst hji
        have hne_i : w j ≠ w' j := (hdiff j).mpr rfl
        cases hw : w j <;> cases hw' : w' j <;> simp_all <;> rfl
      · have heq_j : w j = w' j := by_contra fun h => hji ((hdiff j).mp h)
        simp [Pi.single_eq_of_ne hji, heq_j, BooleanRing.add_self]
    have hd : hamming74H.mulVec w' + hamming74H.mulVec w = fun k => hamming74H k i := by
      rw [← Matrix.mulVec_add, hadd]
      ext k
      simp [Matrix.mulVec, dotProduct_single]
    funext j
    rw [hd]
    by_cases hji : j = i
    · subst hji
      have hne_i : w j ≠ w' j := (hdiff j).mpr rfl
      cases hw : w j <;> cases hw' : w' j <;> simp_all
    · have hcol : (fun k => hamming74H k j) ≠ fun k => hamming74H k i :=
        fun h => hji (hinj j i h)
      have heq_j : w j = w' j := by_contra fun h => hji ((hdiff j).mp h)
      simp [hcol, heq_j]

private theorem secure_hamming74Sketch : hamming74Sketch.Secure 6 3 := by
  intro W hW
  have hchain := PMF.minEntropy_sub_logb_card_le_averageMinEntropy
    ((hamming74Sketch.jointSketch W).map Prod.swap)
  have hsnd : ((hamming74Sketch.jointSketch W).map Prod.swap).map Prod.snd = W := by
    simp only [SecureSketch.jointSketch, hamming74Sketch, ProbComp.eval_pure, PMF.map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, Prod.snd_swap, PMF.bind_pure]
  have hlog : Real.logb 2 (Fintype.card (BitString 3)) = 3 := by
    have hcard : (Fintype.card (BitString 3) : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hsnd, hlog] at hchain
  linarith

private theorem isAverageCaseExtractor_linearHash71 :
    SecureSketch.IsAverageCaseExtractor
      (fun (w : BitString 7) (x : Fin 1 → BitString 7) => BitString.LinearHash.hash x w)
      3 (1 / 4) := by
  have heps : Real.toNNReal (Real.sqrt (Fintype.card (BitString 1) * (2 : ℝ) ^ (-(3 : ℝ))) / 2) =
      (1 / 4 : ℝ≥0) := by
    have hval : Real.sqrt (Fintype.card (BitString 1) * (2 : ℝ) ^ (-(3 : ℝ))) / 2 =
        (1 / 4 : ℝ) := by
      have hcard : (Fintype.card (BitString 1) : ℝ) = 2 := by simp
      have hpow : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by norm_num
      rw [hcard, hpow, show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hval]
    ext
    simp
  simpa only [heps] using
    SecureSketch.isAverageCaseExtractor_of_isTwoUniversal
      (BitString.LinearHash.isTwoUniversal 7 1) 3

/-- Non-degenerate end-to-end positive witness for Definitions 2.3-2.4 and Lemma 2.5: on
`BitString 7`, pairing the `[7, 4]` Hamming syndrome secure sketch (`|Sketch| = 8`, `t = 1`,
`m = 6`, strict entropy loss `mTilde = 3 < 6`) with binary linear hashing (`BitString.LinearHash`
to `BitString 1`) gives a `CorrectHamming 1` fuzzy extractor that is `StatisticallySecure 6 (1/4)`
(with `1 / 4 < 1 / 2`) and `ComputationallySecureFor` all `6`-sources. Also exercises
`PMF.averageMinEntropy_eq_neg_logb_conditional` on the 8-value syndrome distribution. -/
private example :
    let ext : BitString 7 → (Fin 1 → BitString 7) → BitString 1 :=
      fun w x => BitString.LinearHash.hash x w
    hamming74Sketch.Correct hammingDist 1 ∧
    hamming74Sketch.Secure 6 3 ∧
    SecureSketch.IsAverageCaseExtractor ext 3 (1 / 4) ∧
    (hamming74Sketch.sketchAndExtract ext).CorrectHamming 1 ∧
    (hamming74Sketch.sketchAndExtract ext).StatisticallySecure 6 (1 / 4) ∧
    (1 / 4 : ℝ≥0) < 1 / 2 ∧
    (hamming74Sketch.sketchAndExtract ext).ComputationallySecureFor
      {W : PMF (BitString 7) | 6 ≤ PMF.minEntropy W} (fun _ => True) (1 / 4) ∧
    PMF.averageMinEntropy
        ((hamming74Sketch.jointSketch (PMF.uniformOfFintype (BitString 7))).map Prod.swap) =
      -Real.logb 2 (∑' y : BitString 3,
        ((((hamming74Sketch.jointSketch (PMF.uniformOfFintype (BitString 7))).map Prod.swap).map
          Prod.fst) y).toReal *
        2 ^ (-PMF.minEntropy (PMF.conditionalSnd
          ((hamming74Sketch.jointSketch (PMF.uniformOfFintype (BitString 7))).map Prod.swap) y))) :=
  ⟨correct_hamming74Sketch, secure_hamming74Sketch, isAverageCaseExtractor_linearHash71,
    correct_hamming74Sketch.sketchAndExtract _,
    secure_hamming74Sketch.sketchAndExtract_statisticallySecure
      isAverageCaseExtractor_linearHash71,
    by norm_num,
    secure_hamming74Sketch.sketchAndExtract_computationallySecureFor
      isAverageCaseExtractor_linearHash71 (fun _ => True),
    PMF.averageMinEntropy_eq_neg_logb_conditional _⟩

/-- Infinite-sketch (`Sketch = List Bool`) variant of the `[7, 4]` Hamming syndrome secure sketch,
encoding the 3-bit syndrome into `{0, 1}^* = List Bool`. -/
private def hamming74ListSketch : SecureSketch (BitString 7) (List Bool) where
  sketch w := pure (List.ofFn (hamming74H.mulVec w))
  recover w' s := hamming74Sketch.recover w' (BitString.ofList 3 s)

/-- Witness instantiating `IsAverageCaseExtractor` and Lemma 2.5 on the infinite sketch type
`List Bool` (confirming no `[Finite Sketch]` hypothesis is needed): `hamming74ListSketch` yields
`CorrectHamming 1`, `Secure 6 3`, direct `CloseTo` extraction on `PMF (BitString 7 × List Bool)`,
and end-to-end `StatisticallySecure 6 (1 / 4)`. -/
private example :
    let ext : BitString 7 → (Fin 1 → BitString 7) → BitString 1 :=
      fun w x => BitString.LinearHash.hash x w
    let XY : PMF (BitString 7 × List Bool) :=
      hamming74ListSketch.jointSketch (PMF.uniformOfFintype (BitString 7))
    Infinite (List Bool) ∧
    hamming74ListSketch.Correct hammingDist 1 ∧
    hamming74ListSketch.Secure 6 3 ∧
    CloseTo (SecureSketch.extractorRealLaw ext XY) (SecureSketch.extractorIdealLaw XY)
      (1 / 4 : ℝ≥0) ∧
    (hamming74ListSketch.sketchAndExtract ext).CorrectHamming 1 ∧
    (hamming74ListSketch.sketchAndExtract ext).StatisticallySecure 6 (1 / 4) := by
  intro ext XY
  have hcorr : hamming74ListSketch.Correct hammingDist 1 := by
    intro w w' hdis s hs wHat hwHat
    simp only [hamming74ListSketch, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    subst hs
    simp only [hamming74ListSketch, BitString.ofList_ofFn] at hwHat
    exact correct_hamming74Sketch w w' hdis (hamming74H.mulVec w)
      (by simp [hamming74Sketch]) wHat hwHat
  have hsec : hamming74ListSketch.Secure 6 3 := by
    intro W hW
    have hjoint : (hamming74ListSketch.jointSketch W).map Prod.swap =
        ((hamming74Sketch.jointSketch W).map Prod.swap).map fun p => (List.ofFn p.1, p.2) := by
      simp only [SecureSketch.jointSketch, hamming74ListSketch, hamming74Sketch, ProbComp.eval_pure,
        PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, Prod.swap_prod_mk]
    rw [hjoint, PMF.averageMinEntropy_map_fst_of_injective _ List.ofFn_injective]
    exact secure_hamming74Sketch W hW
  have hunif : (6 : ℝ) ≤ PMF.minEntropy (PMF.uniformOfFintype (BitString 7)) := by
    rw [PMF.minEntropy_uniformOfFintype]
    have hcard : (Fintype.card (BitString 7) : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  exact ⟨inferInstance, hcorr, hsec,
    isAverageCaseExtractor_linearHash71 (List Bool) XY (hsec _ hunif),
    hcorr.sketchAndExtract ext,
    hsec.sketchAndExtract_statisticallySecure isAverageCaseExtractor_linearHash71⟩

/-! ### Average-case decoder correctness is satisfiable -/

/-- A decoder for one error-free LWE sample over `ZMod 5`: it returns `(A 0 0)⁻¹ * c 0` when
`A 0 0 ≠ 0` and gives up on the zero matrix, where `c = A s` does not depend on `s`. -/
def unitDecoder (A : Matrix (Fin 1) (Fin 1) (ZMod 5)) (c : Fin 1 → ZMod 5) :
    ProbComp (Option (Fin 1 → ZMod 5)) :=
  return if A 0 0 = 0 then none else some fun _ => (A 0 0)⁻¹ * c 0

/-- `unitDecoder` fails only on the zero matrix, which a uniform `1 × 1` matrix over `ZMod 5`
hits with probability `1 / 5`. So `DecoderCorrectWithError` holds with `δ = 1 / 5 < 1` at
`n = 1`, `q = 5`, parameters where no decoder is correct for every matrix. -/
theorem decoderCorrectWithError_unitDecoder : DecoderCorrectWithError unitDecoder 0 (1 / 5) := by
  intro s e he
  obtain rfl : e = 0 := hammingNorm_eq_zero.mp (Nat.le_zero.mp he)
  rw [← ENNReal.coe_le_coe, Game.failProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [decodeGame, decodeCheck, unitDecoder, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind]
  -- The failure probability is the probability that the negated success test accepts.
  have hflip (E : Matrix (Fin 1) (Fin 1) (ZMod 5) → Bool) :
      ((PMF.uniformOfFintype _).bind fun A => PMF.pure (E A)) false =
        ((PMF.uniformOfFintype _).bind fun A => PMF.pure (!E A)) true := by
    simp only [PMF.bind_apply, PMF.pure_apply]
    congr 1 with A
    cases E A <;> simp
  rw [hflip]
  refine (Cslib.Probability.PMF.uniformOfFintype_bind_pure_apply_true_le ?_).trans ?_
  · -- Decoding fails only on the zero matrix.
    refine (Set.subsingleton_singleton (a := (0 : Matrix (Fin 1) (Fin 1) (ZMod 5)))).anti
      fun A hA => ?_
    rw [Set.mem_singleton_iff]
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    by_contra h0
    rw [Matrix.zero_apply] at h0
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hs : (fun _ : Fin 1 => (A 0 0)⁻¹ * A.mulVec s 0) = s := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      exact inv_mul_cancel_left₀ h0 _
    simp [h0, hs] at hA
  · have hcard : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 5)) = 5 := rfl
    rw [hcard, Nat.cast_ofNat, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-- Non-trivial reproduction correctness for `lweFuzzyExtractor` at `m = 1, k = 1, l = 0, q = 5`
via `correctHammingWithError_decodeThenExtract_of_decoderCorrectWithError` on `unitDecoder`
(`δ = 1 / 5`). -/
example : (lweFuzzyExtractor 1 1 0 5 unitDecoder).CorrectHammingWithError 0 (1 / 5) :=
  correctHammingWithError_decodeThenExtract_of_decoderCorrectWithError
    decoderCorrectWithError_unitDecoder _

/-! ### Concrete decode-then-extract security (Construction 4.1) -/

/-- Concrete instantiation of `decodeThenExtract` on `m = 3, n = 2, q = 5` with the additive
extractor `fun s x => s + x`: on a uniform source `W`, every distinguisher has advantage `0`. -/
theorem securityAdvantage_decodeThenExtract_concrete_zero
    (decode : Matrix (Fin 3) (Fin 2) (ZMod 5) → (Fin 3 → ZMod 5) →
      ProbComp (Option (Fin 2 → ZMod 5)))
    (D : (Fin 2 → ZMod 5) → DecodeHelper 3 2 5 (Fin 2 → ZMod 5) → Experiment) :
    (decodeThenExtract 3 2 5 decode (fun (s x : Fin 2 → ZMod 5) => s + x)).securityAdvantage
        (PMF.uniformOfFintype (Fin 3 → ZMod 5)) D = 0 :=
  securityAdvantage_decodeThenExtract_add_uniform_eq_zero 3 2 5 decode D

/-- Construction 4.1 at `m = 4, k = 1, l = 1, q = 7`: for every source and distinguisher, the
advantage is at most the sum of two dimension-`1` decisional LWE advantages. -/
example
    (decode : Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7) → (Fin 4 → ZMod 7) →
      ProbComp (Option (Fin (1 + 1) → ZMod 7)))
    (W : PMF (Fin 4 → ZMod 7))
    (D : (Fin 1 → ZMod 7) → DecodeHelper 4 (1 + 1) 7 Unit → Experiment) :
    (lweFuzzyExtractor 4 1 1 7 decode).securityAdvantage W D ≤
      LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod 7)) W (hardcoreKeyReduction D) +
        LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod 7)) W (hardcoreUniformReduction D) :=
  securityAdvantage_lweFuzzyExtractor_le decode W D

/-- With a uniform error distribution, the decisional LWE advantage of every distinguisher is `0`:
`A s + e` is uniform and independent of `(A, s)`. -/
theorem lweAdvantage_uniform_error_eq_zero
    (B : Matrix (Fin 4) (Fin 1) (ZMod 7) → (Fin 4 → ZMod 7) → Experiment) :
    LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod 7))
      (PMF.uniformOfFintype (Fin 4 → ZMod 7)) B = 0 :=
  LWE.advantage_uniform_error_eq_zero _ B

/-- For the uniform source, both LWE advantages in `securityAdvantage_lweFuzzyExtractor_le` vanish,
so Construction 4.1 is `0`-secure for it against every distinguisher. -/
example
    (decode : Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7) → (Fin 4 → ZMod 7) →
      ProbComp (Option (Fin (1 + 1) → ZMod 7))) :
    (lweFuzzyExtractor 4 1 1 7 decode).ComputationallySecureFor
      {PMF.uniformOfFintype (Fin 4 → ZMod 7)} (fun _ => True) 0 := by
  intro W hW D _
  rw [Set.mem_singleton_iff] at hW
  subst hW
  simpa only [lweAdvantage_uniform_error_eq_zero, add_zero] using
    securityAdvantage_lweFuzzyExtractor_le decode (PMF.uniformOfFintype (Fin 4 → ZMod 7)) D

/-! ### Asymptotic security: the premise is satisfiable -/

/-- With uniform errors, `DecisionLWEWithErrors` holds for all dimensions: `A s + e` is uniform and
independent of `(A, s)`, so the real and random games coincide. -/
theorem decisionLWEWithErrors_uniform (n m w : ℕ → ℕ) :
    DecisionLWEWithErrors n m w fun κ => PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ)) := by
  intro D _
  simp only [LWE.realGame_uniform_error_eq_randomGame, Game.advantage_self]
  exact negligible_zero

open Turing.MultiTapeTM in
/-- The asymptotic step applies to the family with `κ` samples, key length `κ`, `κ` further
secret coordinates and modulus `2`, on the uniform source. -/
example (decode : (κ : ℕ) → Matrix (Fin κ) (Fin (κ + κ)) (ZMod (2 ^ 1)) →
      (Fin κ → ZMod (2 ^ 1)) → ProbComp (Option (Fin (κ + κ) → ZMod (2 ^ 1)))) :
    ComputationallySecure (fun κ => lweFuzzyExtractor κ κ κ (2 ^ 1) (decode κ))
      {fun κ => PMF.uniformOfFintype (Fin κ → ZMod (2 ^ 1))}
      (LWEFamily.Distinguisher.IsPPT (m := id) (k := id) (l := id) (w := fun _ => 1)) :=
  computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors (m := id) (k := id) (l := id)
    (w := fun _ => 1) ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) decode (by
      rintro _ rfl
      exact decisionLWEWithErrors_uniform id id fun _ => 1)

open Turing.MultiTapeTM in
/-- On the source whose coordinates are independent draws from `noise κ`, the premise is
`DecisionLWE l m w noise`, the form of the assumption used by the Regev and GSW schemes. -/
example {m k l w : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary) (hl : ComputableInPolyTime l encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) (hLWE : DecisionLWE l m w noise) :
    ComputationallySecure (fun κ => lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
      {fun κ => PMF.pi fun _ : Fin (m κ) => noise κ} LWEFamily.Distinguisher.IsPPT :=
  computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors hm hk hl hw decode (by
    rintro _ rfl
    exact (decisionLWE_iff_decisionLWEWithErrors l m w noise).mp hLWE)

/-! ### Separating fixture: reproducible for all `t`, but insecure -/

/-- A fuzzy extractor on `Bool` that outputs `(w, w)`: `Rep` ignores `w'` and returns the helper
bit `p = w`, so reproduction succeeds for every distance threshold `t`, but the helper leaks the
key completely. -/
def revealingFuzzyExtractor : FuzzyExtractor Bool Bool Bool where
  gen w := return (w, w)
  rep _ p := return p

/-- `revealingFuzzyExtractor` is zero-error correct for every distance function `dis` and every
threshold `t`. -/
theorem correct_revealingFuzzyExtractor (dis : Bool → Bool → ℕ) (t : ℕ) :
    revealingFuzzyExtractor.Correct dis t := by
  intro w w' _ r p hrp r' hr'
  simp only [revealingFuzzyExtractor, ProbComp.eval_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hrp hr'
  rw [hr', hrp.2, hrp.1]

/-- The equality distinguisher on `Bool` keys and helpers, testing whether the key equals the
helper bit. -/
def eqBitDistinguisher (r p : Bool) : Experiment :=
  pure (decide (r = p))

/-- On a uniform 1-bit source, `revealingFuzzyExtractor` has distinguishing advantage `1 / 2`
against `eqBitDistinguisher`. -/
theorem securityAdvantage_revealingFuzzyExtractor :
    revealingFuzzyExtractor.securityAdvantage (PMF.uniformOfFintype Bool) eqBitDistinguisher =
      (1 : ℝ≥0) / 2 := by
  simp only [FuzzyExtractor.securityAdvantage, FuzzyExtractor.realGame_eq_bind,
    FuzzyExtractor.idealGame_eq_bind, FuzzyExtractor.realDistribution,
    FuzzyExtractor.idealDistribution, revealingFuzzyExtractor, eqBitDistinguisher,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, decide_true, PMF.bind_const,
    Game.advantage, Game.succProbability, PMF.pure_apply_self,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, tsum_bool,
    Bool.true_eq_false, decide_false, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
    mul_zero, mul_one, add_zero, zero_add]
  norm_num [NNReal.nnDist_eq]
  rw [ENNReal.toNNReal_add] <;>
    norm_num [ENNReal.toNNReal_add, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat, ENNReal.mul_eq_top, ENNReal.inv_eq_top]
  norm_num [NNReal.sub_def, Real.toNNReal_div]
  rw [Real.toNNReal_of_nonpos (by norm_num)]
  positivity

/-- Identity-leaking secure sketch on `Bool`: `sketch` outputs `w` in the clear and `recover`
ignores `w'` and returns the sketch `s = w`. -/
private def revealingSecureSketch : SecureSketch Bool Bool where
  sketch w := pure w
  recover _ s := pure s

/-- Negative witness rejecting the identity-leaking sketch `revealingSecureSketch` under
Definition 2.3 item 4: it is zero-error correct for every `dis` and `t`, yet fails
`Secure m mTilde` for every `m ≤ 1` and `0 < mTilde`. -/
private example :
    (∀ (dis : Bool → Bool → ℕ) (t : ℕ), revealingSecureSketch.Correct dis t) ∧
    (∀ {m mTilde : ℝ}, m ≤ 1 → 0 < mTilde → ¬ revealingSecureSketch.Secure m mTilde) := by
  refine ⟨?_, ?_⟩
  · intro dis t w w' _ s hs wHat hwHat
    simp only [revealingSecureSketch, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs hwHat
    rw [hwHat, hs]
  · intro m mTilde hm hmTilde hsec
    have hW : m ≤ PMF.minEntropy (PMF.uniformOfFintype Bool) := by
      rw [PMF.minEntropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num)]
      exact hm
    have hjoint : (revealingSecureSketch.jointSketch (PMF.uniformOfFintype Bool)).map Prod.swap =
        (PMF.uniformOfFintype Bool).map fun w => (w, w) := by
      simp only [SecureSketch.jointSketch, revealingSecureSketch, ProbComp.eval_pure, PMF.map,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, Prod.swap_prod_mk]
    have hle := hsec (PMF.uniformOfFintype Bool) hW
    rw [hjoint, PMF.averageMinEntropy_map_diag] at hle
    linarith

/-- Negative witness rejecting the unseeded identity map `ext w _ := w` under Definition 2.4 using
a genuine non-constant `Bool`-indexed mixture `XY : PMF (Bool × Bool)`: conditioned on `s = false`,
`W` is `true` with probability `3 / 4`, and conditioned on `s = true`, `W` is `false` with
probability `3 / 4` (uniform `S` and uniform marginal `W`, with `H̃_∞(W | S) ≥ 1 / 3`), while the
joint parity test `fun rp => xor rp.1 rp.2.sketch` achieves advantage `1 / 4`, refuting
`IsAverageCaseExtractor ext (1 / 3) ε` for every `ε < 1 / 4`. -/
private example {ε : ℝ≥0} (hε : ε < 1 / 4) :
    ¬ SecureSketch.IsAverageCaseExtractor (fun (w : Bool) (_ : Unit) => w) (1 / 3) ε := by
  intro hext
  let W : PMF Bool := (PMF.uniformOfFintype (Fin 4)).map fun i => decide (i ≠ 0)
  have hWval (b : Bool) : (W b).toReal = if b then 3 / 4 else 1 / 4 := by
    simp only [W, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
      Fin.sum_univ_four]
    cases b <;> norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.inv_eq_top]
  let XY : PMF (Bool × Bool) :=
    (PMF.uniformOfFintype Bool).bind fun s => W.map fun b => (xor s b, s)
  have hEnt : (1 / 3 : ℝ) ≤ PMF.averageMinEntropy (XY.map Prod.swap) := by
    have hswap : XY.map Prod.swap =
        (PMF.uniformOfFintype Bool).bind fun s => (W.map (xor s)).map (s, ·) := by
      simp only [XY, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.swap_prod_mk]
    rw [hswap, PMF.le_averageMinEntropy_iff, tsum_bool]
    have hpow : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
      norm_num
    have hslice (s : Bool) : (⨆ w : Bool,
        (((PMF.uniformOfFintype Bool).bind fun s' =>
          (W.map (xor s')).map (s', ·)) (s, w)).toReal) ≤ 3 / 8 := by
      refine ciSup_le fun w => ?_
      have hmap : (W.map (xor s)) w = W (xor s w) := by
        rw [PMF.map_apply, tsum_bool]
        cases s <;> cases w <;> simp
      rw [PMF.bind_map_prodMk_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, hmap, hWval]
      split_ifs <;> norm_num
    linarith [hslice false, hslice true]
  let test : Bool × SketchHelper Bool Unit → Bool := fun rp => xor rp.1 rp.2.sketch
  have hadv := Game.advantage_map_le_of_closeTo (hext Bool XY hEnt) test
  have hreal : (SecureSketch.extractorRealLaw (fun (w : Bool) (_ : Unit) => w) XY).map test =
      W := by
    have hxor (s b : Bool) : xor (xor s b) s = b := by cases s <;> cases b <;> rfl
    simp only [SecureSketch.extractorRealLaw, XY, test, PMF.map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const, Function.comp_def,
      hxor, PMF.bind_pure]
  have hideal : (SecureSketch.extractorIdealLaw (Seed := Unit) (Key := Bool) XY).map test =
      PMF.uniformOfFintype Bool := by
    have hxor_u (s : Bool) :
        ((PMF.uniformOfFintype Bool).bind fun u => PMF.pure (xor u s)) =
          PMF.uniformOfFintype Bool := by
      ext b
      simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
        tsum_bool]
      cases s <;> cases b <;> simp
    simp only [SecureSketch.extractorIdealLaw, XY, test, PMF.map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hxor_u,
      PMF.bind_const]
  rw [hreal, hideal, ← NNReal.coe_le_coe, Game.coe_advantage, Game.succProbability,
    Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal,
    hWval true, ite_eq_left rfl, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hadv
  have hlt : (ε : ℝ) < 1 / 4 := by exact_mod_cast hε
  norm_num at hadv
  linarith

/-- Negative witness rejecting the composed `revealingSecureSketch.sketchAndExtract (fun w _ => w)`
under `StatisticallySecure`: the distinguisher `fun r p => pure (decide (r = p.sketch))` achieves
advantage `1 / 2` on the uniform 1-bit source, refuting `StatisticallySecure 1 ε` for `ε < 1 / 2`.
-/
private example {ε : ℝ≥0} (hε : ε < 1 / 2) :
    ¬ (revealingSecureSketch.sketchAndExtract
      (fun (w : Bool) (_ : Unit) => w)).StatisticallySecure 1 ε := by
  intro hstat
  have hcomp := hstat.computationallySecureFor (fun _ => True)
  have hW : (1 : ℝ) ≤ PMF.minEntropy (PMF.uniformOfFintype Bool) := by
    rw [PMF.minEntropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num)]
  let D : Bool → SketchHelper Bool Unit → Experiment := fun r p => pure (decide (r = p.sketch))
  have hle := hcomp (PMF.uniformOfFintype Bool) hW D trivial
  have heq : (revealingSecureSketch.sketchAndExtract
      (fun (w : Bool) (_ : Unit) => w)).securityAdvantage (PMF.uniformOfFintype Bool) D =
      revealingFuzzyExtractor.securityAdvantage (PMF.uniformOfFintype Bool) eqBitDistinguisher := by
    simp only [FuzzyExtractor.securityAdvantage, FuzzyExtractor.realGame_eq_bind,
      FuzzyExtractor.idealGame_eq_bind, FuzzyExtractor.realDistribution,
      FuzzyExtractor.idealDistribution, SecureSketch.sketchAndExtract, revealingSecureSketch,
      revealingFuzzyExtractor, D, eqBitDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_const]
    congr 2
    funext a
    rw [show PMF.uniformOfFintype Unit = PMF.pure () from PMF.ext fun _ => by simp, PMF.pure_bind]
  rw [heq, securityAdvantage_revealingFuzzyExtractor] at hle
  exact (not_le_of_gt hε) hle

/-! ### Reusable fuzzy extractors: shift clamping, common-matrix FMR, and strong attack -/

/-- Concrete verification of `clampShift`: a shift of Hamming weight `2` is zeroed out when the
allowed budget is `t = 1`, whereas a shift of Hamming weight `1` is preserved. -/
example : clampShift 1 ![(1 : ZMod 5), 2, 0] = 0 := by
  decide

example : clampShift 1 ![(0 : ZMod 5), 2, 0] = ![(0 : ZMod 5), 2, 0] := by
  decide

/-- Every decoder fails with probability at most `1`, so `DecoderCorrectWithError decode t 1`
holds at all parameters; the decoder-relative setup-correctness steps therefore apply to every
decoder with error term `1`. -/
theorem decoderCorrectWithError_one {m n q : ℕ} [NeZero q]
    (decode : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) →
      ProbComp (Option (Fin n → ZMod q))) (t : ℕ) :
    DecoderCorrectWithError decode t 1 := fun s e _ => by
  rw [Game.failProbability_eq]
  exact tsub_le_self

/-- The decoder-relative setup-correctness step for the common-matrix scheme at
`m = 4, k = 1, l = 1, q = 7`, with a decoder hypothesis that every decoder meets (`δ = 1`). -/
example
    (decode : Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7) → (Fin 4 → ZMod 7) →
      ProbComp (Option (Fin (1 + 1) → ZMod 7))) (t : ℕ) :
    SetupCorrectHammingWithError (ProbComp.uniform (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7)))
      (commonMatrixFuzzyExtractor 4 1 1 7 decode) t 1 :=
  setupCorrect_commonMatrixFuzzyExtractor_of_decoderCorrectWithError
    (decoderCorrectWithError_one decode t)

/-- By the Theorem 1 reduction bound (`weakReuseAdvantage_commonMatrixFuzzyExtractor_le`), on a
uniform source at `m = 4, k = 1, l = 1, q = 7`, every weak-reusability adversary has advantage `0`
against the common-matrix scheme, for every error bound `t`. -/
example
    (decode : Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7) → (Fin 4 → ZMod 7) →
      ProbComp (Option (Fin (1 + 1) → ZMod 7)))
    (t : ℕ) (St : Type)
    (adv : WeakReuseAdversary (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7)) 4 7
      (Fin 1 → ZMod 7) (Fin 4 → ZMod 7) St) :
    weakReuseAdvantage (ProbComp.uniform (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 7)))
      (commonMatrixFuzzyExtractor 4 1 1 7 decode)
      (PMF.uniformOfFintype (Fin 4 → ZMod 7)) t adv = 0 := by
  have h := weakReuseAdvantage_commonMatrixFuzzyExtractor_le decode
    (PMF.uniformOfFintype (Fin 4 → ZMod 7)) t adv
  rw [lweAdvantage_uniform_error_eq_zero, lweAdvantage_uniform_error_eq_zero, add_zero] at h
  exact le_antisymm h zero_le

/-- Concrete instantiation of the Section 3.3 strong-reusability attack at
`m = 3, k = 1, l = 1, q = 5`: if the decoder fails with probability at most `δ` on error `0`, the
1-query attack has strong-reuse advantage at least `1 - δ - 1 / 5`. -/
example
    (decode : Matrix (Fin 3) (Fin (1 + 1)) (ZMod 5) → (Fin 3 → ZMod 5) →
      ProbComp (Option (Fin (1 + 1) → ZMod 5)))
    (δ : ℝ≥0) (hdec : DecoderCorrectWithError decode 0 δ) (W : PMF (Fin 3 → ZMod 5)) :
    1 - (δ : ℝ) - 1 / 5 ≤
      strongReuseAdvantage (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 1)) (ZMod 5)))
        (commonMatrixFuzzyExtractor 3 1 1 5 decode) W 0 (commonMatrixStrongAttack decode) := by
  simpa using strongReuseAdvantage_commonMatrixStrongAttack_ge hdec W 0

/-- Non-trivial correctness for the common-matrix scheme at `m = 1, k = 1, l = 0, q = 5`: with
`unitDecoder` (`δ = 1 / 5`), reproduction from an identical reading fails with probability at most
`1 / 5`, averaged over the common matrix. -/
example : SetupCorrectHammingWithError (ProbComp.uniform (Matrix (Fin 1) (Fin (1 + 0)) (ZMod 5)))
    (commonMatrixFuzzyExtractor 1 1 0 5 unitDecoder) 0 (1 / 5) :=
  setupCorrect_commonMatrixFuzzyExtractor_of_decoderCorrectWithError
    decoderCorrectWithError_unitDecoder

/-- The Section 3.3 attack bound end to end, at `m = 1, k = 1, l = 0, q = 5` with `unitDecoder`
(`δ = 1 / 5 < 1 - 1 / q ^ k = 4 / 5`): on every source, the 1-query attack has strong-reuse
advantage at least `1 - 1 / 5 - 1 / 5 = 3 / 5`. -/
example (W : PMF (Fin 1 → ZMod 5)) :
    (3 / 5 : ℝ) ≤
      strongReuseAdvantage (ProbComp.uniform (Matrix (Fin 1) (Fin (1 + 0)) (ZMod 5)))
        (commonMatrixFuzzyExtractor 1 1 0 5 unitDecoder) W 0
        (commonMatrixStrongAttack unitDecoder) := by
  refine le_trans (le_of_eq ?_) (strongReuseAdvantage_commonMatrixStrongAttack_ge (k := 1)
    (l := 0) decoderCorrectWithError_unitDecoder W 0)
  push_cast
  norm_num

/-! ### Section 5 encryption-based strongly reusable fuzzy extractor -/

/-- Concrete verification of half-modulus encoding and `[3q / 8, 5q / 8]` threshold decoding
modulo `q = 16`: `encodeHalfBit 16 true = 8`, noisy residues `6, 7, 8, 9, 10` decode to `true`,
and noisy residues `15, 0, 1, 2` decode to `false`. -/
example : encodeHalfBit 16 true = (8 : ZMod 16) := by
  decide

example : decodeThresholdBit 16 (7 : ZMod 16) = true := by
  decide

example : decodeThresholdBit 16 (15 : ZMod 16) = false := by
  decide

/-- Concrete round-trip of `symDecrypt` on a 2-bit key modulo `q = 16` with error
`![1, -1]` (each coordinate satisfies `8 * |e_i| + 4 = 12 ≤ 16`). -/
example (s : Fin 2 → ZMod 16) (B : Matrix (Fin 2) (Fin 2) (ZMod 16)) (r : Fin 2 → Bool) :
    symDecrypt s B (B.mulVec s + ![(1 : ZMod 16), (-1 : ZMod 16)] + encodeHalfBits 16 r) = r := by
  apply symDecrypt_symEncrypt_eq
  intro i
  fin_cases i <;> decide

/-- Concrete strong-reusability bound for `lweEncryptFuzzyExtractor` at
`m = 4, n = 2, l = 2, q = 16`: the strong-reusability advantage of an adversary making at most `Q`
shift queries is bounded by two decisional LWE advantages with `4 + (Q + 1) * 2` rows. -/
example
    (E : ProbComp (Fin 2 → ZMod 16))
    (decode : Matrix (Fin 4) (Fin 2) (ZMod 16) → (Fin 4 → ZMod 16) →
      ProbComp (Option (Fin 2 → ZMod 16)))
    (W : PMF (Fin 4 → ZMod 16)) (t Q : ℕ) (St : Type)
    (adv : StrongReuseAdversary (Matrix (Fin 4) (Fin 2) (ZMod 16)) 4 16
      (Fin 2 → Bool) (EncryptHelper 4 2 2 16) St)
    (hQ : ∀ A pStar, ProbOracleComp.IsQueryBounded (adv.query A pStar) Q) :
    strongReuseAdvantage (ProbComp.uniform (Matrix (Fin 4) (Fin 2) (ZMod 16)))
      (lweEncryptFuzzyExtractor 4 2 2 16 E decode) W t adv ≤
      LWE.advantage (PMF.uniformOfFintype (Fin 2 → ZMod 16))
        (encryptLWEErrorLaw W (ProbComp.eval E) Q) (encryptRealReduction t Q adv) +
      LWE.advantage (PMF.uniformOfFintype (Fin 2 → ZMod 16))
        (encryptLWEErrorLaw W (ProbComp.eval E) Q) (encryptIdealReduction t Q adv) :=
  strongReuseAdvantage_lweEncryptFuzzyExtractor_le E decode W t Q adv hQ

/-! ### Section 5: the hypotheses are satisfiable and the bound can be attained -/

/-- Both hypotheses of the Section 5 decoder-relative setup-correctness step hold at
`m = 4, n = 2, l = 2, q = 16` for the zero encryption error and every decoder (with `δ = 1`). -/
example
    (decode : Matrix (Fin 4) (Fin 2) (ZMod 16) → (Fin 4 → ZMod 16) →
      ProbComp (Option (Fin 2 → ZMod 16))) (t : ℕ) :
    SetupCorrectHammingWithError (ProbComp.uniform (Matrix (Fin 4) (Fin 2) (ZMod 16)))
      (lweEncryptFuzzyExtractor 4 2 2 16 (return 0) decode) t 1 := by
  refine setupCorrect_lweEncryptFuzzyExtractor_of_decoderCorrectWithError
    (decoderCorrectWithError_one decode t) ?_
  intro e he i
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at he
  subst he
  simp

/-- Non-trivial Section 5 correctness at `m = 1, n = 1, l = 1, q = 5`: with `unitDecoder`
(`δ = 1 / 5`) and the zero encryption error, reproduction from an identical reading fails with
probability at most `1 / 5`, averaged over the public matrix. -/
example : SetupCorrectHammingWithError (ProbComp.uniform (Matrix (Fin 1) (Fin 1) (ZMod 5)))
    (lweEncryptFuzzyExtractor 1 1 1 5 (return 0) unitDecoder) 0 (1 / 5) := by
  refine setupCorrect_lweEncryptFuzzyExtractor_of_decoderCorrectWithError
    decoderCorrectWithError_unitDecoder ?_
  intro e he i
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at he
  subst he
  simp

/-- With a uniform source and uniform encryption errors, both LWE advantages in
`strongReuseAdvantage_lweEncryptFuzzyExtractor_le` vanish, so every strong-reusability adversary
making at most `Q` shift queries has advantage exactly `0`: the bound is attained, not vacuous. -/
example
    (decode : Matrix (Fin 4) (Fin 2) (ZMod 16) → (Fin 4 → ZMod 16) →
      ProbComp (Option (Fin 2 → ZMod 16)))
    (t Q : ℕ) (St : Type)
    (adv : StrongReuseAdversary (Matrix (Fin 4) (Fin 2) (ZMod 16)) 4 16
      (Fin 2 → Bool) (EncryptHelper 4 2 2 16) St)
    (hQ : ∀ A pStar, ProbOracleComp.IsQueryBounded (adv.query A pStar) Q) :
    strongReuseAdvantage (ProbComp.uniform (Matrix (Fin 4) (Fin 2) (ZMod 16)))
      (lweEncryptFuzzyExtractor 4 2 2 16 (ProbComp.uniform (Fin 2 → ZMod 16)) decode)
      (PMF.uniformOfFintype (Fin 4 → ZMod 16)) t adv = 0 := by
  have h := strongReuseAdvantage_lweEncryptFuzzyExtractor_le
    (ProbComp.uniform (Fin 2 → ZMod 16)) decode (PMF.uniformOfFintype (Fin 4 → ZMod 16)) t Q adv
    hQ
  have hlaw : encryptLWEErrorLaw (PMF.uniformOfFintype (Fin 4 → ZMod 16))
      (PMF.uniformOfFintype (Fin 2 → ZMod 16)) Q =
        PMF.uniformOfFintype (Fin (4 + (Q + 1) * 2) → ZMod 16) := by
    simpa only [Probability.PMF.pi_uniformOfFintype] using
      encryptLWEErrorLaw_pi (m := 4) (l := 2) (PMF.uniformOfFintype (ZMod 16)) Q
  rw [ProbComp.eval_uniform, hlaw, LWE.advantage_uniform_error_eq_zero,
    LWE.advantage_uniform_error_eq_zero, add_zero] at h
  exact le_antisymm h zero_le

/-! ### A client of weak reusability -/

/-- A word reusability adversary that sends one shift request, the word of `κ` ones, keeps the
first `κ` bits of the reply as its state, and guesses the first bit of that state. At `κ` samples
and modulus `2 ^ 1`, the request is the word of the all-ones shift, of Hamming weight `κ`, and the
reply is the `κ`-bit word of a helper. -/
def oneShiftReuseAdversary : WordReuseAdversary where
  query κ _ := List.take κ <$> ProbOracleComp.query ((), List.replicate κ true)
  guess _ state _ := pure (state.headD false)

/-- At `κ` samples and modulus `2 ^ 1`, `shiftCodec` decodes the request of
`oneShiftReuseAdversary` to the all-ones shift. -/
example (κ : ℕ) :
    (shiftCodec κ 1 (LWEFamily.encVector κ 1)).decodeQuery ((), List.replicate κ true) =
      some fun _ => 1 := by
  rw [OracleCodec.decodeQuery_eq_some_iff]
  have hone : (1 : ZMod (2 ^ 1)).val = 1 := rfl
  simp [shiftCodec, LWEFamily.keyWord, Cslib.Matrix.toBinary_eq, hone]

open Turing.MultiTapeTM in
/-- The admitted class of `weaklyReusable_commonMatrixFuzzyExtractor` is inhabited:
`oneShiftReuseAdversary` is uniform strict oracle PPT. -/
theorem isPPT_oneShiftReuseAdversary : oneShiftReuseAdversary.IsPPT where
  query := by
    have hreq : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
        (encProd encUnary encBits) encBits := by fun_prop
    have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encProd encUnary encBits) encUnary := by fun_prop
    exact (IsOraclePPTOn.query_take () hreq hlim).isOraclePPT
  guess := by
    have hguess : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.headD false)
        (encProd encUnary (encProd encBits encBits)) encBool := by fun_prop
    exact hguess.isPPTOn

open Turing.MultiTapeTM in
/-- A client of `weaklyReusable_commonMatrixFuzzyExtractor` at `κ` samples, key length `κ`, `κ`
further secret coordinates, modulus `2 ^ 1` and shift bound `κ`: if the FMR family is secure on
`sources`, then `oneShiftReuseAdversary` has negligible weak-reusability advantage on each of
them. -/
example (decode : (κ : ℕ) → Matrix (Fin κ) (Fin (κ + κ)) (ZMod (2 ^ 1)) →
      (Fin κ → ZMod (2 ^ 1)) → ProbComp (Option (Fin (κ + κ) → ZMod (2 ^ 1))))
    {sources : Set ((κ : ℕ) → PMF (Fin κ → ZMod (2 ^ 1)))}
    (hFMR : ComputationallySecure (fun κ => lweFuzzyExtractor κ κ κ (2 ^ 1) (decode κ)) sources
      (LWEFamily.Distinguisher.IsPPT (m := id) (k := id) (l := id) (w := fun _ => 1)))
    {source : (κ : ℕ) → PMF (Fin κ → ZMod (2 ^ 1))} (hsource : source ∈ sources) :
    Negligible fun κ => weakReuseAdvantage
      (ProbComp.uniform (Matrix (Fin κ) (Fin (κ + κ)) (ZMod (2 ^ 1))))
      (commonMatrixFuzzyExtractor κ κ κ (2 ^ 1) (decode κ)) (source κ) κ
      (oneShiftReuseAdversary.toReuseAdversary κ 1 (LWEFamily.encView κ (κ + κ) 1)
        (LWEFamily.encVector κ 1) (LWEFamily.encVector κ 1) κ) :=
  weaklyReusable_commonMatrixFuzzyExtractor (m := id) (k := id) (l := id) (w := fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) ComputableInPolyTime.id' decode hFMR source hsource
    oneShiftReuseAdversary isPPT_oneShiftReuseAdversary

open Turing.MultiTapeTM in
/-- A client of `stronglyReusable_lweEncryptFuzzyExtractor` at `κ` samples, secret coordinates and
key bits, modulus `2 ^ 1`, shift bound `1`, uniform noise and query bound `1`: the `DecisionLWE`
premise holds unconditionally for uniform noise, and `oneShiftReuseAdversary` makes one shift
query, so its strong-reusability advantage is negligible. -/
example (decode : (κ : ℕ) → Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1)) → (Fin κ → ZMod (2 ^ 1)) →
      ProbComp (Option (Fin κ → ZMod (2 ^ 1)))) :
    Negligible fun κ => strongReuseAdvantage
      (ProbComp.uniform (Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1))))
      (lweEncryptFuzzyExtractor κ κ κ (2 ^ 1) (ProbComp.uniform (Fin κ → ZMod (2 ^ 1))) (decode κ))
      (Probability.PMF.pi fun _ : Fin κ => PMF.uniformOfFintype (ZMod (2 ^ 1))) 1
      (oneShiftReuseAdversary.toReuseAdversary κ 1
        (encProd (Cslib.Matrix.encBinary κ κ 1) (encEncryptHelper κ κ κ 1))
        (encProd (encEncryptHelper κ κ κ 1) (encBitString κ)) (encBitString κ) κ) :=
  stronglyReusable_lweEncryptFuzzyExtractor (m := id) (n := id) (l := id) (w := fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) (fun _ => 1)
    (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
    (fun κ => ProbComp.uniform (Fin κ → ZMod (2 ^ 1)))
    (fun _ => by rw [Probability.PMF.pi_uniformOfFintype]; exact ProbComp.eval_uniform _) decode
    (by
      have h := decisionLWEWithErrors_uniform id (fun κ => id κ + (1 + 1) * id κ) fun _ => 1
      rwa [DecisionLWE, funext fun κ => Probability.PMF.pi_uniformOfFintype])
    _ (Set.mem_singleton _) oneShiftReuseAdversary
    ⟨isPPT_oneShiftReuseAdversary, fun _ _ _ =>
      OracleCodec.isQueryBounded_adapt _
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))⟩

/-! ### Malformed-query, off-view scaling, and all-PPT witnesses for Section 5 -/

/-- A word reusability adversary that sends one malformed request of length `κ + 1` (decoded to
`none` by `shiftCodec κ 1`) followed by one valid shift request of length `κ`. -/
private def malformedPlusOneShiftAdversary : WordReuseAdversary where
  query κ _ := do
    let _ ← List.take 0 <$> ProbOracleComp.query ((), List.replicate (κ + 1) false)
    List.take κ <$> ProbOracleComp.query ((), List.replicate κ true)
  guess _ state _ := pure (state.headD false)

open Turing.MultiTapeTM in
private theorem isPPT_malformedPlusOneShiftAdversary : malformedPlusOneShiftAdversary.IsPPT where
  query := by
    have hmal : IsOraclePPTOn (encProd encUnary encBits) encBits
        (fun p : ℕ × List Bool =>
          List.take 0 <$> ProbOracleComp.query ((), List.replicate (p.1 + 1) false)) :=
      IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
    have hval : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
        (fun p : (ℕ × List Bool) × List Bool =>
          List.take p.1.1 <$> ProbOracleComp.query ((), List.replicate p.1.1 true)) :=
      IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
    exact (hmal.bind_with hval).isOraclePPT
  guess := isPPT_oneShiftReuseAdversary.guess

private theorem isQueryBounded_typed_malformedPlusOneShiftAdversary (κ : ℕ)
    (M : Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1))) (pStar : EncryptHelper κ κ κ (2 ^ 1)) :
    ((LWEFamily.typedAdversary id id id (fun _ => 1) malformedPlusOneShiftAdversary κ).query
      M pStar).IsQueryBounded 1 := by
  simp only [LWEFamily.typedAdversary, WordReuseAdversary.toReuseAdversary,
    malformedPlusOneShiftAdversary, id_eq, OracleCodec.adapt_bind]
  have hnone : (shiftCodec κ 1
      (Turing.MultiTapeTM.encProd (encEncryptHelper κ κ κ 1)
        (Turing.MultiTapeTM.encBitString κ))).decodeQuery
      ((), List.replicate (κ + 1) false) = none := by
    simp only [shiftCodec, List.length_replicate, Nat.mul_one, Nat.succ_ne_self, ↓reduceIte]
  rw [OracleCodec.adapt_map, OracleCodec.adapt_query,
    OracleCodec.functionOracle_of_decodeQuery_eq_none _ _ hnone, map_pure, pure_bind]
  exact OracleCodec.isQueryBounded_adapt _
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

/-- Boundary witness: `malformedPlusOneShiftAdversary` issues `2` raw queries (so the old raw
`IsQueryBounded 1` restriction rejected it), yet `stronglyReusable_lweEncryptFuzzyExtractor` admits
it at `Q = fun _ => 1` because the malformed request consumes `0` typed shift queries. -/
private example (decode : (κ : ℕ) → Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1)) → (Fin κ → ZMod (2 ^ 1)) →
      ProbComp (Option (Fin κ → ZMod (2 ^ 1)))) :
    ¬ (malformedPlusOneShiftAdversary.query 0 []).IsQueryBounded 1 ∧
    Negligible fun κ => strongReuseAdvantage
      (ProbComp.uniform (Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1))))
      (lweEncryptFuzzyExtractor κ κ κ (2 ^ 1) (ProbComp.uniform (Fin κ → ZMod (2 ^ 1))) (decode κ))
      (Probability.PMF.pi fun _ : Fin κ => PMF.uniformOfFintype (ZMod (2 ^ 1))) 1
      (LWEFamily.typedAdversary id id id (fun _ => 1) malformedPlusOneShiftAdversary κ) := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [malformedPlusOneShiftAdversary, ProbOracleComp.IsQueryBounded] at h
    rcases OracleComp.IsCostBounded.liftBind_iff.mp h with ⟨_, hcont⟩
    rcases OracleComp.IsCostBounded.liftBind_iff.mp (hcont []) with ⟨hle, _⟩
    simp only [Sum.elim_inr] at hle
    omega
  · exact stronglyReusable_lweEncryptFuzzyExtractor (m := id) (n := id) (l := id) (w := fun _ => 1)
      Turing.MultiTapeTM.ComputableInPolyTime.id' Turing.MultiTapeTM.ComputableInPolyTime.id'
      Turing.MultiTapeTM.ComputableInPolyTime.id' (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1) (fun _ => 1)
      (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
      (fun κ => ProbComp.uniform (Fin κ → ZMod (2 ^ 1)))
      (fun _ => by rw [Probability.PMF.pi_uniformOfFintype]; exact ProbComp.eval_uniform _) decode
      (by
        have h := decisionLWEWithErrors_uniform id (fun κ => id κ + (1 + 1) * id κ) fun _ => 1
        rwa [DecisionLWE, funext fun κ => Probability.PMF.pi_uniformOfFintype])
      _ (Set.mem_singleton _) malformedPlusOneShiftAdversary
      ⟨isPPT_malformedPlusOneShiftAdversary, isQueryBounded_typed_malformedPlusOneShiftAdversary⟩

/-- Exact encoded view length for `m = n = l = id` and `w = 1`. -/
private def idViewLen (κ : ℕ) : ℕ := 4 * (κ * κ) + 3 * κ + 3

/-- A PPT word adversary that makes `0` queries on valid game views of length `idViewLen κ` and
`view.length` queries on every other view, refuting any raw `∀ view, IsQueryBounded Q` cap. -/
private def offViewScalingAdversary : WordReuseAdversary where
  query κ view :=
    if view.length = idViewLen κ then pure []
    else OracleComp.iterate view.length (fun _ => List.take 0 <$> ProbOracleComp.query ((), [])) []
  guess _ _ _ := pure false

open Turing.MultiTapeTM in
private theorem isPPT_offViewScalingAdversary : offViewScalingAdversary.IsPPT where
  query := by
    have hid : ComputableInPolyTime (fun p : ℕ × List Bool => idViewLen p.1)
        (encProd encUnary encBits) encUnary := by
      unfold idViewLen
      have hκ : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
          (encProd encUnary encBits) encUnary := by fun_prop
      have hsq := ComputableInPolyTime.unary_mul.comp (hκ.prod hκ)
      have ht1 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hsq)
      have ht2 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hκ)
      exact ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (ht1.prod ht2)).prod (ComputableInPolyTime.const 3))
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length = idViewLen p.1))
        (encProd encUnary encBits) encBool :=
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))
        hid).of_enc_eq fun p =>
        congrArg encBool (Bool.eq_iff_iff.mpr
          (by simp only [beq_iff_eq, decide_eq_true_eq, Function.comp_apply]))
    have hzero : IsOraclePPTOn (encProd encUnary encBits) encBits
        (fun _ : ℕ × List Bool => (pure [] : FunctionOracleComp Unit (List Bool))) :=
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.isOraclePPTOn
    have hstep : IsOraclePPTOn encBits encBits
        (fun _ : List Bool => List.take 0 <$> ProbOracleComp.query ((), [])) :=
      IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
    have hloop : IsOraclePPTOn (encProd encUnary encBits) encBits
        (fun p : ℕ × List Bool =>
          OracleComp.iterate p.2.length
            (fun _ => List.take 0 <$> ProbOracleComp.query ((), [])) []) :=
      IsOraclePPTOn.iterate_of_bounded_growth (by fun_prop) (by fun_prop) hstep (growth := 0)
        fun _ _ hmem => by
          rcases OracleComp.mem_supportWith_map_iff.mp hmem with ⟨_, _, rfl⟩
          simp only [List.take_zero, encBits_apply, List.length_nil]
          omega
    exact (IsOraclePPTOn.ite hcond hzero hloop).isOraclePPT
  guess := (ComputableInPolyTime.const false).isPPTOn

private theorem not_isQueryBounded_iterate_query (n q : ℕ) (h : q < n) :
    ¬ ProbOracleComp.IsQueryBounded
        (OracleComp.iterate n
          (fun _ => List.take 0 <$> ProbOracleComp.query ((), [])) [] :
          FunctionOracleComp Unit (List Bool)) q := by
  induction n generalizing q with
  | zero => omega
  | succ k ih =>
    intro hq
    rw [OracleComp.iterate_succ_bind] at hq
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, List.take_zero] at hq
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hq with ⟨h1, hcont⟩
    simp only [Sum.elim_inr] at h1
    exact ih (q - 1) (by omega) (hcont [])

/-- Positive and boundary witness for off-valid-view query scaling and the all-PPT corollary:
`offViewScalingAdversary` violates `∀ view, IsQueryBounded Q` for every `Q`, yet makes `0` typed
queries on valid game views (so `stronglyReusable_lweEncryptFuzzyExtractor` admits it at `Q = 0`)
and is admitted by `stronglyReusable_lweEncryptFuzzyExtractor_of_polySamples`. -/
private example (decode : (κ : ℕ) → Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1)) → (Fin κ → ZMod (2 ^ 1)) →
      ProbComp (Option (Fin κ → ZMod (2 ^ 1)))) :
    (∀ κ Q, ¬ ∀ view, (offViewScalingAdversary.query κ view).IsQueryBounded Q) ∧
    (∀ κ M pStar,
      ((LWEFamily.typedAdversary id id id (fun _ => 1) offViewScalingAdversary κ).query
        M pStar).IsQueryBounded 0) ∧
    Negligible fun κ => strongReuseAdvantage
      (ProbComp.uniform (Matrix (Fin κ) (Fin κ) (ZMod (2 ^ 1))))
      (lweEncryptFuzzyExtractor κ κ κ (2 ^ 1) (ProbComp.uniform (Fin κ → ZMod (2 ^ 1))) (decode κ))
      (Probability.PMF.pi fun _ : Fin κ => PMF.uniformOfFintype (ZMod (2 ^ 1))) 1
      (LWEFamily.typedAdversary id id id (fun _ => 1) offViewScalingAdversary κ) := by
  refine ⟨fun κ Q hQ => ?_, fun κ M pStar => ?_, ?_⟩
  · let bad := List.replicate (max Q (idViewLen κ) + 1) false
    have hbad := hQ bad
    have hne : bad.length ≠ idViewLen κ := by simp only [bad, List.length_replicate]; omega
    simp only [offViewScalingAdversary, hne, ↓reduceIte] at hbad
    exact not_isQueryBounded_iterate_query bad.length Q
      (by simp only [bad, List.length_replicate]; omega) hbad
  · have hlen : (Turing.MultiTapeTM.encProd (Cslib.Matrix.encBinary κ κ 1)
        (encEncryptHelper κ κ κ 1) (M, pStar)).length = idViewLen κ := by
      simp only [Turing.MultiTapeTM.encProd_apply, List.length_append,
        Turing.MultiTapeTM.length_delimit, Cslib.Matrix.encBinary, Function.Embedding.coeFn_mk,
        Cslib.Matrix.length_toBinary, length_encEncryptHelper, idViewLen]
      ring
    simp only [LWEFamily.typedAdversary, WordReuseAdversary.toReuseAdversary,
      offViewScalingAdversary, id_eq, hlen, ↓reduceIte, OracleCodec.adapt_pure]
    exact OracleComp.IsCostBounded.pure [] 0
  · exact stronglyReusable_lweEncryptFuzzyExtractor_of_polySamples (m := id) (n := id) (l := id)
      (w := fun _ => 1) Turing.MultiTapeTM.ComputableInPolyTime.id'
      Turing.MultiTapeTM.ComputableInPolyTime.id' Turing.MultiTapeTM.ComputableInPolyTime.id'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
      (fun κ => ProbComp.uniform (Fin κ → ZMod (2 ^ 1)))
      (fun _ => by rw [Probability.PMF.pi_uniformOfFintype]; exact ProbComp.eval_uniform _) decode
      (fun Q _ => by
        have h := decisionLWEWithErrors_uniform id (fun κ => id κ + (Q κ + 1) * id κ) fun _ => 1
        rwa [DecisionLWE, funext fun κ => Probability.PMF.pi_uniformOfFintype])
      _ (Set.mem_singleton _) offViewScalingAdversary isPPT_offViewScalingAdversary

/-- Negative boundary witness: a word adversary sending `2` valid shift requests fails the typed
`IsQueryBounded 1` admissibility condition of `stronglyReusable_lweEncryptFuzzyExtractor`. -/
private example (M : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1))) (pStar : EncryptHelper 1 1 1 (2 ^ 1)) :
    let twoShifts : WordReuseAdversary :=
      { query := fun κ _ => do
          let _ ← ProbOracleComp.query ((), List.replicate κ false)
          ProbOracleComp.query ((), List.replicate κ false)
        guess := fun _ _ _ => pure false }
    ¬ ((LWEFamily.typedAdversary id id id (fun _ => 1) twoShifts 1).query M pStar).IsQueryBounded
      1 := by
  intro twoShifts hq
  simp only [LWEFamily.typedAdversary, WordReuseAdversary.toReuseAdversary, twoShifts, id_eq,
    OracleCodec.adapt_bind, OracleCodec.adapt_query, OracleCodec.functionOracle, shiftCodec,
    List.length_replicate, Nat.mul_one, ↓reduceIte, ProbOracleComp.IsQueryBounded] at hq
  rcases OracleComp.IsCostBounded.liftBind_iff.mp hq with ⟨_, hcont⟩
  rcases OracleComp.IsCostBounded.liftBind_iff.mp (hcont (pStar, fun _ => false)) with ⟨hle, _⟩
  simp only [Sum.elim_inr] at hle
  omega

end CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest
