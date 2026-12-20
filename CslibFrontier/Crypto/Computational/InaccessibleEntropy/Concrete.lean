/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.TargetCollision
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.ReplaceRow
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds and sharpness witnesses for inaccessible entropy

Provides finite-control recovery bridges, unconditional end-to-end concrete inequalities, explicit
finite-control `Game.SuccWithin` transfers (without constructed-reduction premises), and concrete
sharpness witnesses across the
`CslibFrontier/Crypto/Computational/InaccessibleEntropy` hierarchy (`Basic.lean`,
`Repetition.lean`, `EntropyReduction.lean`, `Amplify.lean`, `OneWay.lean`, and
`TargetCollision.lean`).

## Cost models and scope

* **Finite-control recovery (`..._of_controlWithin`):** Bridges finite-control
  `ControlTime.WithinControlProfile` bounds (reusing `WithinSecondPreimageControl`,
  `WithinInversionControl`, and `WithinTargetCollisionControl` from
  `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean`) back to uniform
  strict-PPT asymptotic security for `accessibleEscapeGame`, `InaccessibleEntropyFamily`,
  `randomCollisionGame`, `ShrinkingCollisionGrid`, and (via
  `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean`'s
  `targetCollisionResistantOn_of_controlWithin`) `TargetCollisionResistantOn`.
* **Unconditional composition and amplification inequalities (`succProbability_..._le`):**
  Derives explicit per-adversary concrete inequalities for parallel-repeated hash shrinkage
  (`succProbability_randomCollisionGame_repShrunkHash_le`) and `rompelHash`
  (`succProbability_targetCollisionGame_rompelHash_le`), alongside
  `succProbability_randomCollisionGame_amp_le` in
  `CslibFrontier/Crypto/Computational/InaccessibleEntropy/Amplify.lean`.
* **Explicit finite-control transfers (`..._controlWithin`):** Realizes
  `sanitizeWordCollisionFinder` directly via `keepPrepPostControlProfile`
  (`exists_withinControlProfile_keepPrepPost` in
  `CslibFrontier/Computability/Probabilistic/ControlTime/Composition.lean`), and realizes
  `repEscapeInverter`, `shrunkHashEscapeInverter`, `repShrunkHashEscapeInverter`, and
  `rompelBaseInverter` via `exists_keep_ppt_controlTime` + `exists_keepPrepPost_controlTime`
  with fixed additive `(kGlue, sGlue, c, d)` overheads independent of the adversary and security
  parameter, deriving `Game.SuccWithin` transfers without caller-supplied constructed-reduction
  premises. For `rompelCompressionInverter` (`#4088`), whose `ShoupComposition` stages encapsulate a
  private decoder, `succProbability_targetCollisionGame_rompelCompression_le` and
  `succProbability_targetCollisionGame_rompelHash_le` state the unconditional per-adversary
  concrete inequalities directly.
* **Sharpness:** States unconditional sharpness counterexamples (minimal-accessible escape,
  zero-gap full-fiber non-escapability, finite-domain pigeonhole colliding pairs, and leading-bit
  collisions). Combine the `= 1` / `≥ ε` bounds directly with `Game.SuccWithin.not_of_lt` in
  `CslibFrontier/Crypto/Game/Concrete.lean` to refute any incompatible concrete security claim (and
  combine with `succProbability_targetCollisionGame_uowhfTreeHash_*overflow_eq_one` for the
  `> 2 ^ n` tree-capacity overflow on `rompelHash`).

## Main definitions

* `Cslib.Crypto.inaccessibleEntropyFamilyOfControlWithin`,
  `Cslib.Crypto.shrinkingCollisionGridOfControlWithin`: finite-control concrete-to-asymptotic
  recovery constructors (reusing `targetCollisionResistantOn_of_controlWithin` from
  `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean` for
  `TargetCollisionResistantOn`).
* `Cslib.Crypto.repShrunkHashEscapeInverter`, `Cslib.Crypto.rompelHashInverter`: explicit composed
  reduction adversaries for `repEvalWord` + `shrunkHashEvalWord` and `rompelHash`.
* `Cslib.Crypto.pairCollisionInverter`: uniform strict-PPT sharpness adversary (reusing
  `flipHeadBitFinder` from
  `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean`).

## Main results

* `Cslib.Crypto.negligible_accessibleEscapeGame_of_controlWithin`,
  `Cslib.Crypto.negligible_randomCollisionGame_of_controlWithin`: finite-control
  concrete-to-asymptotic recovery theorems.
* `Cslib.Crypto.succProbability_targetCollisionGame_rompelHash_le`,
  `Cslib.Crypto.succProbability_randomCollisionGame_repShrunkHash_le`: unconditional concrete
  bounds.
* `Cslib.Crypto.succWithin_accessibleEscapeGame_sanitize_controlWithin`,
  `Cslib.Crypto.succWithin_accessibleEscapeGame_rep_controlWithin`,
  `Cslib.Crypto.succWithin_randomCollisionGame_shrunkHash_controlWithin`,
  `Cslib.Crypto.succWithin_randomCollisionGame_repShrunkHash_controlWithin`,
  `Cslib.Crypto.succWithin_randomCollisionGame_ampShrunkHash_controlWithin`,
  `Cslib.Crypto.succWithin_accessibleEscapeGame_rompelBase_controlWithin`:
  self-contained finite-control `Game.SuccWithin` transfers without constructed-reduction
  premises.
* `Cslib.Crypto.succProbability_accessibleEscapeGame_flipHead_eq_one`,
  `Cslib.Crypto.succProbability_accessibleEscapeGame_singleton_flipHead_eq_one`,
  `Cslib.Crypto.succProbability_accessibleEscapeGame_fullFiber_eq_zero`,
  `Cslib.Crypto.le_succProbability_randomCollisionGame_pair`,
  `Cslib.Crypto.succProbability_randomCollisionGame_flipHead_eq_one`: sharp
  concrete lower and upper bounds.

## References

* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*][HHRVW2020]
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*][Rompel1990]
* [V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*][Shoup2000]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Probability.ControlTime Cslib.BitString.LinearHash Finset ProbComp
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section FiniteControlRecovery

/-! ### Finite-control concrete-to-asymptotic recovery -/

/-- Recover uniform strict-PPT `accessibleEscapeGame` negligibility from finite-control
`WithinSecondPreimageControl` bounds whose error surface is negligible for every polynomially
bounded step profile. -/
theorem negligible_accessibleEscapeGame_of_controlWithin
    {evalWord : ℕ → List Bool → List Bool} {inLen : ℕ → ℕ}
    {accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ A : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n)) := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hconc n b A (hw n)

/-- Construct an `InaccessibleEntropyFamily` from uniform polynomial-time parameters, an eventual
`1 / denom n` entropy gap, and concrete `WithinSecondPreimageControl` escape bounds. -/
@[expose] def inaccessibleEntropyFamilyOfControlWithin
    (inLen outLen denom : ℕ → ℕ) (evalWord : ℕ → List Bool → List Bool)
    (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hdenom : ComputableInPolyTime denom encUnary encUnary)
    (hdenomPos : ∀ n, 1 ≤ denom n)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlen : ∀ n z, z.length = inLen n → (evalWord n z).length = outLen n)
    (hself : ∀ n z, z ∈ accSet n z)
    (hsub : ∀ n z, accSet n z ⊆
      fiberSet (wordToFinMap (inLen n) (outLen n) (evalWord n))
        (wordToFinMap (inLen n) (outLen n) (evalWord n) z))
    (hgap : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      accessibleSetExpectation (accSet n) ≤
        PMF.conditionalEntropy
          ((PMF.uniformOfFintype (BitString (inLen n))).map fun z =>
            (wordToFinMap (inLen n) (outLen n) (evalWord n) z, z)) -
          1 / (denom n : ℝ))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    InaccessibleEntropyFamily where
  inLen := inLen
  outLen := outLen
  denom := denom
  evalWord := evalWord
  accSet := accSet
  polyTime_inLen := hin
  polyTime_outLen := by
    rw [show outLen = fun n => (evalWord n (List.replicate (inLen n) false)).length from
      funext fun n => (hlen n _ (List.length_replicate)).symm]
    realize_ppt
  polyTime_denom := hdenom
  denom_pos := hdenomPos
  polyTime_evalWord := heval
  length_evalWord := hlen
  self_mem_accSet := hself
  accSet_subset_fiber := hsub
  eventually_entropy_gap := hgap
  escape_negligible := negligible_accessibleEscapeGame_of_controlWithin hconc hneg

/-- Recover uniform strict-PPT `randomCollisionGame` negligibility from finite-control
`WithinSecondPreimageControl` bounds whose error surface is negligible for every polynomially
bounded step profile. -/
theorem negligible_randomCollisionGame_of_controlWithin
    {evalWord : ℕ → List Bool → List Bool} {inLen : ℕ → ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (randomCollisionGame evalWord inLen A n))
      WithinSecondPreimageControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ A : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (randomCollisionGame evalWord inLen A n)) := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hconc n b A (hw n)

/-- Construct a `ShrinkingCollisionGrid` when every finite-control profile `B` with a
polynomially bounded step schedule admits an in-range candidate sequence `goodIdx` satisfying a
negligible `Game.SuccWithin` bound on `randomCollisionGame` against all
`WithinSecondPreimageControl · B` adversaries. -/
@[expose] def shrinkingCollisionGridOfControlWithin
    (inLen outLen shrinkLen gridCount : ℕ → ℕ)
    (evalGrid : ℕ → ℕ → List Bool → List Bool)
    (hshrink : ComputableInPolyTime shrinkLen encUnary encUnary)
    (hgrid : ComputableInPolyTime gridCount encUnary encUnary)
    (heval : ComputableInPolyTime (fun ⟨n, q, raw⟩ => evalGrid n q raw)
      (encProd encUnary (encProd encUnary encBits)) encBits)
    (hshrinkPos : ∀ n, 1 ≤ shrinkLen n)
    (hleOut : ∀ n, n + 1 ≤ outLen n)
    (haddShrink : ∀ n, outLen n + shrinkLen n = inLen n)
    (hlen : ∀ n q raw, (evalGrid n q raw).length = outLen n)
    (hgood : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∃ goodIdx : ℕ → ℕ, ∃ ε : ℕ → ℝ≥0,
        (∀ n, goodIdx n < gridCount n) ∧
        Negligible ε ∧
        ∀ n A, WithinSecondPreimageControl n B A →
          Game.succProbability (ProbComp.eval
            (randomCollisionGame (fun k => evalGrid k (goodIdx k)) inLen A n)) ≤ ε n) :
    ShrinkingCollisionGrid :=
  let hout : ComputableInPolyTime outLen encUnary encUnary := by
    rw [show outLen = fun n => (evalGrid n 0 []).length from
      funext fun n => (hlen n 0 []).symm]
    realize_ppt
  { inLen := inLen
    outLen := outLen
    shrinkLen := shrinkLen
    gridCount := gridCount
    evalGrid := evalGrid
    polyTime_inLen := by
      rw [show inLen = fun n => outLen n + shrinkLen n from
        funext fun n => (haddShrink n).symm]
      fun_prop
    polyTime_outLen := hout
    polyTime_shrinkLen := hshrink
    polyTime_gridCount := hgrid
    polyTime_evalGrid := heval
    gridCount_pos := fun n => by
      obtain ⟨_, _, hlt, _⟩ := hgood ⟨0, 0, fun _ => 0⟩ (.const 0)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt n)
    shrinkLen_pos := hshrinkPos
    le_outLen := hleOut
    outLen_add_shrink := haddShrink
    length_evalGrid := hlen
    exists_good_candidate A hA := by
      obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
      obtain ⟨goodIdx, ε, hlt, hneg, hbound⟩ := hgood b hb
      exact ⟨goodIdx, hlt, negligible_of_le hneg fun n => hbound n A (hw n)⟩ }

end FiniteControlRecovery

section UnconditionalComposition

/-! ### Unconditional concrete composition and amplification bounds -/

/-- End-to-end uniform reduction adversary from `targetCollisionGame` on `rompelHash G` to
`randomCollisionGame` on `G`, composing `uowhfTreeAdversary` with `rompelCompressionInverter`. -/
@[expose]
noncomputable def rompelHashInverter (G : ShrinkingCollisionGrid) (maxBlocks : ℕ → ℕ)
    (adversary : TargetCollisionFinder) : ℕ → List Bool → ProbComp (List Bool) :=
  rompelCompressionInverter G
    (uowhfTreeAdversary (rompelCompression G).eval (rompelCompression G).keyLen
      (rompelCompression G).blockLen maxBlocks adversary)

/-- Uniform strict-PPT certificate for `rompelHashInverter`. -/
theorem isPPT_rompelHashInverter (G : ShrinkingCollisionGrid) {maxBlocks : ℕ → ℕ}
    {adversary : TargetCollisionFinder}
    (hmax : ComputableInPolyTime maxBlocks encUnary encUnary) (ha : adversary.IsPPT) :
    IsPPT encBits (rompelHashInverter G maxBlocks adversary) :=
  isPPT_rompelCompressionInverter G
    (isPPT_uowhfTreeAdversary (rompelCompression G).polyTime
      (rompelCompression G).keyLen_polyTime (rompelCompression G).blockLen_polyTime hmax ha)

/-- **Unconditional end-to-end concrete inequality for `rompelHash G`**: at any `n` with
`1 ≤ maxBlocks n` and `maxBlocks n < 2 ^ n`, any `qStar < G.gridCount n`, and any
`TargetCollisionFinder` satisfying `WithinMsgLen` within `(maxBlocks n, 2 ^ n - 1)`, the target
collision probability of `rompelHash G` is at most
`dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
  dyadicSize (rompelCascadeSteps G n)`
times the `randomCollisionGame` probability of `rompelHashInverter G maxBlocks adversary` on
candidate `qStar`. -/
theorem succProbability_targetCollisionGame_rompelHash_le
    (G : ShrinkingCollisionGrid) {maxBlocks : ℕ → ℕ}
    (adversary : TargetCollisionFinder) {n qStar : ℕ}
    (hB : 1 ≤ maxBlocks n) (hmax_lt : maxBlocks n < 2 ^ n)
    (hqStar : qStar < G.gridCount n)
    (hmsg : adversary.WithinMsgLen (rompelHash G).keyLen n (maxBlocks n, 2 ^ n - 1)) :
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true)
        adversary n)) ≤
      (dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
        dyadicSize (rompelCascadeSteps G n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (randomCollisionGame (fun k => G.evalGrid k qStar) G.inLen
            (rompelHashInverter G maxBlocks adversary) n)) := by
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let treeAdv := uowhfTreeAdversary (rompelCompression G).eval (rompelCompression G).keyLen
    (rompelCompression G).blockLen maxBlocks adversary
  have htree := succProbability_targetCollisionGame_uowhfTreeHash_le
    (h := (rompelCompression G).eval) (keyLen := (rompelCompression G).keyLen)
    (blockLen := (rompelCompression G).blockLen) (maxBlocks := maxBlocks)
    adversary n (le_rompelBlockLen G n) hB
    (fun k x hk hx => (rompelCompression G).length_eq n k x hk hx)
    (fun choice hc => ⟨hmsg.1 choice hc, (hmsg.1 choice hc).trans_lt hmax_lt⟩)
    (fun choice hc K hK m₁ hm => (hmsg.2 choice hc K hK m₁ hm).trans_lt (by omega))
  have hcomp := succProbability_targetCollisionGame_rompelCompression_le G treeAdv hqStar
  change Game.succProbability (ProbComp.eval
    (targetCollisionGame (fun m => (m + 1) * (rompelCompression G).keyLen m)
      (uowhfTreeHash (rompelCompression G).eval (rompelCompression G).keyLen
        (rompelCompression G).blockLen) (fun _ _ => true) adversary n)) ≤ _
  refine (htree.trans (mul_le_mul_of_nonneg_left hcomp zero_le)).trans_eq ?_
  dsimp only [rompelHashInverter, treeAdv]
  ring

/-- Composed uniform reduction adversary from `randomCollisionGame` on the repeated+shrunk hash
construction (`repEvalWord` + `shrunkHashEvalWord`) back to single-copy `accessibleEscapeGame`. -/
@[expose]
noncomputable def repShrunkHashEscapeInverter (t inLen₀ outLen₀ s : ℕ → ℕ)
    (B : ℕ → List Bool → ProbComp (List Bool)) : ℕ → List Bool → ProbComp (List Bool) :=
  repEscapeInverter t inLen₀
    (shrunkHashEscapeInverter (fun k => t k * inLen₀ k) (fun k => t k * outLen₀ k) s B)

/-- Plain uniform strict-PPT certificate for `repShrunkHashEscapeInverter`. -/
theorem isPPT_repShrunkHashEscapeInverter {t inLen₀ outLen₀ s : ℕ → ℕ}
    {B : ℕ → List Bool → ProbComp (List Bool)}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (hout₀ : ComputableInPolyTime outLen₀ encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : IsPPT encBits B) :
    IsPPT encBits (repShrunkHashEscapeInverter t inLen₀ outLen₀ s B) :=
  isPPT_repEscapeInverter ht hin₀
    (isPPT_shrunkHashEscapeInverter (by fun_prop) (by fun_prop) hs hB)

/-- **Unconditional composed concrete inequality for repeated+shrunk hashing** (combining
`shrunkHash_randomCollision_le`, `repEscape_le_dyadicSize_mul_escape`, and the Hoeffding tail
bounds `repBitAccessibleSet_le_logb_card_prob` and `repEvalWord_realSampleEntropy_le_prob`). -/
theorem succProbability_randomCollisionGame_repShrunkHash_le
    (t : ℕ → ℕ) {inLen₀ : ℕ → ℕ} (outLen₀ j s : ℕ → ℕ)
    (evalWord₀ : ℕ → List Bool → List Bool)
    (L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n)))
    (B : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ)
    (ht : 0 < t n) (hin₀ : 0 < inLen₀ n)
    (hs : s n ≤ inputHashInLen (t n * inLen₀ n))
    (hself : ∀ x, x ∈ L₀ n x)
    (hlen₀ : ∀ u : List Bool, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    {Δ A_max K_min : ℝ} (hΔ : 0 ≤ Δ)
    (hA_max : (t n : ℝ) * accessibleSetExpectation (L₀ n) + Δ ≤ A_max)
    (hK_min : K_min ≤
      (t n : ℝ) * PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (inLen₀ n))).map
        fun z => (wordToFinMap (inLen₀ n) (outLen₀ n) (evalWord₀ n) z, z)) - Δ) :
    (Game.succProbability (ProbComp.eval
      (randomCollisionGame
        (fun k => shrunkHashEvalWord (t k * inLen₀ k) (t k * outLen₀ k)
          (repEvalWord (t k) (inLen₀ k) (evalWord₀ k)) (j k) (s k))
        (fun k => shrunkHashInLen (t k * inLen₀ k) (t k * outLen₀ k) (s k)) B n)) : ℝ) ≤
      (dyadicSize (t n) : ℝ) *
        (Game.succProbability (ProbComp.eval
          (accessibleEscapeGame evalWord₀ inLen₀ L₀
            (repShrunkHashEscapeInverter t inLen₀ outLen₀ s B) n)) : ℝ) +
      Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
      (2 : ℝ) ^ (A_max - (min (j n) (t n * inLen₀ n) : ℝ)) +
      (2 : ℝ) ^ (s n) *
        (Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
          (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min)) := by
  let n₁ (k : ℕ) : ℕ := t k * inLen₀ k
  let m₁ (k : ℕ) : ℕ := t k * outLen₀ k
  let eval₁ (k : ℕ) : List Bool → List Bool := repEvalWord (t k) (inLen₀ k) (evalWord₀ k)
  let L₁ (k : ℕ) := repBitAccessibleSet (t k) (inLen₀ k) (L₀ k)
  have hshrunk := shrunkHash_randomCollision_le m₁ j s eval₁ L₁ B n hs
    (fun u _ => length_repEvalWord hlen₀ u) A_max K_min
  have hrep := repEscape_le_dyadicSize_mul_escape t outLen₀ evalWord₀ L₀
    (shrunkHashEscapeInverter n₁ m₁ s B) n hlen₀
  have htail_acc :
      ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
        {z | A_max ≤ Real.logb 2 #(L₁ n z)}).toReal ≤
        Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) :=
    (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
      (PMF.toOuterMeasure_mono _ fun _ ⟨hz, _⟩ => hA_max.trans hz)).trans
      (repBitAccessibleSet_le_logb_card_prob ht hin₀ (L₀ n) hself hΔ)
  have htail_ent :
      ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
        {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (eval₁ n)) z ≤ K_min}).toReal ≤
        Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) :=
    (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
      (PMF.toOuterMeasure_mono _ fun _ ⟨hz, _⟩ => le_trans hz hK_min)).trans
      (repEvalWord_realSampleEntropy_le_prob ht hin₀ hlen₀ hΔ)
  have hpow2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (s n) := by positivity
  calc
    (Game.succProbability (ProbComp.eval
        (randomCollisionGame
          (fun k => shrunkHashEvalWord (n₁ k) (m₁ k) (eval₁ k) (j k) (s k))
          (fun k => shrunkHashInLen (n₁ k) (m₁ k) (s k)) B n)) : ℝ)
      ≤ (Game.succProbability (ProbComp.eval
            (accessibleEscapeGame eval₁ n₁ L₁ (shrunkHashEscapeInverter n₁ m₁ s B) n)) : ℝ) +
          ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
            {z | A_max ≤ Real.logb 2 #(L₁ n z)}).toReal +
          (2 : ℝ) ^ (A_max - (min (j n) (n₁ n) : ℝ)) +
          (2 : ℝ) ^ (s n) *
            (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
              {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (eval₁ n)) z ≤ K_min}).toReal +
              (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min)) := hshrunk
    _ ≤ _ := by
        refine add_le_add
          (add_le_add
            (add_le_add hrep htail_acc)
            (le_of_eq (by dsimp only [n₁]; push_cast; rfl)))
          (mul_le_mul_of_nonneg_left
            (add_le_add htail_ent (le_of_eq (by dsimp only [n₁]; push_cast; rfl)))
            hpow2_nonneg)

end UnconditionalComposition

section FiniteControlTransfers

/-! ### Explicit finite-control `WithinControlProfile` transfers -/

private theorem exists_withinSecondPreimageControl_reduction
    {β : Type} {encS : β ↪ List Bool}
    {samp : ℕ × List Bool → ProbComp β}
    {prep : (ℕ × List Bool) × β → ℕ × List Bool}
    {post : ((ℕ × List Bool) × β) × List Bool → List Bool}
    (hsamp : IsPPTOn (encProd encUnary encBits) encS samp)
    (hprep : ComputableInPolyTime prep (encProd (encProd encUnary encBits) encS)
      (encProd encUnary encBits))
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) encS) encBits) encBits)
    {inv : (ℕ → List Bool → ProbComp (List Bool)) → ℕ → List Bool → ProbComp (List Bool)}
    (hinv : ∀ A n zWord,
      ProbComp.eval (inv A n zWord) =
        ProbComp.eval (do
          let s ← samp (n, zWord)
          let r ← A (prep ((n, zWord), s)).1 (prep ((n, zWord), s)).2
          return post (((n, zWord), s), r))) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinSecondPreimageControl n B A →
        WithinSecondPreimageControl n
          ⟨B.tapes + kGlue, B.states + sGlue,
            seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩
          (inv A) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, hsecond₀⟩ :=
    exists_keepPrepPost_controlTime (.id') hprep hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun n B A hA => ?_⟩
  have hfirst : ComputesInControlTimeOn (encProd encUnary encBits)
      (encProd (encProd encUnary encBits) encS) t₁ s₁
      (fun a => 2 * gluePoly c d (encProd encUnary encBits a).length)
      (fun a => (fun s => (a, s)) <$> samp a) :=
    hfirst₀.mono le_rfl le_rfl fun _ =>
      Nat.mul_le_mul_left 2 (gluePoly_mono (by omega) (by omega) le_rfl)
  have hsecond : ComputesInControlTimeOn (encProd (encProd encUnary encBits) encS) encBits
      (B.tapes + t₂) (B.states + s₂)
      (fun z => keepPrepPostSteps c d B.profile (encProd (encProd encUnary encBits) encS z).length)
      (fun z => do let r ← A (prep z).1 (prep z).2; return post (z, r)) :=
    (hsecond₀ hA).mono le_rfl le_rfl fun _ =>
      keepPrepPostSteps_le (by omega) (by omega) (fun _ => le_rfl) _
  refine ((hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
      (keepPrepPostSteps_mono c d B.profile) hsecond).mono (by dsimp only; omega)
      (by dsimp only; omega) fun _ => le_rfl).congr fun p => ?_
  rw [hinv A p.1 p.2]
  simp only [pmf_norm, Function.comp_def]

/-- Explicit finite-control lift for `sanitizeWordCollisionFinder`: fixed overheads `(kGlue, sGlue,
c, d)` lift every `WithinSecondPreimageControl` adversary via `keepPrepPostControlProfile` without
constructed-reduction premises. -/
theorem exists_withinControlProfile_sanitizeWordCollisionFinder {inLen : ℕ → ℕ}
    {evalWord : ℕ → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinSecondPreimageControl n B A →
        WithinSecondPreimageControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (sanitizeWordCollisionFinder inLen evalWord A) := by
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        q.2.length == inLen q.1.1 && evalWord q.1.1 q.2 == evalWord q.1.1 q.1.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        if q.2.length == inLen q.1.1 && evalWord q.1.1 q.2 == evalWord q.1.1 q.1.2
        then q.2 else q.1.2)
      (encProd (encProd encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.ite hcond (by fun_prop) (by fun_prop)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hred⟩ :=
    exists_withinControlProfile_keepPrepPost (.id') (.id') hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  exact (hred n B (fun p => A p.1 p.2) hA).congr fun p => by
    simp only [sanitizeWordCollisionFinder, pmf_norm]

/-- **Self-contained finite-control sanitization transfer**: any `Game.SuccWithin` bound holding
against finite-control word collision finders (`IsWordCollisionFinder`) lifts unconditionally to all
`WithinSecondPreimageControl` adversaries with fixed `(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_accessibleEscapeGame_sanitize_controlWithin
    {inLen : ℕ → ℕ} {evalWord : ℕ → List Bool → List Bool}
    {accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hSan : ∀ n B A, IsWordCollisionFinder inLen evalWord A →
      WithinSecondPreimageControl n B A →
      Game.succProbability (ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n)) ≤
        ε n B) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun A n => ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n))
        WithinSecondPreimageControl
        fun n B => ε n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_sanitizeWordCollisionFinder hinLen heval
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  dsimp only
  have hle : Game.succProbability (ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n)) ≤
      Game.succProbability (ProbComp.eval
        (accessibleEscapeGame evalWord inLen accSet
          (sanitizeWordCollisionFinder inLen evalWord A) n)) := by
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [accessibleEscapeGame, sanitizeWordCollisionFinder, ProbComp.eval_bind,
      ProbComp.eval_pure, bind_assoc, pure_bind]
    refine PMF.bind_apply_mono_on_support _ true fun zWord _ =>
      PMF.bind_apply_mono_on_support _ true fun raw _ => ?_
    split_ifs with h
    · exact le_rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hfalse : decide (raw.length = inLen n ∧ evalWord n raw = evalWord n zWord ∧
          BitString.ofList (inLen n) raw ∉ accSet n (BitString.ofList (inLen n) zWord)) = false :=
        decide_eq_false (by tauto)
      simp only [hfalse, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact hle.trans (hSan n _ _ (isWordCollisionFinder_sanitizeWordCollisionFinder inLen evalWord A)
    (hmap n B A hA))

/-- Explicit finite-control lift for `repEscapeInverter`: fixed overheads `(kGlue, sGlue, c, d)`
lift every `WithinSecondPreimageControl` adversary cleanly without constructed-reduction
premises. -/
theorem exists_withinControlProfile_repEscapeInverter {t inLen₀ : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinSecondPreimageControl n B A →
        WithinSecondPreimageControl n
          ⟨B.tapes + kGlue, B.states + sGlue,
            seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩
          (repEscapeInverter t inLen₀ A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encUnary encBits)
      fun p : ℕ × List Bool => do
        let idx ← sampleDyadicIndex (t p.1)
        let dummy ← BitString.sampleList (t p.1 * inLen₀ p.1)
        return (idx, dummy) := by
    have := isPPTOn_sampleDyadicIndex (ht.comp (.fst encUnary encBits))
    realize_ppt
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
        (z.1.1, BitString.replaceRow (inLen₀ z.1.1) (t z.1.1) z.2.1
          (z.1.2.take (inLen₀ z.1.1)) z.2.2))
      (encProd (encProd encUnary encBits) (encProd encUnary encBits))
      (encProd encUnary encBits) := by realize_ppt
  exact exists_withinSecondPreimageControl_reduction hsamp hprep
    (post := fun q => BitString.listRow (inLen₀ q.1.1.1) q.1.2.1 q.2)
    (by realize_ppt) fun A n zWord => by
      simp only [repEscapeInverter, pmf_norm]

/-- **Self-contained finite-control parallel-repetition transfer** (`[HHRVW2020]`, Lemma 5.3(ii)):
lifts a single-copy `accessibleEscapeGame` `Game.SuccWithin` bound under
`WithinSecondPreimageControl` to `t`-fold parallel repetition with loss `dyadicSize (t n)` and
fixed `(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_accessibleEscapeGame_rep_controlWithin
    {t inLen₀ outLen₀ : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    {evalWord₀ : ℕ → List Bool → List Bool}
    {L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n))}
    (hlen : ∀ n u, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSingle : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord₀ inLen₀ L₀ A n))
      WithinSecondPreimageControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (accessibleEscapeGame
            (fun k => repEvalWord (t k) (inLen₀ k) (evalWord₀ k))
            (fun k => t k * inLen₀ k)
            (fun k => repBitAccessibleSet (t k) (inLen₀ k) (L₀ k)) A n))
        WithinSecondPreimageControl
        fun n B =>
          (dyadicSize (t n) : ℝ≥0) *
            ε n ⟨B.tapes + kGlue, B.states + sGlue,
              seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩ := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_repEscapeInverter ht hin₀
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hreal := repEscape_le_dyadicSize_mul_escape t outLen₀ evalWord₀ L₀ A n (hlen n)
  have hbound := NNReal.coe_le_coe.mpr
    (hSingle n _ (repEscapeInverter t inLen₀ A) (hmap n B A hA))
  exact_mod_cast hreal.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

/-- Explicit finite-control lift for `shrunkHashEscapeInverter`: fixed overheads `(kGlue, sGlue,
c, d)` lift every `WithinSecondPreimageControl` adversary cleanly without constructed-reduction
premises. -/
theorem exists_withinControlProfile_shrunkHashEscapeInverter {n₁ m₁ s : ℕ → ℕ}
    (hn₁ : ComputableInPolyTime n₁ encUnary encUnary)
    (hm₁ : ComputableInPolyTime m₁ encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinSecondPreimageControl n B A →
        WithinSecondPreimageControl n
          ⟨B.tapes + kGlue, B.states + sGlue,
            seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩
          (shrunkHashEscapeInverter n₁ m₁ s A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      fun p : ℕ × List Bool => do
        let inSeed ← BitString.sampleList (n₁ p.1 * n₁ p.1)
        let outSeed ← BitString.sampleList
          (outHashLen (n₁ p.1) (s p.1) * inputHashOutLen (n₁ p.1) (m₁ p.1))
        return (inSeed, outSeed) := by
    realize_ppt [outHashLen, inputHashOutLen, inputHashInLen]
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (List Bool × List Bool) =>
        (z.1.1, BitString.listRow (n₁ z.1.1) 0 z.1.2 ++ z.2.1 ++ z.2.2))
      (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encUnary encBits) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool =>
        q.2.take (n₁ q.1.1.1))
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits) encBits := by
    realize_ppt
  exact exists_withinSecondPreimageControl_reduction hsamp hprep hpost fun A n zWord => by
    simp only [shrunkHashEscapeInverter, pmf_norm]

/-- **Self-contained finite-control shrunk-hash transfer** (`[HHRVW2020]`, Lemmas 5.4–5.5):
transfers an `accessibleEscapeGame` `Game.SuccWithin` bound under `WithinSecondPreimageControl`
to `randomCollisionGame` on `shrunkHashEvalWord` with fixed `(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_randomCollisionGame_shrunkHash_controlWithin
    {n₁ m₁ j s : ℕ → ℕ}
    (hn₁ : ComputableInPolyTime n₁ encUnary encUnary)
    (hm₁ : ComputableInPolyTime m₁ encUnary encUnary)
    (hsCap : ∀ n, s n ≤ inputHashInLen (n₁ n))
    (hsPoly : ComputableInPolyTime s encUnary encUnary)
    {evalWord₁ : ℕ → List Bool → List Bool}
    {L₁ : (n : ℕ) → BitString (n₁ n) → Finset (BitString (n₁ n))}
    (hlen₁ : ∀ n u, u.length = n₁ n → (evalWord₁ n u).length = m₁ n)
    (A_max K_min : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hEsc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord₁ n₁ L₁ A n))
      WithinSecondPreimageControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (n₁ k) (m₁ k) (evalWord₁ k) (j k) (s k))
            (fun k => shrunkHashInLen (n₁ k) (m₁ k) (s k)) B n))
        WithinSecondPreimageControl
        fun n B =>
          ε n ⟨B.tapes + kGlue, B.states + sGlue,
              seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩ +
            Real.toNNReal (
              ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
                {z | A_max n ≤ Real.logb 2 #(L₁ n z)}).toReal +
              (2 : ℝ) ^ (A_max n - (min (j n) (n₁ n) : ℝ)) +
              (2 : ℝ) ^ (s n) *
                (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
                  {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (evalWord₁ n)) z ≤
                    K_min n}).toReal +
                  (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min n))) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_shrunkHashEscapeInverter hn₁ hm₁ hsPoly
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hshrunk := shrunkHash_randomCollision_le m₁ j s evalWord₁ L₁ A n
    (hsCap n) (hlen₁ n) (A_max n) (K_min n)
  have hesc := NNReal.coe_le_coe.mpr
    (hEsc n _ (shrunkHashEscapeInverter n₁ m₁ s A) (hmap n B A hA))
  let tailReal : ℝ :=
    ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
      {z | A_max n ≤ Real.logb 2 #(L₁ n z)}).toReal +
    (2 : ℝ) ^ (A_max n - (min (j n) (n₁ n) : ℝ)) +
    (2 : ℝ) ^ (s n) *
      (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
        {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (evalWord₁ n)) z ≤
          K_min n}).toReal +
        (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min n))
  have hreal :
      (Game.succProbability (ProbComp.eval
        (randomCollisionGame
          (fun k => shrunkHashEvalWord (n₁ k) (m₁ k) (evalWord₁ k) (j k) (s k))
          (fun k => shrunkHashInLen (n₁ k) (m₁ k) (s k)) A n)) : ℝ) ≤
      (ε n ⟨B.tapes + kGlue, B.states + sGlue,
          seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩ : ℝ) +
        (Real.toNNReal tailReal : ℝ) := by
    have htail_le := Real.le_coe_toNNReal tailReal
    linarith [hshrunk, hesc, htail_le]
  dsimp only [tailReal] at hreal
  exact_mod_cast hreal

/-- Explicit finite-control lift for `repShrunkHashEscapeInverter`: composes
`exists_withinControlProfile_shrunkHashEscapeInverter` and
`exists_withinControlProfile_repEscapeInverter` with fixed overheads `(k₁, s₁, c₁, d₁)` and
`(k₂, s₂, c₂, d₂)`. -/
theorem exists_withinControlProfile_repShrunkHashEscapeInverter
    {t inLen₀ outLen₀ s : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (hout₀ : ComputableInPolyTime outLen₀ encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinSecondPreimageControl n B A →
        WithinSecondPreimageControl n
          ⟨B.tapes + k₁ + k₂, B.states + s₁ + s₂,
            seqTime (fun m => 2 * gluePoly c₂ d₂ m)
              (keepPrepPostSteps c₂ d₂
                (seqTime (fun m => 2 * gluePoly c₁ d₁ m) (keepPrepPostSteps c₁ d₁ B.profile)))⟩
          (repShrunkHashEscapeInverter t inLen₀ outLen₀ s A) := by
  have hmul₁ : ComputableInPolyTime (fun k => t k * inLen₀ k) encUnary encUnary := by fun_prop
  have hmul₂ : ComputableInPolyTime (fun k => t k * outLen₀ k) encUnary encUnary := by fun_prop
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hS⟩ :=
    exists_withinControlProfile_shrunkHashEscapeInverter hmul₁ hmul₂ hs
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hR⟩ :=
    exists_withinControlProfile_repEscapeInverter ht hin₀
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA =>
    hR n _ _ (hS n B A hA)⟩

/-- **Self-contained finite-control composed repeated+shrunk transfer**: transfers a single-copy
`accessibleEscapeGame` `Game.SuccWithin` bound under `WithinSecondPreimageControl` directly to
`randomCollisionGame` on `shrunkHashEvalWord` over `repEvalWord`, with fixed control overheads and
additive Hoeffding + universal-hash tails. -/
theorem succWithin_randomCollisionGame_repShrunkHash_controlWithin
    {t inLen₀ outLen₀ j s : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (hout₀ : ComputableInPolyTime outLen₀ encUnary encUnary)
    (hsPoly : ComputableInPolyTime s encUnary encUnary)
    (htPos : ∀ n, 0 < t n) (hinPos : ∀ n, 0 < inLen₀ n)
    (hsCap : ∀ n, s n ≤ inputHashInLen (t n * inLen₀ n))
    {evalWord₀ : ℕ → List Bool → List Bool}
    {L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n))}
    (hself : ∀ n x, x ∈ L₀ n x)
    (hlen₀ : ∀ n u, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    (Δ A_max K_min : ℕ → ℝ) (hΔ : ∀ n, 0 ≤ Δ n)
    (hA_max : ∀ n, (t n : ℝ) * accessibleSetExpectation (L₀ n) + Δ n ≤ A_max n)
    (hK_min : ∀ n, K_min n ≤
      (t n : ℝ) * PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (inLen₀ n))).map
        fun z => (wordToFinMap (inLen₀ n) (outLen₀ n) (evalWord₀ n) z, z)) - Δ n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hEsc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord₀ inLen₀ L₀ A n))
      WithinSecondPreimageControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (t k * inLen₀ k) (t k * outLen₀ k)
              (repEvalWord (t k) (inLen₀ k) (evalWord₀ k)) (j k) (s k))
            (fun k => shrunkHashInLen (t k * inLen₀ k) (t k * outLen₀ k) (s k)) B n))
        WithinSecondPreimageControl
        fun n B =>
          (dyadicSize (t n) : ℝ≥0) *
            ε n ⟨B.tapes + k₁ + k₂, B.states + s₁ + s₂,
              seqTime (fun m => 2 * gluePoly c₂ d₂ m)
                (keepPrepPostSteps c₂ d₂
                  (seqTime (fun m => 2 * gluePoly c₁ d₁ m)
                    (keepPrepPostSteps c₁ d₁ B.profile)))⟩ +
          Real.toNNReal (
            Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
            (2 : ℝ) ^ (A_max n - (min (j n) (t n * inLen₀ n) : ℝ)) +
            (2 : ℝ) ^ (s n) *
              (Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
                (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min n))) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinControlProfile_repShrunkHashEscapeInverter ht hin₀ hout₀ hsPoly
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA => ?_⟩
  have hcomp := succProbability_randomCollisionGame_repShrunkHash_le t outLen₀ j s evalWord₀ L₀
    A n (htPos n) (hinPos n) (hsCap n) (hself n) (hlen₀ n) (hΔ n) (hA_max n) (hK_min n)
  have hesc := NNReal.coe_le_coe.mpr (hEsc n _ _ (hmap n B A hA))
  let tailReal : ℝ :=
    Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
    (2 : ℝ) ^ (A_max n - (min (j n) (t n * inLen₀ n) : ℝ)) +
    (2 : ℝ) ^ (s n) *
      (Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
        (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min n))
  have hreal :
      (Game.succProbability (ProbComp.eval
        (randomCollisionGame
          (fun k => shrunkHashEvalWord (t k * inLen₀ k) (t k * outLen₀ k)
            (repEvalWord (t k) (inLen₀ k) (evalWord₀ k)) (j k) (s k))
          (fun k => shrunkHashInLen (t k * inLen₀ k) (t k * outLen₀ k) (s k)) A n)) : ℝ) ≤
      (dyadicSize (t n) : ℝ) *
        (ε n ⟨B.tapes + k₁ + k₂, B.states + s₁ + s₂,
          seqTime (fun m => 2 * gluePoly c₂ d₂ m)
            (keepPrepPostSteps c₂ d₂
              (seqTime (fun m => 2 * gluePoly c₁ d₁ m)
                (keepPrepPostSteps c₁ d₁ B.profile)))⟩ : ℝ) +
      (Real.toNNReal tailReal : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hesc (Nat.cast_nonneg (dyadicSize (t n)))
    have htail := Real.le_coe_toNNReal tailReal
    linarith [hcomp, hmul, htail]
  dsimp only [tailReal] at hreal
  exact_mod_cast hreal

/-- **Self-contained finite-control HHRVW gap-amplification transfer** (`[HHRVW2020]`, Theorem 5.1,
STEPS 1–3, pp. 30–31): transfers a single-copy `accessibleEscapeGame` `Game.SuccWithin` bound under
`WithinSecondPreimageControl` to candidate `ampConcreteGoodIdx F accSet` with loss
`dyadicSize (ampReps F n)` and explicit exponential error `((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2) ^ n`
for all `n ≥ N₀` (above the gap threshold `N₀`). -/
theorem succWithin_randomCollisionGame_ampShrunkHash_controlWithin
    (F : AdversaryInaccessibleEntropyFamily)
    {accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n))}
    {N₀ : ℕ} (hself : ∀ n, N₀ ≤ n → ∀ z, z ∈ accSet n z)
    (hgap : ∀ n, N₀ ≤ n → accessibleSetExpectation (accSet n) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - 1 / (F.denom n : ℝ))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hEsc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame F.evalWord F.inLen accSet A n))
      WithinSecondPreimageControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (ampRepInLen F k) (ampRepOutLen F k)
              (ampRepEvalWord F k) (ampConcreteGoodIdx F accSet k * ampSlack F k)
              (ampShrinkLen k))
            (fun k => shrunkHashInLen (ampRepInLen F k) (ampRepOutLen F k) (ampShrinkLen k))
            B n))
        WithinSecondPreimageControl
        fun n B =>
          if n < N₀ then 1
          else
            (dyadicSize (ampReps F n) : ℝ≥0) *
              ε n ⟨B.tapes + k₁ + k₂, B.states + s₁ + s₂,
                seqTime (fun m => 2 * gluePoly c₂ d₂ m)
                  (keepPrepPostSteps c₂ d₂
                    (seqTime (fun m => 2 * gluePoly c₁ d₁ m)
                      (keepPrepPostSteps c₁ d₁ B.profile)))⟩ +
            ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinControlProfile_repShrunkHashEscapeInverter
      (computableInPolyTime_ampReps F) F.polyTime_inLen F.polyTime_outLen
      computableInPolyTime_ampShrinkLen
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA => ?_⟩
  dsimp only
  split_ifs with hlt
  · exact Game.succProbability_le_one _
  · have hamp := succProbability_randomCollisionGame_amp_le F accSet
      (hself n (not_lt.mp hlt)) (hgap n (not_lt.mp hlt)) A
    exact hamp.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hEsc n _ _ (hmap n B A hA)) zero_le) le_rfl)

/-- Explicit finite-control lift for `rompelBaseInverter`: fixed overheads `(kGlue, sGlue, c, d)`
lift every `WithinSecondPreimageControl` adversary cleanly to `WithinInversionControl` without
constructed-reduction premises. -/
theorem exists_withinControlProfile_rompelBaseInverter {g : List Bool → List Bool}
    {outLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinSecondPreimageControl n B A →
        WithinInversionControl n
          ⟨B.tapes + kGlue, B.states + sGlue,
            seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩
          (rompelBaseInverter g outLen A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBits (encProd encBits encBits))
      fun p : ℕ × List Bool => do
        let x ← BitString.sampleList p.1
        let rBits ← BitString.sampleList (rompelTruncWidth p.1)
        let rawSeed ← BitString.sampleList (rompelSeedWidth p.1 (outLen p.1))
        return (x, rBits, rawSeed) := by
    realize_ppt [rompelSeedWidth]
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (List Bool × List Bool × List Bool) =>
        (z.1.1, z.2.1 ++
          wordAdjustAffineSeed z.1.1 (outLen z.1.1)
            (BitString.boundedBinaryValue z.1.1 z.2.2.1) z.1.2 (g z.2.1) z.2.2.2 ++
          z.2.2.1))
      (encProd (encProd encUnary encBits) (encProd encBits (encProd encBits encBits)))
      (encProd encUnary encBits) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool × List Bool)) × List Bool =>
        q.2.take q.1.1.1)
      (encProd (encProd (encProd encUnary encBits)
        (encProd encBits (encProd encBits encBits))) encBits) encBits := by
    realize_ppt
  exact exists_withinSecondPreimageControl_reduction hsamp hprep hpost fun A n zWord => by
    simp only [rompelBaseInverter, pmf_norm]

/-- **Self-contained finite-control OWF-to-inaccessible-entropy transfer** (`[HHRVW2020]`,
Claim 4.6, pp. 21–22): lifts a `Game.SuccWithin` bound on `inversionGame g` under
`WithinInversionControl` to `accessibleEscapeGame` on `rompelBaseEvalWord g outLen` under
`WithinSecondPreimageControl` with loss `4 * (n + 1) ^ c₀` and fixed `(kGlue, sGlue, c, d)`
overheads. -/
theorem succWithin_accessibleEscapeGame_rompelBase_controlWithin
    {c₀ : ℕ} {g : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (hlen : ∀ n w, w.length = n → (g w).length = outLen n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hInv : Game.SuccWithin (fun A n => ProbComp.eval (inversionGame g A n))
      WithinInversionControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (accessibleEscapeGame (rompelBaseEvalWord g outLen)
            (fun k => rompelBaseInLen k (outLen k)) (rompelAccessibleSet c₀ g outLen) A n))
        WithinSecondPreimageControl
        fun n B => ((4 * (n + 1) ^ c₀ : ℕ) : ℝ≥0) *
          ε n ⟨B.tapes + kGlue, B.states + sGlue,
            seqTime (fun m => 2 * gluePoly c d m) (keepPrepPostSteps c d B.profile)⟩ := by
  have houtLen : ComputableInPolyTime outLen encUnary encUnary := by
    rw [show outLen = fun n => (g (List.replicate n false)).length from
      funext fun n => (hlen n _ (List.length_replicate)).symm]
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_rompelBaseInverter hg houtLen
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hreal := rompelBase_escape_le_mul_inversion c₀ g outLen A n (hlen n)
  have hinv := NNReal.coe_le_coe.mpr
    (hInv n _ (rompelBaseInverter g outLen A) (hmap n B A hA))
  have hloss : (4 * (n + 1 : ℝ) ^ c₀) = (((4 * (n + 1) ^ c₀ : ℕ) : ℝ≥0) : ℝ) := by
    push_cast
    rfl
  rw [hloss] at hreal
  exact_mod_cast hreal.trans (mul_le_mul_of_nonneg_left hinv (by positivity))

end FiniteControlTransfers

section SharpnessAndRefutations

/-! ### Sharpness witnesses and unconditional lower/upper bounds -/

/-- Whenever `1 ≤ inLen n` and every `z : BitString (inLen n)` has `flipHeadBit (List.ofFn z)`
colliding outside `accSet n z`, `flipHeadBitFinder` escapes with exact probability `1`.
Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_accessibleEscapeGame_flipHead_eq_one
    (evalWord : ℕ → List Bool → List Bool) {inLen : ℕ → ℕ}
    (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    {n : ℕ} (hin : 1 ≤ inLen n)
    (hcol : ∀ z : BitString (inLen n),
      evalWord n (flipHeadBit (List.ofFn z)) = evalWord n (List.ofFn z))
    (hnotMem : ∀ z : BitString (inLen n),
      BitString.ofList (inLen n) (flipHeadBit (List.ofFn z)) ∉ accSet n z) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame evalWord inLen accSet flipHeadBitFinder n)) = 1 := by
  simp only [accessibleEscapeGame, flipHeadBitFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun zWord hz => ?_
  have hzLen : zWord.length = inLen n := BitString.length_of_mem_support_uniformList hz
  have hne : zWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hof : List.ofFn (BitString.ofList (inLen n) zWord) = zWord := BitString.ofFn_ofList hzLen
  have hlen' : (flipHeadBit zWord).length = inLen n :=
    (length_flipHeadBit_of_ne_nil hne).trans hzLen
  have hcol' : evalWord n (flipHeadBit zWord) = evalWord n zWord := by
    simpa only [hof] using hcol (BitString.ofList (inLen n) zWord)
  have hnotMem' :
      BitString.ofList (inLen n) (flipHeadBit zWord) ∉
        accSet n (BitString.ofList (inLen n) zWord) := by
    simpa only [hof] using hnotMem (BitString.ofList (inLen n) zWord)
  exact Game.succProbability_eq_one_iff.mpr
    (congrArg PMF.pure (decide_eq_true ⟨hlen', hcol', hnotMem'⟩))

/-- Unconditional singleton-set sharpness: when `1 ≤ inLen n`, `accSet n z = {z}`, and `evalWord n`
merely preserves collisions under flipping the leading bit, `flipHeadBitFinder` escapes `accSet`
with probability `1`. -/
theorem succProbability_accessibleEscapeGame_singleton_flipHead_eq_one
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ)
    {n : ℕ} (hin : 1 ≤ inLen n)
    (hcol : ∀ w : List Bool, w.length = inLen n → evalWord n (flipHeadBit w) = evalWord n w) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame evalWord inLen (fun _ z => ({z} : Finset (BitString (inLen _))))
        flipHeadBitFinder n)) = 1 := by
  refine succProbability_accessibleEscapeGame_flipHead_eq_one evalWord _ hin
    (fun z => hcol (List.ofFn z) List.length_ofFn) fun z => ?_
  rw [mem_singleton]
  intro heq
  have hlist : List.ofFn (BitString.ofList (inLen n) (flipHeadBit (List.ofFn z))) =
      List.ofFn z := congrArg List.ofFn heq
  have hne : (List.ofFn z : List Bool) ≠ [] :=
    List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (by simp; omega))
  rw [BitString.ofFn_ofList ((length_flipHeadBit_of_ne_nil hne).trans List.length_ofFn)] at hlist
  exact (flipHeadBit_ne_self (List.ofFn z)) hlist

/-- Full-fiber accessible sets `L x = fiberSet F (F x)` make escaping impossible
(`succProbability = 0`) for every adversary `A` (tight converse to minimal-accessible sharpness). -/
theorem succProbability_accessibleEscapeGame_fullFiber_eq_zero
    (evalWord : ℕ → List Bool → List Bool) (inLen outLen : ℕ → ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame evalWord inLen
        (fun k z =>
          fiberSet (wordToFinMap (inLen k) (outLen k) (evalWord k))
            (wordToFinMap (inLen k) (outLen k) (evalWord k) z))
        A n)) = 0 := by
  refine Game.succProbability_eq_zero_iff.mpr ?_
  simp only [accessibleEscapeGame, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun zWord hz => ?_).trans
    (PMF.bind_const _ _)
  have hzLen : zWord.length = inLen n := BitString.length_of_mem_support_uniformList hz
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun raw _ => ?_).trans
    (PMF.bind_const _ _)
  refine congrArg PMF.pure (Bool.eq_false_iff.mpr fun hdec => ?_)
  obtain ⟨hraw, heval, hnot⟩ := of_decide_eq_true hdec
  refine hnot ((mem_fiberSet _ _ _).mpr ?_)
  have hf1 : wordToFinMap (inLen n) (outLen n) (evalWord n) (BitString.ofList (inLen n) raw) =
      BitString.ofList (outLen n) (evalWord n raw) := by
    simp only [wordToFinMap, BitString.ofFn_ofList hraw]
  have hf2 : wordToFinMap (inLen n) (outLen n) (evalWord n) (BitString.ofList (inLen n) zWord) =
      BitString.ofList (outLen n) (evalWord n zWord) := by
    simp only [wordToFinMap, BitString.ofFn_ofList hzLen]
  rw [hf1, hf2, heval]

/-- Pair-swapping adversary for `randomCollisionGame`: maps `z₀` to `z₁` and every other word to
`z₀`. Uniform in `n` for each fixed pair `(z₀, z₁)`, whose bits are stored in the machine's finite
control. -/
@[expose]
def pairCollisionInverter (z₀ z₁ : List Bool) : ℕ → List Bool → ProbComp (List Bool) :=
  fun _ z => pure (if z == z₀ then z₁ else z₀)

/-- `pairCollisionInverter z₀ z₁` is uniform strict PPT on `encBits`. -/
theorem isPPT_pairCollisionInverter (z₀ z₁ : List Bool) :
    IsPPT encBits (pairCollisionInverter z₀ z₁) := by
  realize_ppt [pairCollisionInverter]

/-- Whenever `z₀ ≠ z₁` are `(inLen n)`-bit words colliding under `evalWord n`,
`pairCollisionInverter z₀ z₁` wins `randomCollisionGame` with probability at least `2 / 2 ^ inLen n`
(on both `z = z₀` and `z = z₁`). -/
theorem le_succProbability_randomCollisionGame_pair
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ) (n : ℕ)
    {z₀ z₁ : List Bool} (hne : z₀ ≠ z₁) (hz₀ : z₀.length = inLen n) (hz₁ : z₁.length = inLen n)
    (hcol : evalWord n z₀ = evalWord n z₁) :
    (2 : ℝ≥0) / (2 : ℝ≥0) ^ (inLen n) ≤
      Game.succProbability (ProbComp.eval
        (randomCollisionGame evalWord inLen (pairCollisionInverter z₀ z₁) n)) := by
  let S := BitString (inLen n)
  let x₀ : S := BitString.ofList (inLen n) z₀
  let x₁ : S := BitString.ofList (inLen n) z₁
  have hxne : x₀ ≠ x₁ := fun h => hne <| by
    have h2 := congrArg (List.ofFn : S → List Bool) h
    simpa only [x₀, x₁, BitString.ofFn_ofList hz₀, BitString.ofFn_ofList hz₁] using h2
  let out (x : S) : List Bool := if List.ofFn x == z₀ then z₁ else z₀
  let win (x : S) : Bool := decide
    ((out x).length = inLen n ∧ out x ≠ List.ofFn x ∧
      evalWord n (out x) = evalWord n (List.ofFn x))
  have heval_eq :
      ProbComp.eval (randomCollisionGame evalWord inLen (pairCollisionInverter z₀ z₁) n) =
        (PMF.uniformOfFintype S).bind fun x => PMF.pure (win x) := by
    have hmap : BitString.uniformList (inLen n) =
        (PMF.uniformOfFintype S).map (List.ofFn : S → List Bool) := rfl
    simp only [randomCollisionGame, pairCollisionInverter, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList, hmap, PMF.bind_map, Function.comp_def]
    rfl
  rw [heval_eq, Game.succProbability_uniform]
  have hx₀_true : win x₀ = true := by
    dsimp only [win, out, x₀]
    simp only [BitString.ofFn_ofList hz₀, beq_self_eq_true, ↓reduceIte, hz₁, hcol.symm]
    exact decide_eq_true ⟨trivial, hne.symm, trivial⟩
  have hx₁_true : win x₁ = true := by
    dsimp only [win, out, x₁]
    simp only [BitString.ofFn_ofList hz₁, beq_false_of_ne hne.symm, Bool.false_eq_true,
      ↓reduceIte, hz₀, hcol]
    exact decide_eq_true ⟨trivial, hne, trivial⟩
  have hsum :
      (2 : ℝ≥0) ≤ ∑ a : S, if win a = true then (1 : ℝ≥0) else 0 := by
    have hpair := Finset.add_le_sum (s := Finset.univ)
      (f := fun a : S => if win a = true then (1 : ℝ≥0) else 0)
      (fun _ _ => zero_le) (Finset.mem_univ x₀) (Finset.mem_univ x₁) hxne
    rw [hx₀_true, hx₁_true] at hpair
    simpa only [↓reduceIte, one_add_one_eq_two] using hpair
  have hpure (b : Bool) : Game.succProbability (PMF.pure b) = if b then (1 : ℝ≥0) else 0 := by
    cases b <;> simp [Game.succProbability]
  simp_rw [hpure]
  have hcard : (Fintype.card S : ℝ≥0) = (2 : ℝ≥0) ^ (inLen n) := by
    simp [S]
  rw [hcard]
  exact div_le_div_of_nonneg_right hsum zero_le

/-- Whenever `1 ≤ inLen n` and `evalWord n` is invariant under flipping the leading bit on
`(inLen n)`-bit words, `flipHeadBitFinder` wins `randomCollisionGame` with exact probability `1`.
Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_randomCollisionGame_flipHead_eq_one
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ)
    {n : ℕ} (hin : 1 ≤ inLen n)
    (hcol : ∀ w : List Bool, w.length = inLen n → evalWord n (flipHeadBit w) = evalWord n w) :
    Game.succProbability (ProbComp.eval
      (randomCollisionGame evalWord inLen flipHeadBitFinder n)) = 1 := by
  simp only [randomCollisionGame, flipHeadBitFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun xWord hx => ?_
  have hxLen : xWord.length = inLen n := BitString.length_of_mem_support_uniformList hx
  have hneNil : xWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen' : (flipHeadBit xWord).length = inLen n :=
    (length_flipHeadBit_of_ne_nil hneNil).trans hxLen
  exact Game.succProbability_eq_one_iff.mpr
    (congrArg PMF.pure (decide_eq_true ⟨hlen', flipHeadBit_ne_self xWord, hcol xWord hxLen⟩))

end SharpnessAndRefutations

end Cslib.Crypto
