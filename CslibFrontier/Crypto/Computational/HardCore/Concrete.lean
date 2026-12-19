/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.HardCore.NoUniversal
public import CslibFrontier.Crypto.Computational.OneWay.Control
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Last
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security and barriers for hard-core predicates

Original concrete-security infrastructure and quantitative counterparts layered atop
`Cslib.Crypto.HardCore` (`CslibFrontier/Crypto/Computational/HardCore.lean`) and
`Cslib.Crypto.appendPredicate` (`CslibFrontier/Crypto/Computational/HardCore/NoUniversal.lean`):

* **Conditional and finite-control PRG reductions
  (`indistinguishableWithin_uniform_of_predictor_within`,
  `exists_withinControlProfile_hardCorePredictor`,
  `indistinguishableWithin_hardCoreIdeal_of_control`,
  `indistinguishableWithin_uniform_of_control`):**
  Provides both the conditional `hmap`-parametric uniform step for `hardCorePredictor`
  and constructive finite-control accounting via `ControlTime.wrapControlProfile`
  (`ControlTime.Composition`), charging bit-appending preparation and polynomial-time
  trial-bit post-processing (`wrapSteps`, which adds `gluePoly c d k` target retention inside
  `prepareSteps` and evaluates `gluePoly c d` at the stage-1 step bound, hence degree `d` in
  the adversary's step profile `t`) with fixed `(kGlue, sGlue, c, d)` independent of the
  adversary, `f`, `predicate`, and `ε` (`#4088`).
* **Asymptotic recovery (`hardCore_of_controlWithin`, `hardCore_indistinguishable_of_controlWithin`,
  `hardCore_pseudorandomGenerator_of_controlWithin`):** Recover uniform strict-PPT `HardCore`,
  `ComputationallyIndistinguishable`, and `PseudorandomGenerator` from negligible finite-control
  bounds along polynomially bounded profiles. Note that `HardCore` gives predictors the seed length
  `n` in unary, strengthening `[Goldreich1998Fragments]` Definition 2.5.1
  (`HardCore` docstring in `HardCore.lean`).
* **Concrete `appendPredicate` inversion preservation
  (`exists_withinControlProfile_guessBitInverter`,
  `succWithin_inversionGame_appendPredicate_of_control`,
  `oneWay_appendPredicate_of_controlWithin`):**
  Reuses `WithinInversionControl` and `oneWay_of_controlWithin` (`OneWay.Control`) and tracks the
  two-stage `samplePrepare` overhead of `guessBitInverter` to transfer concrete `Game.SuccWithin`
  inversion hardness (with factor-`2` loss) to `appendPredicate f b`.
* **Concrete and finite-control barriers (`not_indistinguishableWithin_prediction_appendPredicate`,
  `not_indistinguishableWithin_hardCoreIdeal_appendPredicate`,
  `not_indistinguishableWithin_prediction_zero`, `not_indistinguishableWithin_prediction_id`):**
  Unconditional quantitative `2⁻¹` refutations parametric in `{Resource}` and `{Within}`, paired
  with explicit polynomially bounded `ControlProfile` adversary witnesses (`lastBitPredictor`,
  `lastTwoEqualDistinguisher`). `not_indistinguishableWithin_prediction_appendPredicate` captures
  the concrete prediction-refutation step after `[Goldreich2007DraftR4]` Exercise 7.8 (whose
  registered asymptotic endpoint is `OneWay.exists_oneWay_lastBit_eq` in `NoUniversal.lean`).

## Main definitions

* `Cslib.Crypto.lastTwoEqualDistinguisher`: PRG distinguisher returning `false` on words of length
  `< 2` and otherwise testing equality of the last two bits.

## Main results

* `Cslib.Crypto.indistinguishableWithin_uniform_of_predictor_within`: conditional algebraic
  helper (under caller-supplied `hmap`) lifting `predictionGame` unpredictability to
  `BitString.uniformList (n + 1)` (`indistinguishableWithin_uniform_of_control` is `hmap`-free).
* `Cslib.Crypto.exists_withinControlProfile_hardCorePredictor`: fixed finite-control machine
  overhead for `hardCorePredictor` at `ControlTime.wrapControlProfile`.
* `Cslib.Crypto.indistinguishableWithin_hardCoreIdeal_of_control`,
  `Cslib.Crypto.indistinguishableWithin_uniform_of_control`: concrete finite-control PRG transfer
  from prediction unpredictability.
* `Cslib.Crypto.hardCore_of_controlWithin`,
  `Cslib.Crypto.hardCore_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.hardCore_pseudorandomGenerator_of_controlWithin`: asymptotic recovery from concrete
  finite-control prediction security.
* `Cslib.Crypto.exists_withinControlProfile_guessBitInverter`,
  `Cslib.Crypto.succWithin_inversionGame_appendPredicate_of_control`,
  `Cslib.Crypto.oneWay_appendPredicate_of_controlWithin`: concrete and asymptotic `guessBitInverter`
  transfer for `appendPredicate`.
* `Cslib.Crypto.not_indistinguishableWithin_prediction_appendPredicate`,
  `Cslib.Crypto.exists_controlProfile_lastBitPredictor`,
  `Cslib.Crypto.advantage_hardCoreIdeal_appendPredicate_lastTwoEqualDistinguisher`,
  `Cslib.Crypto.not_indistinguishableWithin_hardCoreIdeal_appendPredicate`,
  `Cslib.Crypto.exists_controlProfile_lastTwoEqualDistinguisher`,
  `Cslib.Crypto.not_indistinguishableWithin_prediction_zero`,
  `Cslib.Crypto.not_indistinguishableWithin_prediction_id`: quantitative and finite-control `2⁻¹`
  separation barriers.

## References

* [O. Goldreich, *Foundations of Cryptography (Fragments of a Book – Version 2.03)*,
  1998 draft][Goldreich1998Fragments], Definition 2.5.1 (p. 54) and Theorem 3.4.1 (p. 91).
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft `r4.pdf` of
  March 2007][Goldreich2007DraftR4], Exercise 7.8, p. 306.
* Original concrete finite-control reductions and separation barriers (no external PDF locators).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Generic and finite-control `HardCore` PRG reduction and asymptotic recovery -/

/-- **Conditional hard-core ideal-hybrid step:** given `(SourceWithin, ε)` unpredictability of
`predictionGame f predicate`, transfers the concrete bound `n r ↦ ε n (mapRes n r)` to
`Game.IndistinguishableWithin` against `hardCoreIdeal f` under `hmap` admitting both fixed-trial
predictors `hardCorePredictor D false` and `hardCorePredictor D true`. -/
private theorem indistinguishableWithin_hardCoreIdeal_of_predictor_within
    {SourceResource TargetResource : Type*}
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r (D : Distinguisher), TargetWithin n r D →
      SourceWithin n (mapRes n r) (hardCorePredictor D false) ∧
      SourceWithin n (mapRes n r) (hardCorePredictor D true)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
      (fun D n => distinguishingGame (hardCoreIdeal f n) (D n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r D hD
  obtain ⟨h0, h1⟩ := hmap n r D hD
  have hadv0 :
      Game.guessingAdvantage
        (ProbComp.eval (predictionGame f predicate (hardCorePredictor D false) n)) ≤
        ε n (mapRes n r) :=
    hpred n (mapRes n r) _ h0
  have hadv1 :
      Game.guessingAdvantage
        (ProbComp.eval (predictionGame f predicate (hardCorePredictor D true) n)) ≤
        ε n (mapRes n r) :=
    hpred n (mapRes n r) _ h1
  refine (hardCore_advantage_le f predicate D n).trans ?_
  calc
    (Game.guessingAdvantage
          (ProbComp.eval (predictionGame f predicate (hardCorePredictor D false) n)) +
        Game.guessingAdvantage
          (ProbComp.eval (predictionGame f predicate (hardCorePredictor D true) n))) / 2
      ≤ (ε n (mapRes n r) + ε n (mapRes n r)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hadv0 hadv1) (by positivity)
    _ = ε n (mapRes n r) := add_self_div_two _

/-- **Conditional algebraic PRG helper:** given `(SourceWithin, ε)` unpredictability of
`predictionGame f predicate`, uniformity preservation `huniform` at every seed length, and a
caller-supplied `hmap` premise admitting both fixed-trial predictors
`hardCorePredictor D false` and `hardCorePredictor D true`, bounds distinguishing against
`BitString.uniformList (n + 1)` by `n r ↦ ε n (mapRes n r)`. Callers seeking an `hmap`-free
finite-control bound should use `indistinguishableWithin_uniform_of_control`. -/
theorem indistinguishableWithin_uniform_of_predictor_within
    {SourceResource TargetResource : Type*}
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r (D : Distinguisher), TargetWithin n r D →
      SourceWithin n (mapRes n r) (hardCorePredictor D false) ∧
      SourceWithin n (mapRes n r) (hardCorePredictor D true)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
      (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  have h := indistinguishableWithin_hardCoreIdeal_of_predictor_within hpred mapRes hmap
  simpa only [hardCoreIdeal_eq_uniformList (huniform _)] using h

/-- Explicit finite-control overhead for `hardCorePredictor`: fixed constants `(kGlue, sGlue, c, d)`
independent of `adversary`, `trial`, and `n` lift any `WithinDistinguisherControl` adversary `D` to
`hardCorePredictor D trial` at `ControlTime.wrapControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_hardCorePredictor :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher) (trial : Bool),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (wrapControlProfile kGlue sGlue c d B)
          (hardCorePredictor adversary trial) := by
  have htrial (trial : Bool) :
      ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
          WithinDistinguisherControl n B adversary →
          WithinDistinguisherControl n (wrapControlProfile k s c d B)
            (hardCorePredictor adversary trial) := by
    let prep : ℕ × List Bool → ℕ × List Bool := fun x => (x.1, x.2 ++ [trial])
    have hprep : ComputableInPolyTime prep
        (encProd encUnary encBits) (encProd encUnary encBits) := by
      realize_ppt [prep]
    let post : (ℕ × List Bool) × Bool → Bool := fun z => if z.2 then trial else !trial
    have hpost : ComputableInPolyTime post
        (encProd (encProd encUnary encBits) encBool) encBool := by
      fun_prop
    obtain ⟨k, s, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_wrap hprep hpost
    exact ⟨k, s, c, d, hc, hd, fun n B adversary hD =>
      (hwrap n B (fun p => adversary p.1 p.2) hD).congr fun x => by
        simp only [hardCorePredictor, trialPredictor, post, prep, ProbComp.eval_map]⟩
  obtain ⟨kF, sF, cF, dF, hcF, hdF, hF⟩ := htrial false
  obtain ⟨kT, sT, cT, dT, hcT, hdT, hT⟩ := htrial true
  let k := max kF kT
  let s := max sF sT
  let c := max cF cT
  let d := max dF dT
  refine ⟨k, s, c, d, le_trans hcF (le_max_left _ _), le_trans hdF (le_max_left _ _),
    fun n B adversary trial hD => ?_⟩
  have hmono {k₀ s₀ c₀ d₀ : ℕ} (hk : k₀ ≤ k) (hs : s₀ ≤ s) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
      (h : WithinDistinguisherControl n (wrapControlProfile k₀ s₀ c₀ d₀ B)
        (hardCorePredictor adversary trial)) :
      WithinDistinguisherControl n (wrapControlProfile k s c d B)
        (hardCorePredictor adversary trial) := by
    have hprof (m : ℕ) : wrapSteps c₀ d₀ B.profile m ≤ wrapSteps c d B.profile m :=
      seqTime_le
        (fun k' => prepareSteps_le hc hd
          (fun j => Nat.add_le_add_right (gluePoly_mono hc hd le_rfl) _) k')
        (fun k' => gluePoly_mono hc hd le_rfl) (gluePoly_mono_right c d) m
    exact h.mono (by dsimp [wrapControlProfile]; omega) (by dsimp [wrapControlProfile]; omega)
      fun a => hprof _
  cases trial
  · exact hmono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (hF n B adversary hD)
  · exact hmono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (hT n B adversary hD)

/-- **Concrete finite-control hard-core ideal hybrid:** fixed reduction overheads
`(kGlue, sGlue, c, d)` (uniform across `f`, `predicate`, `ε`, and `n`) lift any
`WithinDistinguisherControl` unpredictability bound `ε` on `predictionGame f predicate` to
distinguishing `f seed ++ [predicate seed]` from `hardCoreIdeal f n` at `wrapControlProfile`. -/
theorem indistinguishableWithin_hardCoreIdeal_of_control :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {f : List Bool → List Bool} {predicate : List Bool → Bool}
        {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun P n => ProbComp.eval (predictionGame f predicate P n))
          (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
          (fun D n => distinguishingGame (hardCoreIdeal f n) (D n))
          WithinDistinguisherControl
          (fun n B => ε n (wrapControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_hardCorePredictor
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun {f} {predicate} {ε} hpred =>
    indistinguishableWithin_hardCoreIdeal_of_predictor_within hpred
      (fun _ => wrapControlProfile kGlue sGlue c d)
      fun n B D hD => ⟨hmap n B D false hD, hmap n B D true hD⟩⟩

/-- **Concrete finite-control PRG transfer:** fixed reduction overheads `(kGlue, sGlue, c, d)`
lift any `WithinDistinguisherControl` unpredictability bound `ε` on `predictionGame f predicate`
(when `f` preserves uniform `n`-bit seeds) to pseudorandomness of
`seed ↦ f seed ++ [predicate seed]` against `BitString.uniformList (n + 1)`. -/
theorem indistinguishableWithin_uniform_of_control :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {f : List Bool → List Bool} {predicate : List Bool → Bool},
        (∀ n, (BitString.uniformList n).map f = BitString.uniformList n) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin
            (fun P n => ProbComp.eval (predictionGame f predicate P n))
            (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε →
          Game.IndistinguishableWithin
            (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
            (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
            WithinDistinguisherControl
            (fun n B => ε n (wrapControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_hardCorePredictor
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun {f} {predicate} huniform {ε} hpred =>
    indistinguishableWithin_uniform_of_predictor_within huniform hpred
      (fun _ => wrapControlProfile kGlue sGlue c d)
      fun n B D hD => ⟨hmap n B D false hD, hmap n B D true hD⟩⟩

/-- Recover asymptotic `HardCore` from efficient predicate evaluation and concrete
`WithinDistinguisherControl` unpredictability whose error surface is negligible for every
polynomially bounded step profile. -/
theorem hardCore_of_controlWithin {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hp : ComputableInPolyTime predicate encBits encBool)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    HardCore f predicate := by
  refine HardCore.of_unpredictable hp fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hpred n B adversary (hw n)

/-- Recover asymptotic `ComputationallyIndistinguishable` against `hardCoreIdeal f` directly from
concrete `WithinDistinguisherControl` prediction bounds. -/
theorem hardCore_indistinguishable_of_controlWithin
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable
      (generatorEnsemble fun seed => f seed ++ [predicate seed]) (hardCoreIdeal f) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hind⟩ := indistinguishableWithin_hardCoreIdeal_of_control
  exact indistinguishable_of_controlWithin (by simpa only [eval_prgRealGame] using hind hpred)
    fun B hB => hneg _ (polynomiallyBounded_wrapSteps hB)

/-- Recover `PseudorandomGenerator` (`n + 1` output length) directly from efficient `f` and
`predicate`, uniformity preservation (which implies length preservation), and negligible
finite-control prediction error. -/
theorem hardCore_pseudorandomGenerator_of_controlWithin
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hp : ComputableInPolyTime predicate encBits encBool)
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    PseudorandomGenerator (fun seed => f seed ++ [predicate seed]) (fun n => n + 1) := by
  have hlen : ∀ word, (f word).length = word.length := fun word => by
    have hmem : word ∈ (BitString.uniformList word.length).support :=
      BitString.mem_support_uniformList_iff.mpr rfl
    have hmap : f word ∈ ((BitString.uniformList word.length).map f).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨word, hmem, rfl⟩
    rw [huniform] at hmap
    exact BitString.length_of_mem_support_uniformList hmap
  exact (hardCore_of_controlWithin hp hpred hneg).pseudorandomGenerator hf hlen huniform

/-! ### 2. Finite-control `appendPredicate` inversion preservation -/

/-- Explicit finite-control overhead for `guessBitInverter`: fixed reduction constants
`(kGlue, sGlue, c, d)` lift any `WithinInversionControl` inverter `I` to `guessBitInverter I` at
profile `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_guessBitInverter :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Inverter),
        WithinInversionControl n B adversary →
        WithinInversionControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (guessBitInverter adversary) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBool fun _ => ProbComp.uniform Bool := by
    realize_ppt
  let prep : (ℕ × List Bool) × Bool → ℕ × List Bool := fun z => (z.1.1, z.1.2 ++ [z.2])
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsamp hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hI =>
    (h n B (fun x => adversary x.1 x.2) hI).congr fun x => by
      simp only [guessBitInverter, prep, ProbComp.eval_bind]⟩

/-- Concrete finite-control inversion preservation under `appendPredicate`: fixed reduction
constants `(kGlue, sGlue, c, d)` lift any `WithinInversionControl` success bound `ε` on
`inversionGame f` to `2 * ε n (samplePrepareControlProfile kGlue sGlue c d B)` on
`inversionGame (appendPredicate f b)`. -/
theorem succWithin_inversionGame_appendPredicate_of_control :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {f : List Bool → List Bool} (b : List Bool → Bool) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n))
          WithinInversionControl ε →
        Game.SuccWithin (fun I n => ProbComp.eval (inversionGame (appendPredicate f b) I n))
          WithinInversionControl
          (fun n B => 2 * ε n (samplePrepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_guessBitInverter
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {f} b {ε} hinv => ?_⟩
  simpa using hinv.of_reduction guessBitInverter
    (fun _ => samplePrepareControlProfile kGlue sGlue c d) (fun _ _ => 2) (fun _ _ => 0) hmap
    fun n _ adversary _ => by
      simpa using succProbability_inversionGame_appendPredicate_le f b adversary n

/-- Recover asymptotic `OneWay (appendPredicate f b)` directly from concrete
`WithinInversionControl` inversion security of `f` and efficient evaluation of `f` and `b`. -/
theorem oneWay_appendPredicate_of_controlWithin
    {f : List Bool → List Bool} {b : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hb : ComputableInPolyTime b encBits encBool)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n))
      WithinInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWay (appendPredicate f b) :=
  (oneWay_of_controlWithin hf hinv hneg).appendPredicate hb

/-! ### 3. Unconditional concrete and finite-control separation barriers -/

/-- Unconditional concrete separation on `appendPredicate f b` (the concrete prediction-refutation
step after `[Goldreich2007DraftR4]`, Ex. 7.8): whenever `Within n r₀ lastBitPredictor`,
concrete prediction indistinguishability for `b` from `appendPredicate f b` fails for every
`ε n r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_prediction_appendPredicate {Resource : Type*}
    (f : List Bool → List Bool) (b : List Bool → Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ lastBitPredictor) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (predictionGame (appendPredicate f b) b P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ lastBitPredictor hWithin ?_
  have hadv :
      Game.advantage (ProbComp.eval (predictionGame (appendPredicate f b) b lastBitPredictor n))
        (PMF.uniformOfFintype Bool) = (2 : ℝ≥0)⁻¹ := by
    simpa [Game.guessingAdvantage, one_div] using
      predictionAdvantage_lastBitPredictor f b n
  exact hε.trans_eq hadv.symm

/-- Fixed polynomially bounded `ControlProfile` witnessing `lastBitPredictor` at every length
`n`. -/
theorem exists_controlProfile_lastBitPredictor :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ n, WithinDistinguisherControl n B₀ lastBitPredictor := by
  have hPPT : IsPPT encBool lastBitPredictor := (ComputableInPolyTime.bitsGetLastD false).isPPT
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn hPPT
  exact ⟨B₀, hB₀, fun n => hw n⟩

/-- PRG distinguisher returning `false` on words of length `< 2` and otherwise checking equality of
the last two bits of a `List Bool` word. -/
@[expose] def lastTwoEqualDistinguisher : Distinguisher :=
  fun _ word =>
    let tail := word.reverse.take 2
    pure (tail == [true, true] || tail == [false, false])

private theorem isPPT_lastTwoEqualDistinguisher : IsPPT encBool lastTwoEqualDistinguisher := by
  unfold lastTwoEqualDistinguisher
  ppt

/-- Fixed polynomially bounded `ControlProfile` witnessing `lastTwoEqualDistinguisher` at every
length `n`. -/
theorem exists_controlProfile_lastTwoEqualDistinguisher :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ n, WithinDistinguisherControl n B₀ lastTwoEqualDistinguisher := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lastTwoEqualDistinguisher
  exact ⟨B₀, hB₀, fun n => hw n⟩

/-- `lastTwoEqualDistinguisher` distinguishes `appendPredicate f b` extended by `b` from
`hardCoreIdeal (appendPredicate f b)` with exact advantage `2⁻¹` at every length `n`. -/
theorem advantage_hardCoreIdeal_appendPredicate_lastTwoEqualDistinguisher
    (f : List Bool → List Bool) (b : List Bool → Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed])
          lastTwoEqualDistinguisher n))
        (distinguishingGame (hardCoreIdeal (appendPredicate f b) n)
          (lastTwoEqualDistinguisher n)) = (2 : ℝ≥0)⁻¹ := by
  have tailCheck (u : List Bool) (x y : Bool) :
      let tail := (u ++ [x] ++ [y]).reverse.take 2
      (tail == [true, true] || tail == [false, false]) = (y == x) := by
    have hrev : (u ++ [x] ++ [y]).reverse = y :: x :: u.reverse := by
      simp [List.append_assoc]
    simp only [hrev, List.take_succ_cons, List.take_zero]
    cases x <;> cases y <;> decide
  have hreal : ProbComp.eval (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed])
      lastTwoEqualDistinguisher n) = PMF.pure true := by
    rw [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [Function.comp_def, lastTwoEqualDistinguisher, appendPredicate, ProbComp.eval_pure,
      tailCheck, beq_self_eq_true, PMF.bind_const]
  have hideal : distinguishingGame (hardCoreIdeal (appendPredicate f b) n)
      (lastTwoEqualDistinguisher n) = PMF.uniformOfFintype Bool := by
    simp only [distinguishingGame_eq_bind, hardCoreIdeal, Probability.PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    have hstep (s : List Bool) :
        ((PMF.uniformOfFintype Bool).map fun bit => appendPredicate f b s ++ [bit]).bind
          (fun word => ProbComp.eval (lastTwoEqualDistinguisher n word)) =
          PMF.uniformOfFintype Bool := by
      rw [PMF.bind_map]
      simp only [Function.comp_def, lastTwoEqualDistinguisher, appendPredicate, ProbComp.eval_pure]
      simp only [tailCheck (f s) (b s)]
      simpa only [Bool.beq_comm, PMF.pure_map] using
        Game.uniform_bool_bind_map_beq_const (PMF.pure (b s))
    simp_rw [hstep, PMF.bind_const]
  rw [hreal, hideal]
  exact Game.advantage_pure_true_uniformBool

/-- Unconditional concrete PRG refutation for `appendPredicate f b` extended by `b`: whenever
`Within n r₀ lastTwoEqualDistinguisher` and `ε n r₀ < 2⁻¹`, concrete PRG indistinguishability from
`hardCoreIdeal (appendPredicate f b)` fails. -/
theorem not_indistinguishableWithin_hardCoreIdeal_appendPredicate {Resource : Type*}
    (f : List Bool → List Bool) (b : List Bool → Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ lastTwoEqualDistinguisher) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval
          (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed]) D m))
        (fun D m => distinguishingGame (hardCoreIdeal (appendPredicate f b) m) (D m))
        Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ lastTwoEqualDistinguisher hWithin ?_
  simpa only [advantage_hardCoreIdeal_appendPredicate_lastTwoEqualDistinguisher] using hε

/-- At seed length `0`, the only seed is `[]`, so constant prediction `fun _ _ => pure (b [])` wins
`predictionGame f b` with certainty and achieves advantage `2⁻¹`, refuting concrete `0`-length
indistinguishability below `2⁻¹` even for pairs such as `(fun _ => [], fun w => w.headD false)`
that are perfectly hard-core for all positive seed lengths `n + 1`. -/
theorem not_indistinguishableWithin_prediction_zero {Resource : Type*}
    (f : List Bool → List Bool) (b : List Bool → Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {r₀ : Resource}
    (hWithin : Within 0 r₀ (fun _ _ => pure (b []))) (hε : ε 0 r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (predictionGame f b P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt 0 r₀ (fun _ _ => pure (b [])) hWithin ?_
  have hgame : ProbComp.eval (predictionGame f b (fun _ _ => pure (b [])) 0) = PMF.pure true := by
    simp [predictionGame, predictionExperiment, BitString.eval_sampleList,
      BitString.uniformList_zero]
  rw [hgame]
  exact hε.trans_eq Game.advantage_pure_true_uniformBool.symm

/-- For the identity function `id`, predicting `b` directly from the image achieves advantage `2⁻¹`
at every seed length `n`, refuting concrete `predictionGame id b` security below `2⁻¹`. -/
theorem not_indistinguishableWithin_prediction_id {Resource : Type*}
    (b : List Bool → Bool) (Within : ℕ → Resource → Distinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (fun _ y => pure (b y))) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (predictionGame id b P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ (fun _ y => pure (b y)) hWithin ?_
  have hgame : ProbComp.eval (predictionGame id b (fun _ y => pure (b y)) n) = PMF.pure true := by
    simp only [predictionGame, predictionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.pure_bind, id_eq, BEq.rfl]
    change (BitString.uniformList n).map (fun _ => true) = PMF.pure true
    exact PMF.map_const _ _
  rw [hgame]
  exact hε.trans_eq Game.advantage_pure_true_uniformBool.symm

end Cslib.Crypto
