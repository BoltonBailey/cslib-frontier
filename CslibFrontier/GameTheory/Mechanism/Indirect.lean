/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.VCG
public import CslibFrontier.GameTheory.Strategic.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate

/-!
# Incomplete-information games, indirect mechanisms, and the revelation principles

In §9.4 and §9.6 of [Nisan2007], direct-revelation mechanisms are placed inside the broader
framework of indirect (nondirect) protocols in which players hold private types `tᵢ ∈ Tᵢ` and
choose actions `xᵢ ∈ Xᵢ`:

* **Games with strict incomplete information** (`IncompleteInfoGame`, [Nisan2007],
  Definition 9.21): each player `i : ι` has a type space `T i`, an action space `X i`, and a
  private-value utility `utility i : T i → (∀ j, X j) → ℝ`. A strategy profile
  `s : ∀ i, T i → X i` is a *dominant-strategy equilibrium* (`IsDominantStrategyEquilibrium`) when
  each `s i (t i)` maximizes utility against all opponent action profiles, and an *ex-post Nash
  equilibrium* (`IsExPostNash`, Definition 9.22) when `fun j => s j (t j)` is a pure Nash
  equilibrium of the full-information game at every type profile `t`
  (`isExPostNash_iff_forall_isPureNash`).
* **Proposition 9.23**
  (`IncompleteInfoGame.IsExPostNash.isDominantStrategyEquilibrium_restrictRange`):
  restricting each player's action space `X i` to the actual range `Set.range (s i)` turns any
  ex-post Nash equilibrium `s` into a dominant-strategy equilibrium.
* **Indirect mechanisms and the Dominant-Strategy / Ex-Post-Nash Revelation Principles**
  (`IndirectMechanism`, defined in `CslibFrontier.GameTheory.Mechanism.VCG`, Definition 9.24,
  Proposition 9.25 and Corollary 9.26): an indirect mechanism chooses an outcome `outcome x : Ω`
  and payments `payment x : ι → ℝ` from action profiles `x : ∀ i, X i`. Composing `M` with a
  dominant-strategy or ex-post-Nash equilibrium `s` yields the direct mechanism `M.revelation s`
  (`X' = T`) implementing the same social choice function `t ↦ M.outcome (fun j => s j (t j))`
  truthfully (`revelation_isTruthful`, `revelation_isTruthful_of_isExPostNash`,
  `exists_truthful_of_implementsInDominantStrategies`, `exists_truthful_of_implementsInExPostNash`)
  with identical equilibrium payments, and likewise yields a DSIC direct mechanism on restricted
  type or valuation domains (`IndirectMechanism.revelation_isDSICOn_of_isExPostNash`).
* **Bayesian games, interim truthfulness and the Bayesian Revelation Principle**
  (`BayesianGame`, `BayesianMechanism`, `Mechanism.InterimTruthfulOn`, `Mechanism.IsBICOn`,
  [Nisan2007], Definitions 9.40–9.43 and
  Proposition 9.44; [Harsanyi1967]; [Myerson1981]): adding independent prior measures
  `prior : ∀ i, Measure (T i)` (with discrete `PMF` specialization `BayesianGame.ofPMF`) defines
  interim utility via `Measure.pi` and Bayes–Nash equilibrium (`BayesianGame.IsBayesNashOn`),
  with the raw comparisons `BayesianGame.InterimOptimalOn` bridged
  to `SingleParameter.Mechanism.InterimOptimal`
  (`SingleParameter.Mechanism.interimOptimal_iff_toBayesianGame`). Under independent probability
  priors `[∀ i, IsProbabilityMeasure (M.prior i)]` and integrable interim utilities
  (`BayesianMechanism.ImplementsInBayesNash`), composing `(M, s)` yields a truthful direct
  `BayesianMechanism` (`M.revelation s`) with probability priors, integrable truthful interim
  utilities, identical ex-post and interim payment integrals, and identical ex-ante expected
  payments whenever equilibrium payments are product-measure integrable
  (`BayesianMechanism.exists_truthful_of_implementsInBayesNash`,
  `BayesianMechanism.revelation_integral_payment_eq`; see
  `BayesianMechanism.exists_truthful_hasIntegrableInterimPayment` for all-types interim-payment
  slice integrability), derived from the general measure-theoretic integral-preservation steps
  (`BayesianMechanism.revelation_isTruthful`, `BayesianMechanism.revelation_interimPayment_eq`,
  and `IndirectMechanism.revelation_interimTruthfulOn`).

## Main definitions

* `IncompleteInfoGame`: strict incomplete-information game ([Nisan2007], Definition 9.21).
* `IncompleteInfoGame.IsDominantStrategy`, `IncompleteInfoGame.IsDominantStrategyEquilibrium`,
  `IncompleteInfoGame.IsExPostNash`: equilibrium concepts ([Nisan2007], Definition 9.22).
* `IncompleteInfoGame.fullInfoCostGame`, `IncompleteInfoGame.restrictRange`: full-information slice
  and range-restricted game ([Nisan2007], Proposition 9.23).
* `IndirectMechanism.toIncompleteInfoGame`, `IndirectMechanism.ImplementsInDominantStrategies`,
  `IndirectMechanism.ImplementsInExPostNash`, `IndirectMechanism.IsTruthful`: game-theoretic
  semantics and implementation predicates on `IndirectMechanism` ([Nisan2007], Definition 9.24 and
  Proposition 9.25).
* `BayesianGame`, `BayesianGame.ofPMF`, `BayesianGame.interimUtility`,
  `BayesianGame.HasIntegrableUtilityOn`, `BayesianGame.HasIntegrableUtility`,
  `BayesianGame.InterimOptimalOn`, `BayesianGame.InterimOptimal`: interim comparisons.
* `BayesianGame.IsBayesNashOn`: equilibrium with supported probability priors and integrable
  deviations ([Nisan2007], Definitions 9.40–9.41).
* `SingleParameter.Mechanism.toBayesianGame`: single-parameter mechanisms as Bayesian games.
* `BayesianMechanism`, `BayesianMechanism.toBayesianGame`,
  `BayesianMechanism.HasIntegrableInterimPayment`, `BayesianMechanism.ImplementsInBayesNash`,
  `BayesianMechanism.revelation`, `BayesianMechanism.IsTruthful`,
  `BayesianMechanism.interimPayment`: Bayesian mechanisms ([Nisan2007], Definitions 9.42–9.43).
* `Mechanism.interimUtility`, `Mechanism.HasIntegrableUtilityOn`, `Mechanism.HasIntegrableUtility`,
  `Mechanism.InterimTruthfulOn`, `Mechanism.InterimTruthful`: interim reporting inequalities.
* `Mechanism.IsBICOn`: Bayesian incentive compatibility on valuation domains
  `V : ι → Set (Ω → ℝ)`.

## Main results

* `IncompleteInfoGame.isExPostNash_iff_forall_isPureNash`: ex-post Nash equilibria are profiles
  that are pure Nash at every type profile.
* `IncompleteInfoGame.IsExPostNash.isDominantStrategyEquilibrium_restrictRange`:
  **Proposition 9.23** of [Nisan2007].
* `IndirectMechanism.revelation_isTruthful`,
  `IndirectMechanism.exists_truthful_of_implementsInDominantStrategies`: **Proposition 9.25
  (Dominant-Strategy Revelation Principle)** of [Nisan2007].
* `IndirectMechanism.revelation_isTruthful_of_isExPostNash`,
  `IndirectMechanism.exists_truthful_of_implementsInExPostNash`,
  `IndirectMechanism.revelation_isDSICOn_of_isExPostNash`: **Corollary 9.26 (Ex-Post-Nash
  Revelation Principle)** of [Nisan2007].
* `BayesianGame.interimOptimal_of_isExPostNash`: under integrability, ex-post Nash implies the
  interim inequalities without requiring probability priors ([Nisan2007], §9.6.1).
* `SingleParameter.Mechanism.interimOptimal_iff_toBayesianGame`: bridge between
  `SingleParameter.Mechanism.InterimOptimal` and `BayesianGame.InterimOptimalOn`.
* `BayesianMechanism.revelation_isTruthful`, `BayesianMechanism.revelation_interimPayment_eq`,
  `BayesianMechanism.revelation_hasIntegrableUtility`,
  `BayesianMechanism.revelation_hasIntegrableInterimPayment_iff`,
  `IndirectMechanism.revelation_hasIntegrableUtilityOn`,
  `IndirectMechanism.revelation_interimTruthfulOn`: direct simulation preserves integrability
  and the interim reporting inequalities.
* `IndirectMechanism.revelation_isBICOn`: direct simulation transfers `IsBayesNashOn` to `IsBICOn`.
* `BayesianMechanism.interimUtility_eq_sub_interimPayment`,
  `BayesianMechanism.integral_payment_eq_integral_interimPayment`,
  `BayesianMechanism.revelation_integral_payment_eq`,
  `BayesianMechanism.exists_truthful_of_implementsInBayesNash`,
  `BayesianMechanism.exists_truthful_hasIntegrableInterimPayment`: **Proposition 9.44 (Bayesian
  Revelation Principle)** of [Nisan2007] with independent probability priors and integrable utility
  and payment expectations.

## References

* [N. Nisan, *Introduction to mechanism design (for computer scientists)*][Nisan2007]
* [J. C. Harsanyi, *Games with incomplete information played by ``Bayesian''
  players*][Harsanyi1967]
* [P. Dasgupta, P. Hammond, E. Maskin, *The implementation of social choice
  rules*][DasguptaHammondMaskin1979]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory

/-! ### Strict incomplete-information games (§9.4.1, Definitions 9.21–9.22, Proposition 9.23) -/

/-- A game with independent private values and **strict incomplete information** ([Nisan2007],
Definition 9.21): player `i : ι` holds a private type `tᵢ : T i`, chooses an action `xᵢ : X i`, and
receives real-valued utility `utility i tᵢ x`. -/
structure IncompleteInfoGame (ι : Type*) (T X : ι → Type*) where
  /-- `utility i tᵢ x` is player `i`'s utility at private type `tᵢ` and action profile `x`. -/
  utility : ∀ i, T i → (∀ j, X j) → ℝ

namespace IncompleteInfoGame

variable {ι : Type*} {T X : ι → Type*} (G : IncompleteInfoGame ι T X)

/-- At a fixed type profile `t`, `G` induces a full-information strategic `CostGame` with costs
`-G.utility i (t i) x`. -/
def fullInfoCostGame (t : ∀ i, T i) : CostGame ι X where
  cost i x := -G.utility i (t i) x

@[simp] theorem fullInfoCostGame_cost (t : ∀ i, T i) (i : ι) (x : ∀ j, X j) :
    (G.fullInfoCostGame t).cost i x = -G.utility i (t i) x := by rfl

section Equilibrium

variable [DecidableEq ι]

/-- Strategy `si : T i → X i` is a **(weakly) dominant strategy** for player `i` ([Nisan2007],
Definition 9.22): for every private type `ti` and every action profile `x`, playing `si ti` gives
`i` at least as much utility as `x i`. -/
@[expose] def IsDominantStrategy (i : ι) (si : T i → X i) : Prop :=
  ∀ (ti : T i) (x : ∀ j, X j), G.utility i ti x ≤ G.utility i ti (Function.update x i (si ti))

/-- Equivalent two-deviation phrasing matching [Nisan2007], Definition 9.22 verbatim:
`uᵢ(tᵢ, x'ᵢ, x₋ᵢ) ≤ uᵢ(tᵢ, sᵢ(tᵢ), x₋ᵢ)`. -/
theorem isDominantStrategy_iff {i : ι} {si : T i → X i} :
    G.IsDominantStrategy i si ↔
      ∀ (ti : T i) (x : ∀ j, X j) (xi' : X i),
        G.utility i ti (Function.update x i xi') ≤ G.utility i ti (Function.update x i (si ti)) :=
  ⟨fun h ti x xi' => by simpa only [Function.update_idem] using h ti (Function.update x i xi'),
    fun h ti x => by simpa only [Function.update_eq_self] using h ti x (x i)⟩

/-- A strategy profile `s` is a **dominant-strategy equilibrium** if every `s i` is a dominant
strategy ([Nisan2007], Definition 9.22). -/
@[expose] def IsDominantStrategyEquilibrium (s : ∀ i, T i → X i) : Prop :=
  ∀ i, G.IsDominantStrategy i (s i)

/-- A strategy profile `s` is an **ex-post Nash equilibrium** ([Nisan2007], Definition 9.22): at
every type profile `t`, no player `i` can increase `G.utility i (t i)` by unilaterally deviating
from `s i (t i)` to another action `xi'`. -/
@[expose] def IsExPostNash (s : ∀ i, T i → X i) : Prop :=
  ∀ (i : ι) (t : ∀ j, T j) (xi' : X i),
    G.utility i (t i) (Function.update (fun j => s j (t j)) i xi') ≤
      G.utility i (t i) (fun j => s j (t j))

/-- `s` is an ex-post Nash equilibrium iff at every type profile `t`, the induced action profile
`fun j => s j (t j)` is a pure Nash equilibrium of `G.fullInfoCostGame t`. -/
theorem isExPostNash_iff_forall_isPureNash {s : ∀ i, T i → X i} :
    G.IsExPostNash s ↔ ∀ t, (G.fullInfoCostGame t).IsPureNash (fun j => s j (t j)) := by
  simp only [IsExPostNash, CostGame.IsPureNash, fullInfoCostGame, neg_le_neg_iff]
  exact ⟨fun h t i a => h i t a, fun h i t a => h t i a⟩

variable {G}

/-- Every dominant-strategy equilibrium is an ex-post Nash equilibrium. -/
theorem IsDominantStrategyEquilibrium.isExPostNash {s : ∀ i, T i → X i}
    (hs : G.IsDominantStrategyEquilibrium s) : G.IsExPostNash s := by
  intro i t xi'
  have h := (G.isDominantStrategy_iff.1 (hs i)) (t i) (fun j => s j (t j)) xi'
  rwa [Function.update_eq_self] at h

/-- Restrict each player's action space to the actual range `Set.range (s i)` of its strategy
`s i` ([Nisan2007], Proposition 9.23). -/
def restrictRange (G : IncompleteInfoGame ι T X) (s : ∀ i, T i → X i) :
    IncompleteInfoGame ι T (fun i => Set.range (s i)) where
  utility i ti x := G.utility i ti fun j => (x j : X j)

omit [DecidableEq ι] in
@[simp] theorem restrictRange_utility (G : IncompleteInfoGame ι T X) (s : ∀ i, T i → X i)
    (i : ι) (ti : T i) (x : ∀ j, Set.range (s j)) :
    (G.restrictRange s).utility i ti x = G.utility i ti fun j => (x j : X j) := by rfl

/-- **Proposition 9.23** of [Nisan2007]: if `s` is an ex-post Nash equilibrium of `G`, then
restricting each action space `X i` to `Set.range (s i)` makes `s` (viewed via
`Set.rangeFactorization`) a dominant-strategy equilibrium of `G.restrictRange s`. -/
theorem IsExPostNash.isDominantStrategyEquilibrium_restrictRange {s : ∀ i, T i → X i}
    (hs : G.IsExPostNash s) :
    (G.restrictRange s).IsDominantStrategyEquilibrium
      (fun i => Set.rangeFactorization (s i)) := by
  intro i ti x
  choose t₀ ht₀ using fun j => (x j).property
  let t : ∀ j, T j := Function.update t₀ i ti
  have h1 : (fun j => (x j : X j)) =
      Function.update (fun j => s j (t j)) i (x i : X i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      simp only [t, Function.update_of_ne hj, ht₀ j]
  have h2 : (fun j => ((Function.update x i (Set.rangeFactorization (s i) ti) j :
      Set.range (s j)) : X j)) = fun j => s j (t j) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [t, Function.update_self, Set.subtypeVal_rangeFactorization]
    · simp only [t, Function.update_of_ne hj, ht₀ j]
  simp only [restrictRange, h1, h2]
  simpa only [t, Function.update_self] using hs i t (x i : X i)

end Equilibrium

end IncompleteInfoGame

/-! ### Indirect mechanisms and Dominant-Strategy / Ex-Post Revelation Principles (§9.4.2–9.4.3) -/

namespace IndirectMechanism

variable {ι Ω : Type*} {T X : ι → Type*}

/-- The game with strict incomplete information induced by `M` under private-value valuations
`val : ∀ i, T i → Ω → ℝ` ([Nisan2007], Definition 9.24): `uᵢ(tᵢ, x) = vᵢ(tᵢ, a(x)) − pᵢ(x)`. -/
def toIncompleteInfoGame (M : IndirectMechanism ι X Ω) (val : ∀ i, T i → Ω → ℝ) :
    IncompleteInfoGame ι T X where
  utility i ti x := val i ti (M.outcome x) - M.payment x i

@[simp] theorem toIncompleteInfoGame_utility (M : IndirectMechanism ι X Ω)
    (val : ∀ i, T i → Ω → ℝ) (i : ι) (ti : T i) (x : ∀ j, X j) :
    (M.toIncompleteInfoGame val).utility i ti x = val i ti (M.outcome x) - M.payment x i := by rfl

section Implementation

variable [DecidableEq ι]

/-- `M` **implements `f` in dominant strategies** for valuations `val` if some dominant-strategy
equilibrium `s` of `M.toIncompleteInfoGame val` satisfies `M.outcome (s t) = f t` everywhere
([Nisan2007], Definition 9.24). -/
@[expose] def ImplementsInDominantStrategies (M : IndirectMechanism ι X Ω)
    (val : ∀ i, T i → Ω → ℝ) (f : (∀ i, T i) → Ω) : Prop :=
  ∃ s : ∀ i, T i → X i,
    (M.toIncompleteInfoGame val).IsDominantStrategyEquilibrium s ∧
      ∀ t, M.outcome (fun j => s j (t j)) = f t

/-- `M` **implements `f` in ex-post Nash equilibrium** for valuations `val` if some ex-post Nash
equilibrium `s` of `M.toIncompleteInfoGame val` satisfies `M.outcome (s t) = f t` everywhere
([Nisan2007], Definition 9.24). -/
@[expose] def ImplementsInExPostNash (M : IndirectMechanism ι X Ω)
    (val : ∀ i, T i → Ω → ℝ) (f : (∀ i, T i) → Ω) : Prop :=
  ∃ s : ∀ i, T i → X i,
    (M.toIncompleteInfoGame val).IsExPostNash s ∧
      ∀ t, M.outcome (fun j => s j (t j)) = f t

/-- A direct mechanism `D : IndirectMechanism ι T Ω` (`X = T`) is **incentive compatible
(truthful)** for valuations `val` if truthful reporting `fun _ => id` is a dominant-strategy
equilibrium. -/
@[expose] def IsTruthful (D : IndirectMechanism ι T Ω) (val : ∀ i, T i → Ω → ℝ) : Prop :=
  (D.toIncompleteInfoGame val).IsDominantStrategyEquilibrium fun _ => id

/-- `D.IsTruthful val` is equivalent to `D.IsDSICOn val (fun _ => Set.univ)`. -/
theorem isTruthful_iff_isDSICOn_univ {D : IndirectMechanism ι T Ω} {val : ∀ i, T i → Ω → ℝ} :
    D.IsTruthful val ↔ D.IsDSICOn val (fun _ => Set.univ) :=
  ⟨fun h i t ti _ _ => h i ti t, fun h i ti t => h i t ti (fun _ => trivial) trivial⟩

/-- **Corollary 9.26 (Ex-Post-Nash Revelation Principle, direct form)** ([Nisan2007], p. 225):
if `s` is an ex-post Nash equilibrium of `M` under `val`, then restricting action spaces to
`Set.range (s i)` (Proposition 9.23) and simulating `s` makes `M.revelation s` truthful in
dominant strategies. -/
theorem revelation_isTruthful_of_isExPostNash {M : IndirectMechanism ι X Ω}
    {val : ∀ i, T i → Ω → ℝ} {s : ∀ i, T i → X i}
    (hs : (M.toIncompleteInfoGame val).IsExPostNash s) :
    (M.revelation s).IsTruthful val := by
  have hdom := hs.isDominantStrategyEquilibrium_restrictRange
  intro i ti t
  have h := hdom i ti (fun j => Set.rangeFactorization (s j) (t j))
  have h1 : (fun j => ((Set.rangeFactorization (s j) (t j) : Set.range (s j)) : X j)) =
      fun j => s j (t j) := rfl
  have h2 : (fun j => ((Function.update (fun k => Set.rangeFactorization (s k) (t k)) i
      (Set.rangeFactorization (s i) ti) j : Set.range (s j)) : X j)) =
        fun j => s j (Function.update t i ti j) :=
    (funext (Function.apply_update (fun j (y : Set.range (s j)) => (y : X j))
      (fun k => Set.rangeFactorization (s k) (t k)) i (Set.rangeFactorization (s i) ti))).trans
      (funext (Function.apply_update s t i ti)).symm
  simpa only [IncompleteInfoGame.restrictRange, toIncompleteInfoGame, revelation, h1, h2, id_eq]
    using h

/-- **Proposition 9.25 (Dominant-Strategy Revelation Principle, direct form)** ([Nisan2007],
pp. 224–225): if `s` is a dominant-strategy equilibrium of `M` under `val`, then `M.revelation s`
is truthful in dominant strategies. -/
theorem revelation_isTruthful {M : IndirectMechanism ι X Ω}
    {val : ∀ i, T i → Ω → ℝ} {s : ∀ i, T i → X i}
    (hs : (M.toIncompleteInfoGame val).IsDominantStrategyEquilibrium s) :
    (M.revelation s).IsTruthful val :=
  revelation_isTruthful_of_isExPostNash hs.isExPostNash

/-- **Proposition 9.25 (Dominant-Strategy Revelation Principle)** ([Nisan2007], p. 224): if an
indirect mechanism `M` implements `f` in dominant strategies, there exists a truthful direct
mechanism `D` with outcome rule `f` whose payments equal `M`'s equilibrium payments. -/
theorem exists_truthful_of_implementsInDominantStrategies {M : IndirectMechanism ι X Ω}
    {val : ∀ i, T i → Ω → ℝ} {f : (∀ i, T i) → Ω}
    (h : M.ImplementsInDominantStrategies val f) :
    ∃ s : ∀ i, T i → X i,
      (M.toIncompleteInfoGame val).IsDominantStrategyEquilibrium s ∧
      ∃ D : IndirectMechanism ι T Ω,
        D.IsTruthful val ∧ D.outcome = f ∧
        ∀ t, D.payment t = M.payment (fun j => s j (t j)) := by
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s, hs, M.revelation s, revelation_isTruthful hs, funext hf, fun _ => rfl⟩

/-- **Corollary 9.26 (Ex-Post-Nash Revelation Principle)** ([Nisan2007], p. 225): if an indirect
mechanism `M` implements `f` in ex-post Nash equilibrium, there exists a truthful direct mechanism
`D` with outcome rule `f` whose payments equal `M`'s equilibrium payments. -/
theorem exists_truthful_of_implementsInExPostNash {M : IndirectMechanism ι X Ω}
    {val : ∀ i, T i → Ω → ℝ} {f : (∀ i, T i) → Ω}
    (h : M.ImplementsInExPostNash val f) :
    ∃ s : ∀ i, T i → X i,
      (M.toIncompleteInfoGame val).IsExPostNash s ∧
      ∃ D : IndirectMechanism ι T Ω,
        D.IsTruthful val ∧ D.outcome = f ∧
        ∀ t, D.payment t = M.payment (fun j => s j (t j)) := by
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s, hs, M.revelation s, revelation_isTruthful_of_isExPostNash hs, funext hf, fun _ => rfl⟩

/-- **Restricted-domain Ex-Post / Dominant Revelation Principle**: if `s : ∀ i, T i → X i`
restricted to type domains `S : ∀ i, Set (T i)` is an ex-post Nash equilibrium of `M` under
valuations `val`, then `M.revelation s` is DSIC on `S` (`IsDSICOn val S`). Specializing to
`T _ = Ω → ℝ` and `val _ v = v` yields `Mechanism.IsDSICOn (M.revelation s) V` on valuation
domains `V`. -/
theorem revelation_isDSICOn_of_isExPostNash {M : IndirectMechanism ι X Ω}
    {val : ∀ i, T i → Ω → ℝ} {S : ∀ i, Set (T i)} {s : ∀ i, T i → X i}
    (hs : (M.toIncompleteInfoGame (T := fun i => S i) (fun i t => val i t.val)).IsExPostNash
      (fun i t => s i t.val)) :
    (M.revelation s).IsDSICOn val S := by
  have hD := revelation_isTruthful_of_isExPostNash hs
  intro i t ti ht hti
  have h := hD i ⟨ti, hti⟩ (fun j => ⟨t j, ht j⟩)
  have hupd : (fun j => s j ((Function.update (fun k => (⟨t k, ht k⟩ : S k)) i ⟨ti, hti⟩ j : S j) :
      T j)) = fun j => s j (Function.update t i ti j) :=
    (funext (Function.apply_update (fun j (y : S j) => s j y.val)
      (fun k => (⟨t k, ht k⟩ : S k)) i ⟨ti, hti⟩)).trans
      (funext (Function.apply_update s t i ti)).symm
  simpa only [toIncompleteInfoGame, revelation, id_eq, hupd] using h

end Implementation

end IndirectMechanism

/-! ### Bayesian games and the Bayesian revelation principle (§9.6.1, Defs 9.40–9.43, Prop 9.44) -/

/-- A game with independent private values and **Bayesian incomplete information** ([Nisan2007],
Definition 9.40; [Harsanyi1967]): extends `IncompleteInfoGame ι T X` with an independent prior
measure `prior i` on each player's type space `T i`. The equilibrium predicate `IsBayesNashOn`
requires probability measures. The raw `InterimOptimal` comparison allows arbitrary priors.
If any prior is zero, the product measure and all interim utilities vanish. -/
structure BayesianGame (ι : Type*) (T X : ι → Type*) [∀ i, MeasurableSpace (T i)]
    extends IncompleteInfoGame ι T X where
  /-- Player `i`'s prior type distribution `Dᵢ`. -/
  prior : ∀ i, Measure (T i)

namespace BayesianGame

variable {ι : Type*} {T X : ι → Type*} [∀ i, MeasurableSpace (T i)]

/-- Construct a `BayesianGame` from discrete `PMF` priors via `PMF.toMeasure`. -/
noncomputable def ofPMF (G : IncompleteInfoGame ι T X) (d : ∀ i, PMF (T i)) :
    BayesianGame ι T X where
  toIncompleteInfoGame := G
  prior i := (d i).toMeasure

@[simp] theorem ofPMF_toIncompleteInfoGame (G : IncompleteInfoGame ι T X) (d : ∀ i, PMF (T i)) :
    (ofPMF G d).toIncompleteInfoGame = G := by rfl

@[simp] theorem ofPMF_prior (G : IncompleteInfoGame ι T X) (d : ∀ i, PMF (T i)) (i : ι) :
    (ofPMF G d).prior i = (d i).toMeasure := by rfl

instance isProbabilityMeasure_ofPMF (G : IncompleteInfoGame ι T X) (d : ∀ i, PMF (T i)) (i : ι) :
    IsProbabilityMeasure ((ofPMF G d).prior i) :=
  inferInstanceAs (IsProbabilityMeasure (d i).toMeasure)

section Equilibrium

variable [Fintype ι] [DecidableEq ι]

/-- Player `i`'s **interim expected utility** at type `ti` when playing action `xi` while every
other player `j ≠ i` plays `s j (t j)` for `t ∼ Measure.pi B.prior` ([Nisan2007],
Definition 9.41). Overwriting coordinate `i` with `xi` makes the integrand independent of `t i`;
when `B.prior i` is a probability measure, integrating over `Measure.pi B.prior` agrees with the
expectation over `D₋ᵢ` (matching `SingleParameter.Mechanism.interimAllocation`). -/
noncomputable def interimUtility (B : BayesianGame ι T X) (s : ∀ i, T i → X i)
    (i : ι) (ti : T i) (xi : X i) : ℝ :=
  ∫ t, B.utility i ti (Function.update (fun j => s j (t j)) i xi) ∂Measure.pi B.prior

theorem interimUtility_def (B : BayesianGame ι T X) (s : ∀ i, T i → X i) (i : ι) (ti : T i)
    (xi : X i) :
    B.interimUtility s i ti xi =
      ∫ t, B.utility i ti (Function.update (fun j => s j (t j)) i xi) ∂Measure.pi B.prior := by
  rfl

/-- Strategy profile `s` has **integrable interim utilities** on type supports `S` if for every
player `i`, type `ti ∈ S i`, and action `xi : X i`, the payoff integrand in
`B.interimUtility s i ti xi` is Bochner-integrable against `Measure.pi B.prior`. Together with
`[∀ i, IsProbabilityMeasure (B.prior i)]`, this ensures every `B.interimUtility s i ti xi`
compared by `InterimOptimalOn` is a genuine probability expectation rather than a zero-measure or
`0`-fallback Bochner integral. -/
@[expose] def HasIntegrableUtilityOn (B : BayesianGame ι T X) (S : ∀ i, Set (T i))
    (s : ∀ i, T i → X i) : Prop :=
  ∀ (i : ι) (ti : T i), ti ∈ S i → ∀ (xi : X i),
    Integrable (fun t => B.utility i ti (Function.update (fun j => s j (t j)) i xi))
      (Measure.pi B.prior)

/-- Strategy profile `s` has integrable interim utilities at all types (`S i = Set.univ`). -/
abbrev HasIntegrableUtility (B : BayesianGame ι T X) (s : ∀ i, T i → X i) : Prop :=
  B.HasIntegrableUtilityOn (fun _ => Set.univ) s

theorem hasIntegrableUtility_iff (B : BayesianGame ι T X) (s : ∀ i, T i → X i) :
    B.HasIntegrableUtility s ↔
      ∀ (i : ι) (ti : T i) (xi : X i),
        Integrable (fun t => B.utility i ti (Function.update (fun j => s j (t j)) i xi))
          (Measure.pi B.prior) :=
  ⟨fun h i ti xi => h i ti trivial xi, fun h i ti _ xi => h i ti xi⟩

/-- Comparison of interim utility integrals on the specified types. For probability
expectations use `IsBayesNashOn`, which also checks the priors and all deviation integrands. -/
@[expose] def InterimOptimalOn (B : BayesianGame ι T X) (S : ∀ i, Set (T i))
    (s : ∀ i, T i → X i) : Prop :=
  ∀ (i : ι) (ti : T i), ti ∈ S i → ∀ (xi' : X i),
    B.interimUtility s i ti xi' ≤ B.interimUtility s i ti (s i ti)

/-- The interim comparisons at all types. -/
abbrev InterimOptimal (B : BayesianGame ι T X) (s : ∀ i, T i → X i) : Prop :=
  B.InterimOptimalOn (fun _ => Set.univ) s

/-- Bayes–Nash equilibrium on type domains under independent probability priors.
All actions are tested, including actions outside the strategy image. -/
structure IsBayesNashOn (B : BayesianGame ι T X) (S : ∀ i, Set (T i))
    (s : ∀ i, T i → X i) : Prop where
  /-- Normalized type distributions. -/
  probability : ∀ i, IsProbabilityMeasure (B.prior i)
  /-- Each type domain contains almost every draw. -/
  supported : ∀ i, ∀ᵐ t ∂B.prior i, t ∈ S i
  /-- All deviations have genuine interim expectations. -/
  integrable : B.HasIntegrableUtilityOn S s
  /-- The prescribed play maximizes those expectations. -/
  optimal : B.InterimOptimalOn S s

theorem interimOptimal_iff (B : BayesianGame ι T X) (s : ∀ i, T i → X i) :
    B.InterimOptimal s ↔
      ∀ (i : ι) (ti : T i) (xi' : X i),
        B.interimUtility s i ti xi' ≤ B.interimUtility s i ti (s i ti) :=
  ⟨fun h i ti xi' => h i ti trivial xi', fun h i ti _ xi' => h i ti xi'⟩

/-- Ex-post Nash implies interim optimality whenever interim utilities are integrable
([Nisan2007], §9.6.1, p. 234). -/
theorem interimOptimal_of_isExPostNash {B : BayesianGame ι T X} {s : ∀ i, T i → X i}
    (hs : B.toIncompleteInfoGame.IsExPostNash s)
    (hint : ∀ i ti xi, Integrable
      (fun t => B.utility i ti (Function.update (fun j => s j (t j)) i xi))
      (Measure.pi B.prior)) :
    B.InterimOptimal s := by
  rw [interimOptimal_iff]
  intro i ti xi'
  refine integral_mono (hint i ti xi') (hint i ti (s i ti)) fun t => ?_
  let t' : ∀ j, T j := Function.update t i ti
  have h1 : Function.update (fun j => s j (t j)) i xi' =
      Function.update (fun j => s j (t' j)) i xi' := by
    dsimp only [t']
    rw [funext (Function.apply_update s t i ti), Function.update_idem]
  have h2 : Function.update (fun j => s j (t j)) i (s i ti) = fun j => s j (t' j) :=
    (funext (Function.apply_update s t i ti)).symm
  rw [h1, h2]
  simpa only [t', Function.update_self] using hs i t' xi'

end Equilibrium

end BayesianGame

/-! ### Bridge to `SingleParameter.Mechanism.InterimOptimal` -/

namespace SingleParameter.Mechanism

variable {ι : Type*}

/-- View a single-parameter sealed-bid mechanism `M` with independent priors `μ : ι → Measure ℝ`
as a `BayesianGame` with type spaces `ℝ` and legal nonnegative bid spaces `Set.Ici (0 : ℝ)`. -/
def toBayesianGame (M : Mechanism ι) (μ : ι → Measure ℝ) :
    BayesianGame ι (fun _ => ℝ) (fun _ => Set.Ici (0 : ℝ)) where
  utility i v x := M.utility i v fun j => (x j : ℝ)
  prior := μ

@[simp] theorem toBayesianGame_utility (M : Mechanism ι) (μ : ι → Measure ℝ) (i : ι) (v : ℝ)
    (x : ι → Set.Ici (0 : ℝ)) :
    (M.toBayesianGame μ).utility i v x = M.utility i v fun j => (x j : ℝ) := by rfl

@[simp] theorem toBayesianGame_prior (M : Mechanism ι) (μ : ι → Measure ℝ) :
    (M.toBayesianGame μ).prior = μ := by rfl

/-- Bridge between `SingleParameter.Mechanism.InterimOptimal` and `BayesianGame.InterimOptimalOn`.
when allocations and payments at nonnegative bids under `β` are integrable against `Measure.pi μ`
for probability measures `μ j` supported on `Icc 0 (h j)`, `M.InterimOptimal μ h β` is equivalent to
legal bidding on `Icc 0 (h i)` together with `(M.toBayesianGame μ).InterimOptimalOn`. -/
theorem interimOptimal_iff_toBayesianGame [Fintype ι] [DecidableEq ι]
    (M : Mechanism ι) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ι → ℝ) (β : ι → ℝ → ℝ)
    (hsupp : ∀ j, ∀ᵐ t ∂μ j, t ∈ Icc 0 (h j))
    (hintA : ∀ i (z : ℝ), 0 ≤ z → Integrable
      (fun v => M.allocation (Function.update (fun j => max 0 (β j (v j))) i z) i)
      (Measure.pi μ))
    (hintP : ∀ i (z : ℝ), 0 ≤ z → Integrable
      (fun v => M.payment (Function.update (fun j => max 0 (β j (v j))) i z) i)
      (Measure.pi μ)) :
    M.InterimOptimal μ h β ↔
      (∀ i, ∀ v ∈ Icc 0 (h i), 0 ≤ β i v) ∧
      (M.toBayesianGame μ).InterimOptimalOn (fun i => Icc 0 (h i))
        (fun i v => ⟨max 0 (β i v), Set.mem_Ici.2 (le_max_left 0 (β i v))⟩) := by
  let s : ∀ i, ℝ → Set.Ici (0 : ℝ) :=
    fun i v => ⟨max 0 (β i v), Set.mem_Ici.2 (le_max_left 0 (β i v))⟩
  have hbox : ∀ᵐ v ∂Measure.pi μ, ∀ j, v j ∈ Icc 0 (h j) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval μ j).ae (hsupp j)
  have hinterim : ∀ (hβ : ∀ j, ∀ v ∈ Icc 0 (h j), 0 ≤ β j v) (i : ι) (v : ℝ)
      (z : Set.Ici (0 : ℝ)),
      (M.toBayesianGame μ).interimUtility s i v z =
        v * M.interimAllocation μ β i z.val - M.interimPayment μ β i z.val := by
    intro hβ i v z
    have hcoe : ∀ t : ι → ℝ,
        (fun j => ((Function.update (fun k => s k (t k)) i z j : Set.Ici (0 : ℝ)) : ℝ)) =
          Function.update (fun j => max 0 (β j (t j))) i z.val := fun t =>
      funext (Function.apply_update (fun _ (y : Set.Ici (0 : ℝ)) => (y : ℝ))
        (fun k => s k (t k)) i z)
    have hae_eq : ∀ᵐ t ∂Measure.pi μ,
        Function.update (fun j => max 0 (β j (t j))) i z.val =
          Function.update (fun j => β j (t j)) i z.val := by
      filter_upwards [hbox] with t ht
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, max_eq_right (hβ j (t j) (ht j))]
    simp only [BayesianGame.interimUtility, toBayesianGame, Mechanism.utility, hcoe]
    rw [integral_sub ((hintA i z.val z.property).const_mul v) (hintP i z.val z.property),
        integral_const_mul]
    have hA : ∫ t, M.allocation (Function.update (fun j => max 0 (β j (t j))) i z.val) i
        ∂Measure.pi μ = M.interimAllocation μ β i z.val :=
      integral_congr_ae (hae_eq.mono fun t ht => by dsimp only; rw [ht])
    have hP : ∫ t, M.payment (Function.update (fun j => max 0 (β j (t j))) i z.val) i
        ∂Measure.pi μ = M.interimPayment μ β i z.val :=
      integral_congr_ae (hae_eq.mono fun t ht => by dsimp only; rw [ht])
    rw [hA, hP]
  constructor
  · intro hM
    have hβ : ∀ j, ∀ v ∈ Icc 0 (h j), 0 ≤ β j v := fun j v hv => (hM j v hv).1
    refine ⟨hβ, fun i v hv z => ?_⟩
    rw [hinterim hβ i v z, hinterim hβ i v (s i v)]
    simp only [s, max_eq_right (hβ i v hv)]
    exact (hM i v hv).2 z.val z.property
  · rintro ⟨hβ, hB⟩ i v hv
    refine ⟨hβ i v hv, fun z hz => ?_⟩
    have := hB i v hv ⟨z, hz⟩
    rw [hinterim hβ i v ⟨z, hz⟩, hinterim hβ i v (s i v)] at this
    simpa only [s, max_eq_right (hβ i v hv)] using this

end SingleParameter.Mechanism

/-! ### Bayesian mechanisms, `InterimTruthfulOn`, and the Bayesian Revelation Principle (§9.6.1) -/

/-- A **Bayesian mechanism** ([Nisan2007], Definition 9.42): players have type spaces `T i` with
independent priors `prior i`, action spaces `X i`, valuations `valuation i : T i → Ω → ℝ`, an
outcome rule `outcome : (∀ i, X i) → Ω`, and payment rules `payment : (∀ i, X i) → ι → ℝ`.
Each `prior i` is intended to carry `IsProbabilityMeasure`: if `prior j = 0` for some `j`, then
`Measure.pi prior = 0`, making interim utilities and interim payments identically `0`. -/
structure BayesianMechanism (ι : Type*) (T X : ι → Type*) (Ω : Type*)
    [∀ i, MeasurableSpace (T i)] extends IndirectMechanism ι X Ω where
  /-- Player `i`'s prior distribution `Dᵢ` on `T i`. -/
  prior : ∀ i, Measure (T i)
  /-- Player `i`'s valuation function `vᵢ : Tᵢ → Ω → ℝ`. -/
  valuation : ∀ i, T i → Ω → ℝ

namespace BayesianMechanism

variable {ι Ω : Type*} {T X : ι → Type*} [∀ i, MeasurableSpace (T i)]

/-- The Bayesian game induced by `M` ([Nisan2007], Definition 9.42). -/
def toBayesianGame (M : BayesianMechanism ι T X Ω) : BayesianGame ι T X where
  toIncompleteInfoGame := M.toIndirectMechanism.toIncompleteInfoGame M.valuation
  prior := M.prior

@[simp] theorem toBayesianGame_utility (M : BayesianMechanism ι T X Ω) (i : ι) (ti : T i)
    (x : ∀ j, X j) :
    M.toBayesianGame.utility i ti x = M.valuation i ti (M.outcome x) - M.payment x i := by rfl

@[simp] theorem toBayesianGame_prior (M : BayesianMechanism ι T X Ω) :
    M.toBayesianGame.prior = M.prior := by rfl

instance isProbabilityMeasure_toBayesianGame (M : BayesianMechanism ι T X Ω) (i : ι)
    [IsProbabilityMeasure (M.prior i)] :
    IsProbabilityMeasure (M.toBayesianGame.prior i) :=
  inferInstanceAs (IsProbabilityMeasure (M.prior i))

/-- Simulate strategies `s : ∀ i, T i → X i` inside `M` to obtain a direct-revelation
`BayesianMechanism` (`X' = T`, [Nisan2007], Proposition 9.44). -/
def revelation (M : BayesianMechanism ι T X Ω) (s : ∀ i, T i → X i) :
    BayesianMechanism ι T T Ω where
  toIndirectMechanism := M.toIndirectMechanism.revelation s
  prior := M.prior
  valuation := M.valuation

@[simp] theorem revelation_toIndirectMechanism (M : BayesianMechanism ι T X Ω)
    (s : ∀ i, T i → X i) :
    (M.revelation s).toIndirectMechanism = M.toIndirectMechanism.revelation s := by rfl

@[simp] theorem revelation_prior (M : BayesianMechanism ι T X Ω) (s : ∀ i, T i → X i) :
    (M.revelation s).prior = M.prior := by rfl

@[simp] theorem revelation_valuation (M : BayesianMechanism ι T X Ω) (s : ∀ i, T i → X i) :
    (M.revelation s).valuation = M.valuation := by rfl

instance isProbabilityMeasure_revelation (M : BayesianMechanism ι T X Ω) (s : ∀ i, T i → X i)
    (i : ι) [IsProbabilityMeasure (M.prior i)] :
    IsProbabilityMeasure ((M.revelation s).prior i) :=
  inferInstanceAs (IsProbabilityMeasure (M.prior i))

section Implementation

variable [Fintype ι] [DecidableEq ι]

/-- Interim expected payment of player `i` at action `xi` when other players follow `s`. -/
noncomputable def interimPayment (M : BayesianMechanism ι T X Ω) (s : ∀ i, T i → X i)
    (i : ι) (xi : X i) : ℝ :=
  ∫ t, M.payment (Function.update (fun j => s j (t j)) i xi) i ∂Measure.pi M.prior

theorem interimPayment_def (M : BayesianMechanism ι T X Ω) (s : ∀ i, T i → X i) (i : ι)
    (xi : X i) :
    M.interimPayment s i xi =
      ∫ t, M.payment (Function.update (fun j => s j (t j)) i xi) i ∂Measure.pi M.prior := by rfl

/-- Strategy profile `s` has **integrable equilibrium interim payments** if for every player `i`
and type `ti`, the payment integrand in `M.interimPayment s i (s i ti)` is Bochner-integrable
against `Measure.pi M.prior`. -/
@[expose] def HasIntegrableInterimPayment (M : BayesianMechanism ι T X Ω)
    (s : ∀ i, T i → X i) : Prop :=
  ∀ (i : ι) (ti : T i),
    Integrable (fun t => M.payment (Function.update (fun j => s j (t j)) i (s i ti)) i)
      (Measure.pi M.prior)

/-- `M` **implements `f` in the Bayesian sense** ([Nisan2007], Definition 9.42) if some
Bayes–Nash equilibrium `s` of `M.toBayesianGame` with integrable interim utilities satisfies
`M.outcome (fun j => s j (t j)) = f t` everywhere. Together with
`[∀ i, IsProbabilityMeasure (M.prior i)]`, this ensures the equilibrium comparisons are genuine
probability expectations. -/
@[expose] def ImplementsInBayesNash (M : BayesianMechanism ι T X Ω) (f : (∀ i, T i) → Ω) : Prop :=
  ∃ s : ∀ i, T i → X i,
    M.toBayesianGame.HasIntegrableUtility s ∧
    M.toBayesianGame.InterimOptimal s ∧
    ∀ t, M.outcome (fun j => s j (t j)) = f t

/-- Truthful play in a direct mechanism satisfies the raw interim comparisons associated with
[Nisan2007], Definition 9.43. This predicate assumes neither `IsProbabilityMeasure` on the
priors nor `HasIntegrableUtility` for deviations. -/
@[expose] def IsTruthful (D : BayesianMechanism ι T T Ω) : Prop :=
  D.toBayesianGame.InterimOptimal fun _ => id

/-- When player `i`'s utility integrand at `(ti, xi)` and payment integrand at `xi` are both
integrable against `Measure.pi M.prior`, the valuation integrand is also integrable and interim
quasilinear utility splits into expected valuation minus `M.interimPayment s i xi`. -/
theorem interimUtility_eq_sub_interimPayment {M : BayesianMechanism ι T X Ω}
    {s : ∀ i, T i → X i} {i : ι} {ti : T i} {xi : X i}
    (hintU : Integrable
      (fun t => M.toBayesianGame.utility i ti (Function.update (fun j => s j (t j)) i xi))
      (Measure.pi M.prior))
    (hintP : Integrable
      (fun t => M.payment (Function.update (fun j => s j (t j)) i xi) i)
      (Measure.pi M.prior)) :
    M.toBayesianGame.interimUtility s i ti xi =
      (∫ t, M.valuation i ti (M.outcome (Function.update (fun j => s j (t j)) i xi))
        ∂Measure.pi M.prior) - M.interimPayment s i xi := by
  have hintV : Integrable
      (fun t => M.valuation i ti (M.outcome (Function.update (fun j => s j (t j)) i xi)))
      (Measure.pi M.prior) := by
    refine (hintU.add hintP).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, toBayesianGame_utility, sub_add_cancel]
  simp only [BayesianGame.interimUtility, interimPayment, toBayesianGame_utility,
    toBayesianGame_prior]
  exact integral_sub hintV hintP

/-- Under independent probability priors, player `i`'s ex-ante expected equilibrium payment equals
the prior expectation of its interim equilibrium payment `M.interimPayment s i (s i ti)` (Fubini
over coordinate `i`). -/
theorem integral_payment_eq_integral_interimPayment (M : BayesianMechanism ι T X Ω)
    [∀ i, IsProbabilityMeasure (M.prior i)] (s : ∀ i, T i → X i) (i : ι)
    (hp : Integrable (fun t => M.payment (fun j => s j (t j)) i) (Measure.pi M.prior)) :
    ∫ t, M.payment (fun j => s j (t j)) i ∂Measure.pi M.prior =
      ∫ ti, M.interimPayment s i (s i ti) ∂M.prior i := by
  rw [← integral_integral_update_swap M.prior hp i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ti => ?_)
  simp only [interimPayment]
  congr 1; funext t
  rw [funext (Function.apply_update s t i ti)]

/-- In `M.revelation s`, truthful interim utility at report `ti'` equals `M`'s interim utility at
action `s i ti'` (general measure-theoretic integral-preservation step). -/
@[simp] theorem revelation_interimUtility_eq (M : BayesianMechanism ι T X Ω)
    (s : ∀ i, T i → X i) (i : ι) (ti ti' : T i) :
    (M.revelation s).toBayesianGame.interimUtility (fun _ => id) i ti ti' =
      M.toBayesianGame.interimUtility s i ti (s i ti') := by
  simp only [BayesianGame.interimUtility, toBayesianGame, revelation,
    IndirectMechanism.toIncompleteInfoGame, IndirectMechanism.revelation, id_eq]
  congr 1; funext t
  rw [funext (Function.apply_update s t i ti')]

/-- General measure-theoretic integral-preservation step for [Nisan2007], Proposition 9.44: for
arbitrary prior measures, `(M.revelation s).interimPayment (fun _ => id) i ti` equals `M`'s
equilibrium interim integral `M.interimPayment s i (s i ti)`. -/
@[simp] theorem revelation_interimPayment_eq (M : BayesianMechanism ι T X Ω)
    (s : ∀ i, T i → X i) (i : ι) (ti : T i) :
    (M.revelation s).interimPayment (fun _ => id) i ti =
      M.interimPayment s i (s i ti) := by
  simp only [interimPayment, revelation, IndirectMechanism.revelation, id_eq]
  congr 1; funext t
  rw [funext (Function.apply_update s t i ti)]

/-- Simulating `s` inside `M` preserves integrability of interim utilities: if `s` has integrable
interim utilities in `M`, then truthful reporting `fun _ => id` has integrable interim utilities
in `M.revelation s`. -/
theorem revelation_hasIntegrableUtility {M : BayesianMechanism ι T X Ω} {s : ∀ i, T i → X i}
    (hint : M.toBayesianGame.HasIntegrableUtility s) :
    (M.revelation s).toBayesianGame.HasIntegrableUtility (fun _ => id) := by
  intro i ti _ ti'
  refine (hint i ti trivial (s i ti')).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [toBayesianGame, revelation, IndirectMechanism.toIncompleteInfoGame,
    IndirectMechanism.revelation, id_eq]
  rw [funext (Function.apply_update s t i ti')]

/-- Truthful reporting in `M.revelation s` has integrable interim payments if and only if `s` has
integrable equilibrium interim payments in `M`. -/
@[simp] theorem revelation_hasIntegrableInterimPayment_iff (M : BayesianMechanism ι T X Ω)
    (s : ∀ i, T i → X i) :
    (M.revelation s).HasIntegrableInterimPayment (fun _ => id) ↔
      M.HasIntegrableInterimPayment s := by
  simp only [HasIntegrableInterimPayment, revelation, IndirectMechanism.revelation, id_eq]
  refine forall₂_congr fun i ti => ?_
  simp only [Function.apply_update]

/-- **Proposition 9.44 (Bayesian Revelation Principle, ex-ante payment expectation)**
([Nisan2007], §9.6.1, p. 234): under independent probability priors and product-measure integrable
equilibrium payments (which imply almost-everywhere integrable interim slices without requiring
integrability at null-measure exceptional types), player `i`'s ex-ante expected payment in
`M.revelation s` is integrable and equals both `M`'s ex-ante expected equilibrium payment and the
prior expectation of `M`'s interim equilibrium payments. -/
theorem revelation_integral_payment_eq {M : BayesianMechanism ι T X Ω}
    [∀ i, IsProbabilityMeasure (M.prior i)] {s : ∀ i, T i → X i} (i : ι)
    (hp : Integrable (fun t => M.payment (fun j => s j (t j)) i) (Measure.pi M.prior)) :
    Integrable (fun t => (M.revelation s).payment t i) (Measure.pi (M.revelation s).prior) ∧
      ∫ t, (M.revelation s).payment t i ∂Measure.pi (M.revelation s).prior =
        ∫ t, M.payment (fun j => s j (t j)) i ∂Measure.pi M.prior ∧
      ∫ t, (M.revelation s).payment t i ∂Measure.pi (M.revelation s).prior =
        ∫ ti, M.interimPayment s i (s i ti) ∂M.prior i :=
  ⟨hp, rfl, M.integral_payment_eq_integral_interimPayment s i hp⟩

/-- General measure-theoretic integral-preservation step for [Nisan2007], Proposition 9.44: for
arbitrary prior measures (without assuming probability normalization or integrability), if `s`
satisfies `InterimOptimal` in `M`, then `M.revelation s` satisfies `IsTruthful`. For the
source-facing probability-prior formulation with integrable utility and payment expectations, see
`exists_truthful_of_implementsInBayesNash`. -/
theorem revelation_isTruthful {M : BayesianMechanism ι T X Ω} {s : ∀ i, T i → X i}
    (hs : M.toBayesianGame.InterimOptimal s) :
    (M.revelation s).IsTruthful := by
  rw [IsTruthful, BayesianGame.interimOptimal_iff]
  intro i ti ti'
  rw [revelation_interimUtility_eq, revelation_interimUtility_eq]
  exact (M.toBayesianGame.interimOptimal_iff s).1 hs i ti (s i ti')

/-- **Proposition 9.44 (Bayesian Revelation Principle)** ([Nisan2007], §9.6.1, p. 234): under
independent probability priors `[∀ i, IsProbabilityMeasure (M.prior i)]`, if an indirect Bayesian
mechanism `M` implements `f` in Bayes–Nash equilibrium (`M.ImplementsInBayesNash f`), there exists
an implementing Bayes–Nash equilibrium `s` and a truthful direct Bayesian mechanism `D`
implementing `f` with the same probability priors and valuations, integrable truthful interim
utilities, identical ex-post and interim payment integrals, and—whenever player `i`'s equilibrium
payment in `M` is integrable against `Measure.pi M.prior`—integrable ex-ante payment in `D` with
identical ex-ante expected payment. Derived from the general integral-preservation steps
`revelation_isTruthful` and `revelation_interimPayment_eq`. -/
theorem exists_truthful_of_implementsInBayesNash {M : BayesianMechanism ι T X Ω}
    [∀ i, IsProbabilityMeasure (M.prior i)] {f : (∀ i, T i) → Ω}
    (h : M.ImplementsInBayesNash f) :
    ∃ s : ∀ i, T i → X i,
      M.toBayesianGame.HasIntegrableUtility s ∧
      M.toBayesianGame.InterimOptimal s ∧
      (∀ t, M.outcome (fun j => s j (t j)) = f t) ∧
      ∃ D : BayesianMechanism ι T T Ω,
        (∀ i, IsProbabilityMeasure (D.prior i)) ∧
        D.IsTruthful ∧
        D.toBayesianGame.HasIntegrableUtility (fun _ => id) ∧
        D.prior = M.prior ∧ D.valuation = M.valuation ∧ D.outcome = f ∧
        (∀ t, D.payment t = M.payment (fun j => s j (t j))) ∧
        (∀ i ti, D.interimPayment (fun _ => id) i ti = M.interimPayment s i (s i ti)) ∧
        ∀ i, Integrable (fun t => M.payment (fun j => s j (t j)) i) (Measure.pi M.prior) →
          Integrable (fun t => D.payment t i) (Measure.pi D.prior) ∧
          ∫ t, D.payment t i ∂Measure.pi D.prior =
            ∫ t, M.payment (fun j => s j (t j)) i ∂Measure.pi M.prior := by
  obtain ⟨s, hintU, hs, hf⟩ := h
  exact ⟨s, hintU, hs, hf, M.revelation s, fun _ => inferInstance, revelation_isTruthful hs,
    revelation_hasIntegrableUtility hintU, rfl, rfl, funext hf, fun _ => rfl,
    fun i ti => revelation_interimPayment_eq M s i ti, fun _ hp => ⟨hp, rfl⟩⟩

/-- All-types interim-payment corollary of `exists_truthful_of_implementsInBayesNash`: when an
implementing Bayes–Nash equilibrium `s` additionally has integrable interim payment slices at every
type `ti : T i` (`M.HasIntegrableInterimPayment s`), the simulated direct mechanism `D` also
satisfies `D.HasIntegrableInterimPayment (fun _ => id)`. -/
theorem exists_truthful_hasIntegrableInterimPayment {M : BayesianMechanism ι T X Ω}
    [∀ i, IsProbabilityMeasure (M.prior i)] {s : ∀ i, T i → X i} {f : (∀ i, T i) → Ω}
    (hintU : M.toBayesianGame.HasIntegrableUtility s)
    (hintP : M.HasIntegrableInterimPayment s)
    (hs : M.toBayesianGame.InterimOptimal s)
    (hf : ∀ t, M.outcome (fun j => s j (t j)) = f t) :
    ∃ D : BayesianMechanism ι T T Ω,
      (∀ i, IsProbabilityMeasure (D.prior i)) ∧
      D.IsTruthful ∧
      D.toBayesianGame.HasIntegrableUtility (fun _ => id) ∧
      D.HasIntegrableInterimPayment (fun _ => id) ∧
      D.prior = M.prior ∧ D.valuation = M.valuation ∧ D.outcome = f ∧
      (∀ t, D.payment t = M.payment (fun j => s j (t j))) ∧
      ∀ i ti, D.interimPayment (fun _ => id) i ti = M.interimPayment s i (s i ti) :=
  ⟨M.revelation s, fun _ => inferInstance, revelation_isTruthful hs,
    revelation_hasIntegrableUtility hintU,
    (revelation_hasIntegrableInterimPayment_iff M s).2 hintP,
    rfl, rfl, funext hf, fun _ => rfl, fun i ti => revelation_interimPayment_eq M s i ti⟩

end Implementation

end BayesianMechanism

/-! ### Interim truthfulness and Bayesian incentive compatibility on `Mechanism ι Ω` -/

namespace Mechanism

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Interim expected utility of agent `i` with true valuation `v` reporting `w` in direct
`Mechanism ι Ω` when other agents draw truthful valuations from `Measure.pi μ`. -/
noncomputable def interimUtility [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) (i : ι) (v w : Ω → ℝ) : ℝ :=
  ∫ b, M.utility i v (Function.update b i w) ∂Measure.pi μ

theorem interimUtility_def [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) (i : ι) (v w : Ω → ℝ) :
    M.interimUtility μ i v w = ∫ b, M.utility i v (Function.update b i w) ∂Measure.pi μ := by
  rfl

/-- Direct mechanism `M` has **integrable interim utilities** on valuation domains `V` under priors
`μ` if for every agent `i` and valuations `v, w ∈ V i`, the payoff integrand in
`M.interimUtility μ i v w` is Bochner-integrable against `Measure.pi μ`. -/
@[expose] def HasIntegrableUtilityOn [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) (V : ι → Set (Ω → ℝ)) : Prop :=
  ∀ (i : ι) (v w : Ω → ℝ), v ∈ V i → w ∈ V i →
    Integrable (fun b => M.utility i v (Function.update b i w)) (Measure.pi μ)

/-- Unrestricted interim-utility integrability (`V i = Set.univ`). -/
abbrev HasIntegrableUtility [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) : Prop :=
  M.HasIntegrableUtilityOn μ fun _ => Set.univ

/-- Direct interim inequalities for reports in `V`, without analytic assumptions.
Use `IsBICOn` for Bayesian incentive compatibility. -/
@[expose] def InterimTruthfulOn [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) (V : ι → Set (Ω → ℝ)) : Prop :=
  ∀ (i : ι) (v w : Ω → ℝ), v ∈ V i → w ∈ V i →
    M.interimUtility μ i v w ≤ M.interimUtility μ i v v

/-- Unrestricted interim truthfulness inequalities (`V i = Set.univ`). -/
abbrev InterimTruthful [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) : Prop :=
  M.InterimTruthfulOn μ fun _ => Set.univ

/-- Bayesian incentive compatibility under probability priors supported on the announced
valuation domains, with integrable utilities for every allowed report. -/
structure IsBICOn [MeasurableSpace (Ω → ℝ)] (M : Mechanism ι Ω)
    (μ : ι → Measure (Ω → ℝ)) (V : ι → Set (Ω → ℝ)) : Prop where
  /-- Normalized valuation laws. -/
  probability : ∀ i, IsProbabilityMeasure (μ i)
  /-- Almost every valuation is in the announced domain. -/
  supported : ∀ i, ∀ᵐ v ∂μ i, v ∈ V i
  /-- Every comparison uses integrable payoffs. -/
  integrable : M.HasIntegrableUtilityOn μ V
  /-- Truthful reporting maximizes expected utility. -/
  truthful : M.InterimTruthfulOn μ V

end Mechanism

namespace IndirectMechanism

/-- Simulating `s` via `M.revelation s : Mechanism ι Ω` preserves integrability of interim utilities
on valuation domains `V`. -/
theorem revelation_hasIntegrableUtilityOn {ι Ω : Type*} {X : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace (Ω → ℝ)]
    (M : IndirectMechanism ι X Ω) (μ : ι → Measure (Ω → ℝ))
    (V : ι → Set (Ω → ℝ)) {s : ∀ i, (Ω → ℝ) → X i}
    (hint : ({ toIncompleteInfoGame := M.toIncompleteInfoGame (fun _ (v : Ω → ℝ) => v)
               prior := μ } : BayesianGame ι (fun _ => Ω → ℝ) X).HasIntegrableUtilityOn V s) :
    Mechanism.HasIntegrableUtilityOn (M.revelation s) μ V := by
  intro i v w hv hw
  have h := hint i v hv (s i w)
  simpa only [Mechanism.utility, revelation, toIncompleteInfoGame, Function.apply_update]
    using h

/-- General measure-theoretic integral-preservation step for valuation-domain direct simulation: if
`s : ∀ i, (Ω → ℝ) → X i` satisfies `InterimOptimalOn V` under priors `μ`, then the simulated direct
mechanism `M.revelation s : Mechanism ι Ω` satisfies `InterimTruthfulOn μ V`. Pair with
`[∀ i, IsProbabilityMeasure (μ i)]` and `revelation_hasIntegrableUtilityOn` for genuine
probability expectations. -/
theorem revelation_interimTruthfulOn {ι Ω : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Ω → ℝ)] (M : IndirectMechanism ι X Ω) (μ : ι → Measure (Ω → ℝ))
    (V : ι → Set (Ω → ℝ)) {s : ∀ i, (Ω → ℝ) → X i}
    (hs : ({ toIncompleteInfoGame := M.toIncompleteInfoGame (fun _ (v : Ω → ℝ) => v)
             prior := μ } : BayesianGame ι (fun _ => Ω → ℝ) X).InterimOptimalOn V s) :
    Mechanism.InterimTruthfulOn (M.revelation s) μ V := by
  intro i v w hv hw
  have h := hs i v hv (s i w)
  simpa only [Mechanism.interimUtility, Mechanism.utility, revelation,
    BayesianGame.interimUtility, toIncompleteInfoGame, Function.apply_update] using h

/-- Direct simulation transfers the probability and integrability conditions along with
interim optimality, even when the allowed reports form a proper subset of valuations. -/
theorem revelation_isBICOn {ι Ω : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Ω → ℝ)] (M : IndirectMechanism ι X Ω) (μ : ι → Measure (Ω → ℝ))
    (V : ι → Set (Ω → ℝ)) {s : ∀ i, (Ω → ℝ) → X i}
    (hs : ({ toIncompleteInfoGame := M.toIncompleteInfoGame (fun _ (v : Ω → ℝ) => v)
             prior := μ } : BayesianGame ι (fun _ => Ω → ℝ) X).IsBayesNashOn V s) :
    Mechanism.IsBICOn (M.revelation s) μ V :=
  ⟨hs.probability, hs.supported, M.revelation_hasIntegrableUtilityOn μ V hs.integrable,
    M.revelation_interimTruthfulOn μ V hs.optimal⟩

end IndirectMechanism

end Cslib.GameTheory
