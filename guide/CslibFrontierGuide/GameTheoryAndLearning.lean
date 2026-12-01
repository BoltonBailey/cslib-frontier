/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.GameTheory.Bimatrix.BestResponsePolytope
import CslibFrontier.GameTheory.Bimatrix.Existence
import CslibFrontier.GameTheory.Congestion.Affine
import CslibFrontier.GameTheory.Congestion.PigouBound
import CslibFrontier.GameTheory.Mechanism.Myerson
import CslibFrontier.GameTheory.Mechanism.VCG
import CslibFrontier.GameTheory.Strategic.Nash
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Game Theory and Learning" =>
%%%
tag := "game-theory-and-learning"
%%%

Incentives, decentralized equilibria and statistical generalization form two closely linked areas of
the library: `CslibFrontier.GameTheory` (following Roughgarden's *Twenty Lectures on Algorithmic
Game Theory* and Nisan–Roughgarden–Tardos–Vazirani) and `CslibFrontier.MachineLearning` (following
Shalev-Shwartz and Ben-David's *Understanding Machine Learning*). Both state their core theorems
over general Mathlib real analysis, convexity and measure theory, while making concrete finite
games and hypothesis classes easy to construct and verify.

```
import CslibFrontier.GameTheory.Bimatrix.BestResponsePolytope
import CslibFrontier.GameTheory.Bimatrix.Existence
import CslibFrontier.GameTheory.Congestion.Affine
import CslibFrontier.GameTheory.Congestion.PigouBound
import CslibFrontier.GameTheory.Mechanism.Myerson
import CslibFrontier.GameTheory.Mechanism.VCG
import CslibFrontier.GameTheory.Strategic.Nash
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
```

# Strategic Games and Nash Equilibrium
%%%
tag := "strategic-games"
%%%

In `Cslib.GameTheory`, an `n`-player cost-minimization game
{name}`Cslib.GameTheory.CostGame` `ι S` assigns each player `i : ι` a cost `cost i s : ℝ` on every
pure strategy profile `s : ∀ j, S j`. A profile is a pure Nash equilibrium
({name}`Cslib.GameTheory.CostGame.IsPureNash`) when no player can strictly reduce its cost by
unilaterally switching strategy; a product of mixed distributions `p : ∀ i, S i → ℝ` is a mixed
Nash equilibrium ({name}`Cslib.GameTheory.CostGame.IsMixedNash`) when no unilateral deviation lowers
expected cost. Payoff-maximizing two-player games are packaged in
{name}`Cslib.GameTheory.BimatrixGame`.

Via Brouwer's fixed-point theorem on products of simplices, *Nash's theorem* guarantees a mixed
equilibrium in every finite nonempty game ({name}`Cslib.GameTheory.CostGame.exists_isMixedNash`),
transporting directly to bimatrix games ({name}`Cslib.GameTheory.BimatrixGame.exists_isNash`), while
Lemke–Howson pivoting proves that every nondegenerate bimatrix game has an odd number of Nash
equilibria ({name}`Cslib.GameTheory.BimatrixGame.IsNondegenerate.odd_ncard_isNash`):

```lean
open Cslib.GameTheory in
section

example {ι : Type} {S : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (G : CostGame ι S) :
    ∃ p, G.IsMixedNash p :=
  G.exists_isMixedNash

example {M N : Type} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) :
    ∃ x y, G.IsNash x y :=
  G.exists_isNash

example {M N : Type} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (hG : G.IsNondegenerate) :
    Odd {p : (M → ℝ) × (N → ℝ) | G.IsNash p.1 p.2}.ncard :=
  hG.odd_ncard_isNash

end
```

Let us build the Prisoner's Dilemma as a two-player {name}`Cslib.GameTheory.CostGame` (using years
in prison as costs: `1` each if both cooperate (`false`), `2` each if both defect (`true`), and `0`
versus `3` when one defects alone), and prove both that mutual defection is a pure Nash equilibrium
and that mutual cooperation is not:

```lean
open Cslib.GameTheory in
/-- Prisoner's Dilemma sentence costs (`false` = cooperate, `true` = defect). -/
def prisonersDilemma : CostGame (Fin 2) (fun _ => Bool) where
  cost i s :=
    match s i, s (1 - i) with
    | false, false => 1
    | false, true  => 3
    | true,  false => 0
    | true,  true  => 2

open Cslib.GameTheory in
/-- Both players defecting is a pure (and hence mixed) Nash equilibrium. -/
example : prisonersDilemma.IsPureNash (fun _ => true) := by
  intro i a
  -- Check both players `i ∈ {0, 1}` and both actions `a ∈ {false, true}`.
  fin_cases i <;> cases a <;>
    simp [prisonersDilemma, Function.update] <;> norm_num

open Cslib.GameTheory in
/-- Both cooperating costs `1 < 2` each, yet player `0` gains by defecting. -/
example : ¬ prisonersDilemma.IsPureNash (fun _ => false) := by
  intro h
  have hdev := h 0 true
  simp [prisonersDilemma, Function.update] at hdev
  linarith
```

# Truthful Mechanism Design: VCG and Myerson
%%%
tag := "mechanism-design"
%%%

When outcomes depend on private preferences, a direct-revelation mechanism
{name}`Cslib.GameTheory.Mechanism` `ι Ω` collects reported valuations `b : ι → Ω → ℝ`, selects an
outcome `outcome b : Ω`, and charges payments `payment b i : ℝ`, giving agent `i` with true
valuation `v` quasilinear utility `v (outcome b) - payment b i`. The mechanism is
dominant-strategy incentive compatible ({name}`Cslib.GameTheory.Mechanism.IsDSIC`) when truthful
reporting maximizes every agent's utility regardless of how others bid.

In general multi-parameter environments with finitely many outcomes, the *Vickrey–Clarke–Groves
(VCG) mechanism* ({name}`Cslib.GameTheory.Mechanism.vcg`) pairs any welfare-maximizing outcome rule
`f` with Clarke pivot payments—charging each agent the externality its presence imposes on the
remaining agents. It is simultaneously DSIC, charges nonnegative payments, and guarantees
nonnegative utility to truthful agents with nonnegative valuations:

```lean
open Cslib.GameTheory Cslib.GameTheory.Mechanism in
section
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

example {f : (ι → Ω → ℝ) → Ω} (hf : IsWelfareMaximizing f) :
    (vcg f).IsDSIC :=
  vcg_isDSIC hf

example (f : (ι → Ω → ℝ) → Ω) (b : ι → Ω → ℝ) (i : ι) :
    0 ≤ (vcg f).payment b i :=
  vcg_payment_nonneg f b i

example {f : (ι → Ω → ℝ) → Ω} (hf : IsWelfareMaximizing f) :
    (vcg f).IsIR :=
  vcg_isIR hf

end
```

In single-parameter environments—where each bidder holds a single scalar value `vᵢ ≥ 0` per unit of
allocation, as in single-item and sponsored-search auctions—*Myerson's lemma* gives a complete
characterization: an allocation rule `x` admits a DSIC payment rule if and only if `x` is monotone
in each bidder's own bid ({name}`Cslib.GameTheory.SingleParameter.isImplementable_iff_isMonotone`),
and the unique normalized DSIC payment rule on nonnegative bid profiles (`0 ≤ b`) is
{name}`Cslib.GameTheory.SingleParameter.myersonPayment` `x b i = bᵢ xᵢ(b) - ∫₀^{bᵢ} xᵢ(z, b₋ᵢ) dz`
({name}`Cslib.GameTheory.SingleParameter.Mechanism.IsDSIC.payment_eq_myersonPayment`), proved for
arbitrary monotone rules without differentiability assumptions:

```lean
open Cslib.GameTheory.SingleParameter in
example {ι : Type} [DecidableEq ι] (x : (ι → ℝ) → ι → ℝ) :
    IsImplementable x ↔ IsMonotone x :=
  isImplementable_iff_isMonotone
```

Combining Myerson's payment identity with virtual valuations and ironing yields Myerson's
revenue-optimal auction and the Bulow–Klemperer theorem in nearby modules under
`CslibFrontier.GameTheory.Mechanism`.

# Selfish Routing and the Price of Anarchy
%%%
tag := "selfish-routing"
%%%

How much total efficiency is lost when agents optimize selfishly instead of coordinating? In a
{name}`Cslib.GameTheory.NonatomicCongestionGame`, infinitesimal travelers route traffic across a
network whose edges have flow-dependent latencies; a *Wardrop equilibrium*
({name}`Cslib.GameTheory.NonatomicCongestionGame.IsWardrop`) places flow only on minimum-latency
paths.

Roughgarden and Tardos's theorem ({name}`Cslib.GameTheory.NonatomicCongestionGame.IsWardrop.cost_le`)
shows that for arbitrary networks with nonnegative affine edge latencies `aₑ x + bₑ`, every Wardrop
equilibrium has total latency at most `4 / 3` times that of _any_ feasible flow—attained on Pigou's
two-link network ({name}`Cslib.GameTheory.NonatomicCongestionGame.exists_cost_eq_four_thirds_mul`).
For atomic (unsplittable) congestion games ({name}`Cslib.GameTheory.CongestionGame`), Roughgarden's
`(5/3, 1/3)`-smoothness framework yields the tight `5 / 2` bound
({name}`Cslib.GameTheory.CongestionGame.socialCost_le_of_isPureNash`):

```lean
open Cslib.GameTheory in
section

/-- Roughgarden–Tardos `4/3` Price of Anarchy for nonatomic affine routing. -/
example {K P E : Type} [DecidableEq K] [Fintype P] [Fintype E] [DecidableEq E]
    (G : NonatomicCongestionGame K P E) (haff : G.HasAffineLatencies)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.cost f ≤ (4 / 3) * G.cost g :=
  hf.cost_le haff hg

/-- Tight `5/2` Price of Anarchy for atomic affine congestion games. -/
example {ι : Type} {S : ι → Type} {E : Type} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] (C : CongestionGame ι S E)
    (haff : C.HasAffineLatencies) {s sStar : ∀ i, S i}
    (hs : C.toCostGame.IsPureNash s) :
    C.toCostGame.socialCost s ≤ (5 / 2) * C.toCostGame.socialCost sStar :=
  C.socialCost_le_of_isPureNash haff hs sStar

end
```

# PAC Learning and VC Dimension
%%%
tag := "pac-learning"
%%%

In `Cslib.MachineLearning.PACLearning`, a binary hypothesis class is a
{name}`Cslib.MachineLearning.PACLearning.ConceptClass` `α Bool` (a set of classifiers `α → Bool`).
It shatters a subset `W` ({name}`Cslib.MachineLearning.PACLearning.SetShatters` `C W`) when every
sub-labeling of `W` is realized by some `c ∈ C`, and has finite Vapnik–Chervonenkis dimension
({name}`Cslib.MachineLearning.PACLearning.HasFiniteVCDim`) when the sizes of its shattered finite
sets are bounded above.

When every shattered finite set has size at most `d`, *Sauer's lemma*
({name}`Cslib.MachineLearning.PACLearning.growthFunction_le_sum_choose`) bounds the number of
labelings realized on any `m` domain points by `∑_{i ≤ d} m.choose i`—polynomial in `m` rather than
`2 ^ m`. Together with double-sample symmetrization and the Ehrenfeucht–Haussler–Kearns–Valiant
lower bound, this yields the six-way *Fundamental Theorem of Statistical Learning* on countable
domains with measurable singletons
({name}`Cslib.MachineLearning.PACLearning.tfae_hasFiniteVCDim`):

```lean
open Cslib.MachineLearning.PACLearning in
section

example {α : Type} {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (m : ℕ) :
    growthFunction C m ≤ ∑ i ∈ Finset.range (d + 1), m.choose i :=
  growthFunction_le_sum_choose hC m

example {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {C : ConceptClass α Bool} :
    List.TFAE
      [HasUniformConvergence C Set.univ,
       IsERMLearnable C Set.univ,
       IsPACLearnable C Set.univ,
       IsPACLearnable C (realizableDistributions C),
       IsERMLearnable C (realizableDistributions C),
       HasFiniteVCDim C] :=
  tfae_hasFiniteVCDim

end
```

## Walkthrough: Threshold Classifiers Are Agnostically PAC Learnable
%%%
tag := "pac-walkthrough"
%%%

Let us apply the fundamental theorem end to end to the infinite class of threshold classifiers
`c_t(x) = decide (x < t)` on `ℕ`. Although `Thresholds` is infinite, no threshold can label a
smaller number `false` and a larger number `true`, so no two-element set can be shattered! Follow
the goal state step by step:

```lean
namespace ThresholdDemo

open Cslib.MachineLearning.PACLearning

/-- One-sided threshold classifiers `x ↦ decide (x < t)` on `ℕ`. -/
def Thresholds : ConceptClass ℕ Bool :=
  {c | ∃ t : ℕ, c = fun x => decide (x < t)}

/-- No finite set of cardinality ≥ 2 is shattered by `Thresholds`. -/
theorem card_le_one_of_shatters (W : Finset ℕ)
    (hW : SetShatters Thresholds (W : Set ℕ)) : W.card ≤ 1 := by
  -- Step 1: Assume for contradiction that `1 < W.card`, giving `a < b` in `W`.
  by_contra hgt
  have hone : 1 < W.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hone
  -- Order the two distinct elements as `a < b`.
  have hab_ex : ∃ a ∈ W, ∃ b ∈ W, a < b := by
    rcases lt_trichotomy x y with h | h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact absurd h hxy
    · exact ⟨y, hy, x, hx, h⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hab_ex
  -- Step 2: Shattering produces `{b} ⊆ W`, so `c b = true` and `c a = false`.
  have hb_sub : ({b} : Set ℕ) ⊆ (W : Set ℕ) :=
    Set.singleton_subset_iff.mpr hb
  obtain ⟨c, ⟨t, rfl⟩, hcb⟩ := hW {b} hb_sub
  -- Step 3: Evaluate set equality at `b` to deduce `b < t`.
  have hb_in : b ∈ (fun n => decide (n < t)) ⁻¹' {true} ∩ (W : Set ℕ) := by
    rw [hcb]; exact Set.mem_singleton b
  have hbt : b < t := of_decide_eq_true hb_in.1
  -- Step 4: Since `a < b < t`, `a` also lies in the intersection, so `a = b`!
  have ha_in : a ∈ (fun n => decide (n < t)) ⁻¹' {true} ∩ (W : Set ℕ) :=
    ⟨decide_eq_true (hab.trans hbt), ha⟩
  rw [hcb, Set.mem_singleton_iff] at ha_in
  omega

/-- `Thresholds` has finite VC dimension (every shattered size is `≤ 1`). -/
theorem hasFiniteVCDim_thresholds : HasFiniteVCDim Thresholds :=
  ⟨1, by rintro _ ⟨W, rfl, hW⟩; exact card_le_one_of_shatters W hW⟩

/-- Corollary: `Thresholds` is agnostically PAC learnable over all laws on `ℕ`,
with Sauer's linear growth bound `growthFunction Thresholds m ≤ m + 1`. -/
theorem thresholds_pac_and_growth :
    IsPACLearnable Thresholds Set.univ ∧
      ∀ m, growthFunction Thresholds m ≤ m + 1 := by
  refine ⟨isPACLearnable_univ_iff_hasFiniteVCDim.mpr hasFiniteVCDim_thresholds,
    fun m => ?_⟩
  have hs := growthFunction_le_sum_choose card_le_one_of_shatters m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right] at hs
  omega

end ThresholdDemo
```

Beyond VC theory, `CslibFrontier.MachineLearning` covers Rademacher complexity, PAC-Bayes bounds,
Natarajan multiclass learning, online regret minimization (Multiplicative Weights / Hedge and
Regret Matching, bridging back to coarse correlated equilibria in `GameTheory`), statistical query
dimension, and uniform Fourier learning (Kushilevitz–Mansour).
