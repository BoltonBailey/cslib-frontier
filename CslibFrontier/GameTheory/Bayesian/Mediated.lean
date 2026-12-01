/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bayesian.Basic
public import CslibFrontier.GameTheory.Strategic.Correlated
public import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mediated games and `k`-resilient correlated equilibria

This module formalizes mediated Bayesian games and interim versus ex-ante `k`-resilient correlated
equilibria following [DodisRabin2007], Sections 8.2 and 8.4.1 (pp. 187–189, 191–192):

* **Mediated games** ([DodisRabin2007], Section 8.2, p. 188): a mediator
  `f : Mediator ι T S := (∀ i, Option (T i)) → PMF (∀ i, S i)` receives reported types in
  `Option (T i)` (`none` represents the invalid/refusal symbol `⊥`) and samples a correlated
  action recommendation profile `s : ∀ i, S i`.
* **Interim vs. ex-ante `k`-resilient correlated equilibria** ([DodisRabin2007], Section 8.4.1,
  p. 192):
  - In an **interim** coalition deviation (`InterimCoalitionDev`, `Game.IsInterimKResilientCE`), a
    coalition `C` of size at most `k` pools its types `t|_C`, chooses joint reports `r_C`,
    observes the full vector of recommendations `s|_C` issued to `C`, and plays a correlated
    action distribution `play t_C s_C`.
  - In an **ex-ante** coalition deviation (`ExAnteCoalitionDev`, `Game.IsExAnteKResilientCE`), the
    coalition coordinates reports and per-member local switching kernels *before* seeing
    recommendations, without sharing recommendations across coalition members.
  - Every interim `k`-resilient CE is an ex-ante `k`-resilient CE
    (`IsInterimKResilientCE.toExAnte`), pre-mediation shared randomness adds no power to either
    notion (`IsInterimKResilientCE.forall_randomized_le`,
    `IsExAnteKResilientCE.forall_randomized_le`), and at `k = 1` on complete-information games both
    notions coincide with `CostGame.IsCorrelatedEquilibrium`
    (`ofPayoffGame_isInterimKResilientCE_one_iff`, `ofPayoffGame_isExAnteKResilientCE_one_iff`).
* **Sharp `2`-resilient ex-ante vs. interim separation** ([DodisRabin2007], Section 8.4.1,
  p. 192):
  - In the 3-player Boolean parity-anticoordination game `parityAntiCoordGame`, the uniform
    even-parity distribution `evenParityUniform` is a `2`-resilient ex-ante CE with payoff `3 / 2`
    for every player (`evenParityUniform_isExAnte2ResilientCE`), whereas **no** `2`-resilient
    interim CE exists (`not_exists_isInterim2ResilientCE_parityAntiCoordGame`).
  - Adding an opt-out action (`safeParityAntiCoordGame`) yields a 3-player game in which
    `2`-resilient interim CEs exist (all giving payoff `0` to every player,
    `none_isInterim2ResilientCE_safeParityAntiCoordGame` and
    `expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityAntiCoordGame`), while a
    `2`-resilient ex-ante CE achieves payoff `3 / 2 > 0` for every player
    (`evenParityUniformSome_isExAnte2ResilientCE_safeParityAntiCoordGame`).

## Main definitions

* `Cslib.GameTheory.Bayesian.Mediator`, `Mediator.honestKernel`, `Mediator.ofDist`:
  type-dependent mediators accepting `Option (T i)` (`T_i ∪ {⊥}`) reports.
* `Cslib.GameTheory.Bayesian.InterimCoalitionDev`, `Mediator.interimDeviateKernel`,
  `Cslib.GameTheory.Bayesian.Game.IsInterimKResilientCE`: interim `k`-resilient correlated
  equilibria.
* `Cslib.GameTheory.Bayesian.ExAnteCoalitionDev`, `ExAnteCoalitionDev.toInterim`,
  `Mediator.exAnteDeviateKernel`, `Cslib.GameTheory.Bayesian.Game.IsExAnteKResilientCE`: ex-ante
  `k`-resilient correlated equilibria.
* `Cslib.GameTheory.Bayesian.parityAntiCoordGame`, `evenParityUniform`,
  `safeParityAntiCoordGame`: 3-player finite witness games separating `2`-resilient ex-ante and
  interim correlated equilibria.

## Main results

* `Cslib.GameTheory.Bayesian.Game.IsInterimKResilientCE.toExAnte`: every interim `k`-resilient
  CE is an ex-ante `k`-resilient CE.
* `Cslib.GameTheory.Bayesian.Game.IsInterimKResilientCE.forall_randomized_le`,
  `Cslib.GameTheory.Bayesian.Game.IsExAnteKResilientCE.forall_randomized_le`: pre-mediation shared
  randomness cannot improve any coalition member's expected payoff.
* `Cslib.GameTheory.Bayesian.Game.ofPayoffGame_isInterimKResilientCE_one_iff`,
  `Cslib.GameTheory.Bayesian.Game.ofPayoffGame_isExAnteKResilientCE_one_iff`: exact equivalence
  with `CostGame.IsCorrelatedEquilibrium` on complete-information games at `k = 1`.
* `Cslib.GameTheory.Bayesian.evenParityUniform_isExAnte2ResilientCE`,
  `Cslib.GameTheory.Bayesian.not_exists_isInterim2ResilientCE_parityAntiCoordGame`: existence of a
  `2`-resilient ex-ante CE in a game with no `2`-resilient interim CE.
* `Cslib.GameTheory.Bayesian.none_isInterim2ResilientCE_safeParityAntiCoordGame`,
  `expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityAntiCoordGame`,
  `evenParityUniformSome_isExAnte2ResilientCE_safeParityAntiCoordGame`:
  strict Pareto payoff dominance of a `2`-resilient ex-ante CE over every `2`-resilient interim
  CE.

## References

* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.2
  (pp. 187–189) and Section 8.4.1 (pp. 191–192)
-/

public section

namespace Cslib.GameTheory.Bayesian

open Cslib.GameTheory Cslib.Probability Cslib.Probability.PMF
open Finset Function

/-! ### Mediators and `k`-resilient correlated equilibria (§8.2, §8.4.1) -/

/-- A **mediator** for a Bayesian game with types `T` and actions `S` ([DodisRabin2007],
Section 8.2, p. 188): given each player's report in `Option (T i)` (where `none` models refusal or
an invalid type `⊥`), the mediator samples a correlated action recommendation profile in
`PMF (∀ i, S i)` and privately delivers coordinate `s i` to player `i`. -/
abbrev Mediator (ι : Type*) (T S : ι → Type*) :=
  (∀ i, Option (T i)) → PMF (∀ i, S i)

namespace Mediator

variable {ι : Type*} {T S : ι → Type*}

/-- The honest mediated action-profile kernel: every player reports `some (t j)` and plays the
recommended action `s j`. -/
@[expose] def honestKernel (f : Mediator ι T S) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  f fun j => some (t j)

/-- A complete-information mediator ignoring trivial reports and always sampling from `σ`. -/
@[expose] def ofDist (σ : PMF (∀ i, S i)) : Mediator ι (fun _ => Unit) S :=
  fun _ => σ

@[simp]
theorem ofDist_honestKernel (σ : PMF (∀ i, S i)) (t : ι → Unit) :
    (ofDist σ).honestKernel t = σ :=
  rfl

end Mediator

/-- An **interim coalition deviation** by coalition `C` in a mediated game ([DodisRabin2007],
Section 8.4.1, p. 192): coalition `C` pools its true types `t|_C`, chooses joint reports
`report tC : ∀ j : C, Option (T j.val)` (allowing refusal `none`), observes the full vector of
recommendations `s|_C` delivered by the mediator to `C`, and jointly samples actions
`play tC sC : PMF (∀ j : C, S j.val)`. -/
structure InterimCoalitionDev {ι : Type*} (T S : ι → Type*) (C : Finset ι) where
  /-- Joint report vector submitted by `C` to the mediator given pooled true types `tC`. -/
  report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val)
  /-- Correlated action distribution played by `C` given pooled true types `tC` and pooled
  recommendations `sC`. -/
  play : (∀ j : C, T j.val) → (∀ j : C, S j.val) → PMF (∀ j : C, S j.val)

/-- An **ex-ante coalition deviation** by coalition `C` in a mediated game ([DodisRabin2007],
Section 8.4.1, p. 192): coalition `C` pools its true types `t|_C` *before* contacting the mediator
to choose joint reports `report tC` and independent per-member switching kernels
`switch tC j : S j.val → PMF (S j.val)`, so each member `j ∈ C` modifies its own recommendation
without seeing the recommendations sent to other members of `C`. -/
structure ExAnteCoalitionDev {ι : Type*} (T S : ι → Type*) (C : Finset ι) where
  /-- Joint report vector submitted by `C` to the mediator given pooled true types `tC`. -/
  report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val)
  /-- Local switching kernel for each member `j ∈ C`, depending only on `tC` and `j`'s own
  recommendation. -/
  switch : (∀ j : C, T j.val) → ∀ j : C, S j.val → PMF (S j.val)

/-- Every ex-ante coalition deviation embeds as an interim coalition deviation whose post-mediation
action choice is the independent product of the local switching kernels. -/
noncomputable def ExAnteCoalitionDev.toInterim {ι : Type*} {T S : ι → Type*}
    [∀ j, Fintype (S j)] {C : Finset ι} (dev : ExAnteCoalitionDev T S C) :
    InterimCoalitionDev T S C where
  report := dev.report
  play tC sC := PMF.pi fun j : C => dev.switch tC j (sC j)

namespace Mediator

variable {ι : Type*} {T S : ι → Type*} [DecidableEq ι]

/-- The action-profile kernel induced when coalition `C` executes interim deviation `dev` and
outsiders `j ∉ C` report `some (t j)` and follow their recommendations. -/
noncomputable def interimDeviateKernel (f : Mediator ι T S) (C : Finset ι)
    (dev : InterimCoalitionDev T S C) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  let tC : ∀ j : C, T j.val := fun j => t j.val
  let r : ∀ j, Option (T j) := patchCoalition C (dev.report tC) (fun j => some (t j))
  (f r).bind fun s =>
    (dev.play tC (fun j : C => s j.val)).map fun aC => patchCoalition C aC s

/-- The action-profile kernel induced when coalition `C` executes ex-ante deviation `dev`. -/
noncomputable def exAnteDeviateKernel [∀ j, Fintype (S j)] (f : Mediator ι T S) (C : Finset ι)
    (dev : ExAnteCoalitionDev T S C) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  f.interimDeviateKernel C dev.toInterim t

theorem sum_interimDeviateKernel_mul [Fintype ι] [∀ j, Fintype (S j)]
    (f : Mediator ι T S) (C : Finset ι) (dev : InterimCoalitionDev T S C)
    (t : ∀ j, T j) (g : (∀ j, S j) → ℝ) :
    ∑ a : ∀ j, S j, (f.interimDeviateKernel C dev t a).toReal * g a =
      ∑ s : ∀ j, S j,
        (f (patchCoalition C (dev.report fun j : C => t j.val) (fun j => some (t j))) s).toReal *
          ∑ aC : ∀ j : C, S j.val,
            (dev.play (fun j : C => t j.val) (fun j : C => s j.val) aC).toReal *
              g (patchCoalition C aC s) := by
  rw [interimDeviateKernel, PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PMF.sum_map_mul]

end Mediator

namespace Game

section MediatedEquilibria

variable {ι : Type*} {T S : ι → Type*}
  [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
  (G : Game ι T S)

/-- A mediator `f` is an **interim `k`-resilient correlated equilibrium** of `G` ([DodisRabin2007],
Section 8.4.1, p. 192) if for every coalition `C` of cardinality at most `k`, every interim
deviation `dev : InterimCoalitionDev T S C`, and every `i ∈ C`, player `i`'s expected payoff
under `dev` is at most its honest mediated expected payoff. -/
@[expose] def IsInterimKResilientCE (k : ℕ) (f : Mediator ι T S) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (dev : InterimCoalitionDev T S C), ∀ i ∈ C,
    G.expectedPayoff (f.interimDeviateKernel C dev) i ≤ G.expectedPayoff f.honestKernel i

/-- A mediator `f` is an **ex-ante `k`-resilient correlated equilibrium** of `G` ([DodisRabin2007],
Section 8.4.1, p. 192) if for every coalition `C` of cardinality at most `k`, every ex-ante
deviation `dev : ExAnteCoalitionDev T S C`, and every `i ∈ C`, player `i`'s expected payoff under
`dev` is at most its honest mediated expected payoff. -/
@[expose] def IsExAnteKResilientCE (k : ℕ) (f : Mediator ι T S) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (dev : ExAnteCoalitionDev T S C), ∀ i ∈ C,
    G.expectedPayoff (f.exAnteDeviateKernel C dev) i ≤ G.expectedPayoff f.honestKernel i

/-- Every interim `k`-resilient correlated equilibrium is an ex-ante `k`-resilient correlated
equilibrium ([DodisRabin2007], Section 8.4.1, p. 192). -/
theorem IsInterimKResilientCE.toExAnte {G : Game ι T S} {k : ℕ} {f : Mediator ι T S}
    (h : G.IsInterimKResilientCE k f) : G.IsExAnteKResilientCE k f :=
  fun C hC dev i hi => h C hC dev.toInterim i hi

/-- Interim `k`-resilient correlated equilibrium is antitone in `k`. -/
theorem IsInterimKResilientCE.anti {G : Game ι T S} {k₁ k₂ : ℕ} {f : Mediator ι T S}
    (h : G.IsInterimKResilientCE k₂ f) (hk : k₁ ≤ k₂) : G.IsInterimKResilientCE k₁ f :=
  fun C hC dev i hi => h C (hC.trans hk) dev i hi

/-- Ex-ante `k`-resilient correlated equilibrium is antitone in `k`. -/
theorem IsExAnteKResilientCE.anti {G : Game ι T S} {k₁ k₂ : ℕ} {f : Mediator ι T S}
    (h : G.IsExAnteKResilientCE k₂ f) (hk : k₁ ≤ k₂) : G.IsExAnteKResilientCE k₁ f :=
  fun C hC dev i hi => h C (hC.trans hk) dev i hi

/-- **Pre-mediation shared randomness adds no power to interim deviations**: if `f` is an interim
`k`-resilient CE, then sampling an interim deviation `dev a` from any shared-randomness
distribution `μ : PMF α` cannot increase any coalition member's expected payoff. -/
theorem IsInterimKResilientCE.forall_randomized_le {G : Game ι T S} {k : ℕ} {f : Mediator ι T S}
    (h : G.IsInterimKResilientCE k f) {C : Finset ι} (hC : C.card ≤ k)
    {α : Type*} (μ : PMF α) (dev : α → InterimCoalitionDev T S C)
    {i : ι} (hi : i ∈ C) :
    G.expectedPayoff (fun t => μ.bind fun a => f.interimDeviateKernel C (dev a) t) i ≤
      G.expectedPayoff f.honestKernel i :=
  G.expectedPayoff_bind_le μ (fun a => f.interimDeviateKernel C (dev a)) i
    fun a => h C hC (dev a) i hi

/-- **Pre-mediation shared randomness adds no power to ex-ante deviations**: if `f` is an ex-ante
`k`-resilient CE, then sampling an ex-ante deviation `dev a` from any shared-randomness
distribution `μ : PMF α` cannot increase any coalition member's expected payoff. -/
theorem IsExAnteKResilientCE.forall_randomized_le {G : Game ι T S} {k : ℕ} {f : Mediator ι T S}
    (h : G.IsExAnteKResilientCE k f) {C : Finset ι} (hC : C.card ≤ k)
    {α : Type*} (μ : PMF α) (dev : α → ExAnteCoalitionDev T S C)
    {i : ι} (hi : i ∈ C) :
    G.expectedPayoff (fun t => μ.bind fun a => f.exAnteDeviateKernel C (dev a) t) i ≤
      G.expectedPayoff f.honestKernel i :=
  G.expectedPayoff_bind_le μ (fun a => f.exAnteDeviateKernel C (dev a)) i
    fun a => h C hC (dev a) i hi

/-- On a complete-information game `ofPayoffGame G₀`, interim `1`-resilient correlated equilibria
of `Mediator.ofDist σ` coincide with classical `CostGame.IsCorrelatedEquilibrium` of
`Cslib.Probability.PMF.toStdSimplex σ`. -/
theorem ofPayoffGame_isInterimKResilientCE_one_iff (G₀ : PayoffGame ι S)
    (σ : PMF (∀ j, S j)) :
    (ofPayoffGame G₀).IsInterimKResilientCE 1 (Mediator.ofDist σ) ↔
      G₀.toCostGame.IsCorrelatedEquilibrium (toStdSimplex σ) := by
  classical
  have hhonest (i : ι) :
      (ofPayoffGame G₀).expectedPayoff (Mediator.ofDist σ).honestKernel i =
        -((toStdSimplex σ).weights.sum fun s w => w * G₀.toCostGame.cost i s) := by
    rw [ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel,
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [toStdSimplex, PayoffGame.toCostGame_cost]
  constructor
  · intro h i δ
    let dev : InterimCoalitionDev (fun _ => Unit) S {i} :=
      { report := fun _ _ => some ()
        play := fun _ sC => PMF.pure fun j =>
          (Finset.mem_singleton.mp j.property).symm ▸ δ (sC ⟨i, Finset.mem_singleton_self i⟩) }
    have h1 := h {i} (by simp) dev i (Finset.mem_singleton_self i)
    rw [ofPayoffGame_expectedPayoff, Mediator.sum_interimDeviateKernel_mul, hhonest] at h1
    have hdev_eq :
        ∑ s : ∀ j, S j, (σ s).toReal *
            ∑ aC : ∀ j : ({i} : Finset ι), S j.val,
              (dev.play (fun _ => ()) (fun j => s j.val) aC).toReal *
                G₀.payoff i (patchCoalition {i} aC s) =
          -((toStdSimplex σ).weights.sum fun s w =>
              w * G₀.toCostGame.cost i (Function.update s i (δ (s i)))) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [dev]
      rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), patchCoalition_singleton]
      simp [toStdSimplex, PayoffGame.toCostGame_cost]
    have h1' :
        ∑ s : ∀ j, S j, (σ s).toReal *
            ∑ aC : ∀ j : ({i} : Finset ι), S j.val,
              (dev.play (fun _ => ()) (fun j => s j.val) aC).toReal *
                G₀.payoff i (patchCoalition {i} aC s) ≤
          -((toStdSimplex σ).weights.sum fun s w => w * G₀.toCostGame.cost i s) := by
      simpa only [Mediator.ofDist] using h1
    rw [hdev_eq] at h1'
    linarith
  · intro hce C hC dev i hi
    have hCeq : C = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
      by_contra hne
      have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨j, hj, i, hi, hne⟩
      omega⟩
    subst hCeq
    rw [ofPayoffGame_expectedPayoff, Mediator.sum_interimDeviateKernel_mul,
      ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel]
    simp only [Mediator.ofDist]
    have hcond (a b : S i) :
        ∑ s : ∀ j, S j, (σ s).toReal *
            (if s i = a then G₀.payoff i (Function.update s i b) else 0) ≤
          ∑ s : ∀ j, S j, (σ s).toReal * (if s i = a then G₀.payoff i s else 0) := by
      have hc := (CostGame.isCorrelatedEquilibrium_iff.mp hce) i a b
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)] at hc
      have hL :
          (∑ s : ∀ j, S j, (toStdSimplex σ).weights s *
              if s i = a then G₀.toCostGame.cost i s else 0) =
            -(∑ s : ∀ j, S j, (σ s).toReal * if s i = a then G₀.payoff i s else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s i = a <;> simp [hs, toStdSimplex, PayoffGame.toCostGame_cost]
      have hR :
          (∑ s : ∀ j, S j, (toStdSimplex σ).weights s *
              if s i = a then G₀.toCostGame.cost i (Function.update s i b) else 0) =
            -(∑ s : ∀ j, S j, (σ s).toReal *
              if s i = a then G₀.payoff i (Function.update s i b) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s i = a <;> simp [hs, toStdSimplex, PayoffGame.toCostGame_cost]
      rw [hL, hR] at hc
      linarith
    let μ (a : S i) : PMF (S i) :=
      (dev.play (fun _ => ())
        (fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ a)).map
        fun aC : ∀ j : ({i} : Finset ι), S j.val => aC ⟨i, Finset.mem_singleton_self i⟩
    have hinner (s : ∀ j, S j) :
        ∑ aC : ∀ j : ({i} : Finset ι), S j.val,
            (dev.play (fun _ => ()) (fun j => s j.val) aC).toReal *
              G₀.payoff i (patchCoalition {i} aC s) =
          ∑ b : S i, (μ (s i) b).toReal * G₀.payoff i (Function.update s i b) := by
      have hs_eq : (fun j : ({i} : Finset ι) => s j.val) =
          fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ s i := by
        funext j; obtain ⟨j, hj⟩ := j; obtain rfl := Finset.mem_singleton.mp hj; rfl
      rw [hs_eq]
      simp_rw [patchCoalition_singleton]
      exact (PMF.sum_map_mul _ (fun aC : ∀ j : ({i} : Finset ι), S j.val =>
        aC ⟨i, Finset.mem_singleton_self i⟩)
        (fun b => G₀.payoff i (Function.update s i b))).symm
    simp_rw [hinner]
    have hgroupL :
        ∑ s : ∀ j, S j, (σ s).toReal *
            ∑ b : S i, (μ (s i) b).toReal * G₀.payoff i (Function.update s i b) =
          ∑ a : S i, ∑ b : S i, (μ a b).toReal *
            ∑ s : ∀ j, S j, (σ s).toReal *
              (if s i = a then G₀.payoff i (Function.update s i b) else 0) := by
      simpa only [mul_ite, mul_zero] using Game.sum_fiber_mul_sum
        (fun s : ∀ j, S j => s i)
        (fun s => (σ s).toReal)
        (fun a b => (μ a b).toReal)
        (fun s b => G₀.payoff i (Function.update s i b))
    have hgroupR :
        ∑ s : ∀ j, S j, (σ s).toReal * G₀.payoff i s =
          ∑ a : S i, ∑ s : ∀ j, S j, (σ s).toReal * (if s i = a then G₀.payoff i s else 0) := by
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (s i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hgroupL, hgroupR]
    refine Finset.sum_le_sum fun a _ => ?_
    exact PMF.sum_mul_le (μ a) _ _ (hcond a)

/-- At `k = 1`, ex-ante and interim correlated equilibria coincide on complete-information games
(and equal `CostGame.IsCorrelatedEquilibrium`). -/
theorem ofPayoffGame_isExAnteKResilientCE_one_iff (G₀ : PayoffGame ι S)
    (σ : PMF (∀ j, S j)) :
    (ofPayoffGame G₀).IsExAnteKResilientCE 1 (Mediator.ofDist σ) ↔
      G₀.toCostGame.IsCorrelatedEquilibrium (toStdSimplex σ) := by
  classical
  refine ⟨fun h => ?_, fun h =>
    ((ofPayoffGame_isInterimKResilientCE_one_iff G₀ σ).mpr h).toExAnte⟩
  rw [← ofPayoffGame_isInterimKResilientCE_one_iff]
  intro C hC dev i hi
  have hCeq : C = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
    by_contra hne
    have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨j, hj, i, hi, hne⟩
    omega⟩
  subst hCeq
  let devEA : ExAnteCoalitionDev (fun _ => Unit) S {i} :=
    { report := dev.report
      switch := fun tC j a =>
        (dev.play tC fun m => (Finset.mem_singleton.mp m.property).symm ▸
            ((Finset.mem_singleton.mp j.property) ▸ a)).map
          fun aC => aC j }
  have hkern : (Mediator.ofDist σ).interimDeviateKernel {i} dev =
      (Mediator.ofDist σ).exAnteDeviateKernel {i} devEA := by
    funext t
    simp only [Mediator.exAnteDeviateKernel, Mediator.interimDeviateKernel,
      ExAnteCoalitionDev.toInterim]
    congr 1
    funext s
    congr 1
    ext aC
    rw [PMF.pi_apply]
    have hprod :
        ∏ j : ({i} : Finset ι), devEA.switch (fun m => t m.val) j (s j.val) (aC j) =
          devEA.switch (fun m => t m.val) ⟨i, Finset.mem_singleton_self i⟩ (s i)
            (aC ⟨i, Finset.mem_singleton_self i⟩) := by
      refine Finset.prod_eq_single (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι)) ?_ ?_
      · intro j _ hj
        exfalso
        apply hj
        ext
        exact Finset.mem_singleton.mp j.property
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hprod]
    simp only [devEA, PMF.map_apply]
    have hs_eq : (fun m : ({i} : Finset ι) =>
        (Finset.mem_singleton.mp m.property).symm ▸ s i) = fun m => s m.val := by
      funext m; obtain ⟨m, hm⟩ := m; obtain rfl := Finset.mem_singleton.mp hm; rfl
    rw [hs_eq]
    rw [tsum_eq_single aC]
    · simp
    · intro b hb
      have hne : aC ⟨i, Finset.mem_singleton_self i⟩ ≠ b ⟨i, Finset.mem_singleton_self i⟩ := by
        intro heq
        apply hb
        funext j
        obtain ⟨j, hj⟩ := j
        obtain rfl := Finset.mem_singleton.mp hj
        exact heq.symm
      simp [hne]
  rw [hkern]
  exact h {i} (by simp) devEA i (Finset.mem_singleton_self i)

end MediatedEquilibria

end Game

/-! ### `2`-resilient ex-ante vs. interim CE separation (§8.4.1, p. 192) -/

section Separation

/-- **3-player Boolean parity-anticoordination game** witnessing the separation between
`2`-resilient ex-ante and `2`-resilient interim correlated equilibria ([DodisRabin2007],
Section 8.4.1, p. 192): each player `i : Fin 3` plays a bit `a i : Bool` and receives `1` if the
global XOR is `false` (`a 0 ^^ a 1 ^^ a 2 = false`) plus `1` if `a i ≠ a (i + 1)`. -/
@[expose] def parityAntiCoordGame : PayoffGame (Fin 3) (fun _ => Bool) where
  payoff i a :=
    (if (a 0 ^^ a 1 ^^ a 2) = false then (1 : ℝ) else 0) +
      (if a i ≠ a (i + 1) then (1 : ℝ) else 0)

/-- Natural-number payoff helper for fast decidable checks on `Bool × Bool × Bool`. -/
private def parityPayoffNat (i : Fin 3) (b₀ b₁ b₂ : Bool) : ℕ :=
  (if (b₀ ^^ b₁ ^^ b₂) = false then 1 else 0) +
    (if (match i with | ⟨0, _⟩ => b₀ != b₁ | ⟨1, _⟩ => b₁ != b₂ | ⟨2, _⟩ => b₂ != b₀)
      then 1 else 0)

private theorem parityAntiCoordGame_eq_natCast (i : Fin 3) (a : Fin 3 → Bool) :
    parityAntiCoordGame.payoff i a = (parityPayoffNat i (a 0) (a 1) (a 2) : ℝ) := by
  fin_cases i <;>
    simp only [parityAntiCoordGame, parityPayoffNat, Nat.cast_add] <;>
    congr 1 <;>
    (split_ifs <;> simp_all)

private theorem parityPayoffNat_interim_eq_two (k : Fin 3) (b₀ b₁ b₂ : Bool)
    (he : (b₀ ^^ b₁ ^^ b₂) = false) :
    (match k with
    | ⟨0, _⟩ => parityPayoffNat 0 (!(b₀ ^^ b₂)) b₁ true
    | ⟨1, _⟩ => parityPayoffNat 1 true (!(b₁ ^^ b₀)) b₂
    | ⟨2, _⟩ => parityPayoffNat 2 b₀ true (!(b₂ ^^ b₁))) = 2 := by
  revert k b₀ b₁ b₂ he; decide

private theorem parityPayoffNat_sum_le_five (b₀ b₁ b₂ : Bool) :
    parityPayoffNat 0 b₀ b₁ b₂ + parityPayoffNat 1 b₀ b₁ b₂ + parityPayoffNat 2 b₀ b₁ b₂ ≤ 5 := by
  revert b₀ b₁ b₂; decide

private theorem parityPayoffNat_sum_le_rhs_real (b₀ b₁ b₂ : Bool) :
    (parityPayoffNat 0 b₀ b₁ b₂ : ℝ) + (parityPayoffNat 1 b₀ b₁ b₂ : ℝ) +
        (parityPayoffNat 2 b₀ b₁ b₂ : ℝ) ≤
      (1 + if b₂ = true then (1 : ℝ) else 0) + (1 + if b₀ = true then (1 : ℝ) else 0) +
        (1 + if b₁ = true then (1 : ℝ) else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [parityPayoffNat] <;> norm_num

private theorem parityPayoffNat_sum_add_two_le_rhs_real (b₀ b₁ b₂ : Bool)
    (hodd : (b₀ ^^ b₁ ^^ b₂) = true) :
    (parityPayoffNat 0 b₀ b₁ b₂ : ℝ) + (parityPayoffNat 1 b₀ b₁ b₂ : ℝ) +
        (parityPayoffNat 2 b₀ b₁ b₂ : ℝ) + 2 ≤
      (1 + if b₂ = true then (1 : ℝ) else 0) + (1 + if b₀ = true then (1 : ℝ) else 0) +
        (1 + if b₁ = true then (1 : ℝ) else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all [parityPayoffNat] <;> norm_num

/-- The uniform distribution over the four even-parity profiles `(b₀, b₁, b₀ ^^ b₁) : Fin 3 → Bool`.
Each pair of coordinates uniquely determines the third, while every single coordinate is
independent of each other coordinate. -/
noncomputable def evenParityUniform : PMF (Fin 3 → Bool) :=
  (PMF.uniformOfFintype (Bool × Bool)).map fun p i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
    | ⟨2, _⟩ => p.1 ^^ p.2

/-- Explicit formula for expectations under `evenParityUniform`. -/
private theorem sum_evenParityUniform_mul (g : (Fin 3 → Bool) → ℝ) :
    ∑ s : Fin 3 → Bool, (evenParityUniform s).toReal * g s =
      (1 / 4 : ℝ) * ∑ p : Bool × Bool, g (fun i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
        | ⟨2, _⟩ => p.1 ^^ p.2) := by
  rw [evenParityUniform, PMF.sum_map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num [Fintype.card_prod]

/-- Honest expected payoff of every player under `evenParityUniform` in `parityAntiCoordGame`
is `3 / 2`. -/
theorem expectedPayoff_evenParityUniform_parityAntiCoordGame (i : Fin 3) :
    (Game.ofPayoffGame parityAntiCoordGame).expectedPayoff
        (Mediator.ofDist evenParityUniform).honestKernel i = 3 / 2 := by
  rw [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel, sum_evenParityUniform_mul]
  fin_cases i <;>
    simp [parityAntiCoordGame, Fintype.sum_prod_type] <;>
    norm_num

/-- Algebraic bound for deterministic ex-ante deviations on `evenParityUniform`:
if coordinate `j₀ ≠ i` stays truthful (`d j₀ = id`), then player `i`'s average payoff over the four
even-parity profiles is at most `3 / 2`. -/
private theorem exAnte_det_bound_parityAntiCoordGame (i j₀ : Fin 3) (hne : j₀ ≠ i)
    (d : Fin 3 → Bool → Bool) (hd : ∀ b, d j₀ b = b) :
    (1 / 4 : ℝ) * ∑ p : Bool × Bool,
        parityAntiCoordGame.payoff i (fun m => d m (match m with
          | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2)) ≤ 3 / 2 := by
  let prof (p : Bool × Bool) : Fin 3 → Bool :=
    fun m => d m (match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2)
  -- For any `x, y : Bool`, `[x ≠ false] + [x ≠ true] = 1`, and if `a₀ ^^ a₁ ^^ a₂ = false` and
  -- `a i ≠ a (i + 1)` both hold, then `a (i + 2) = true`.
  have hcase_next (h1 : j₀ = i + 1) :
      ∑ p : Bool × Bool, parityAntiCoordGame.payoff i (prof p) ≤ 6 := by
    have hpt (p : Bool × Bool) :
        parityAntiCoordGame.payoff i (prof p) ≤
          1 + if prof p i ≠ prof p (i + 1) then (1 : ℝ) else 0 := by
      simp only [parityAntiCoordGame]
      split_ifs <;> linarith
    refine (Finset.sum_le_sum fun p _ => hpt p).trans ?_
    have hsum_neq : ∑ p : Bool × Bool, (if prof p i ≠ prof p (i + 1) then (1 : ℝ) else 0) = 2 := by
      subst h1
      have h01 : ((0 : Fin 3) + 1) = 1 := rfl
      have h11 : ((1 : Fin 3) + 1) = 2 := rfl
      have h21 : ((2 : Fin 3) + 1) = 0 := rfl
      fin_cases i
      · rw [Fin.zero_eta, h01] at hd ⊢
        simp only [prof, hd, Fintype.sum_prod_type, Fintype.sum_bool]
        rcases Bool.eq_false_or_eq_true (d 0 false) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (d 0 true) with hb | hb <;>
          simp [ha, hb] <;> norm_num
      · rw [Fin.mk_one, h11] at hd ⊢
        simp only [prof, hd, Fintype.sum_prod_type, Fintype.sum_bool]
        rcases Bool.eq_false_or_eq_true (d 1 false) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (d 1 true) with hb | hb <;>
          simp [ha, hb] <;> norm_num
      · have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        rw [h2, h21] at hd ⊢
        simp only [prof, hd, Fintype.sum_prod_type, Fintype.sum_bool]
        rcases Bool.eq_false_or_eq_true (d 2 false) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (d 2 true) with hb | hb <;>
          simp [ha, hb] <;> norm_num
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, hsum_neq]
    norm_num
  have hcase_prev (h2 : j₀ = i + 2) :
      ∑ p : Bool × Bool, parityAntiCoordGame.payoff i (prof p) ≤ 6 := by
    have hpt (p : Bool × Bool) :
        parityAntiCoordGame.payoff i (prof p) ≤
          1 + if prof p (i + 2) = true then (1 : ℝ) else 0 := by
      have hnat : ∀ a₀ a₁ a₂ : Bool,
          parityPayoffNat i a₀ a₁ a₂ ≤
            1 + if (match i + 2 with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂) = true
                then 1 else 0 := by
        fin_cases i <;> decide
      rw [parityAntiCoordGame_eq_natCast]
      have hle := hnat (prof p 0) (prof p 1) (prof p 2)
      have hcast : (parityPayoffNat i (prof p 0) (prof p 1) (prof p 2) : ℝ) ≤
          ((1 + if (match i + 2 with
              | ⟨0, _⟩ => prof p 0 | ⟨1, _⟩ => prof p 1 | ⟨2, _⟩ => prof p 2) = true
            then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hle
      refine hcast.trans_eq ?_
      fin_cases i <;> simp [Nat.cast_add]
    refine (Finset.sum_le_sum fun p _ => hpt p).trans ?_
    have hsum_true : ∑ p : Bool × Bool, (if prof p (i + 2) = true then (1 : ℝ) else 0) = 2 := by
      subst h2
      have h02 : ((0 : Fin 3) + 2) = 2 := rfl
      have h12 : ((1 : Fin 3) + 2) = 0 := rfl
      have h22 : ((2 : Fin 3) + 2) = 1 := rfl
      fin_cases i
      · rw [Fin.zero_eta, h02] at hd ⊢
        simp only [prof, hd, Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
      · rw [Fin.mk_one, h12] at hd ⊢
        simp only [prof, hd, Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
      · have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        rw [h2, h22] at hd ⊢
        simp only [prof, hd, Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, hsum_true]
    norm_num
  have hsum_le : ∑ p : Bool × Bool, parityAntiCoordGame.payoff i (prof p) ≤ 6 := by
    have hcases : j₀ = i + 1 ∨ j₀ = i + 2 := by
      fin_cases i <;> fin_cases j₀ <;> simp_all
    rcases hcases with h1 | h2
    · exact hcase_next h1
    · exact hcase_prev h2
  linarith

/-- **Ex-ante `2`-resilience of `evenParityUniform`** in `parityAntiCoordGame`: no coalition of
size at most `2` acting without sharing recommendations can increase any member's expected payoff
above `3 / 2`. -/
theorem evenParityUniform_isExAnte2ResilientCE :
    (Game.ofPayoffGame parityAntiCoordGame).IsExAnteKResilientCE 2
      (Mediator.ofDist evenParityUniform) := by
  intro C hC dev i hi
  rw [expectedPayoff_evenParityUniform_parityAntiCoordGame i,
    Game.ofPayoffGame_expectedPayoff, Mediator.exAnteDeviateKernel,
    Mediator.sum_interimDeviateKernel_mul]
  simp only [Mediator.ofDist, ExAnteCoalitionDev.toInterim]
  rw [sum_evenParityUniform_mul]
  have hdet (δ : ∀ j : C, Bool → Bool) :
      (1 / 4 : ℝ) * ∑ p : Bool × Bool,
        parityAntiCoordGame.payoff i
          (patchCoalition C (fun j : C => δ j (match j.val with
            | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2))
            (fun m => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2)) ≤
        3 / 2 := by
    have hex : ∃ (j₀ : Fin 3), j₀ ≠ i ∧ j₀ ∉ C := by
      have hlt : C.card < (Finset.univ : Finset (Fin 3)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨j₀, fun h => hj₀ (h ▸ hi), hj₀⟩
    obtain ⟨j₀, hj₀_ne, hj₀_not⟩ := hex
    let d : Fin 3 → Bool → Bool := fun j b => if hj : j ∈ C then δ ⟨j, hj⟩ b else b
    have hpatch (p : Bool × Bool) :
        patchCoalition C (fun j : C => δ j (match j.val with
            | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2))
          (fun m => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2) =
          fun m => d m (match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2) := by
      funext m
      by_cases hm : m ∈ C <;> simp [patchCoalition, d, hm]
    simp_rw [hpatch]
    exact exAnte_det_bound_parityAntiCoordGame i j₀ hj₀_ne d (fun b => by simp [d, hj₀_not])
  let tablePMF : PMF (∀ j : C, Bool → Bool) :=
    PMF.pi fun j : C =>
      (dev.switch (fun _ => ()) j false).bind fun b₀ =>
        (dev.switch (fun _ => ()) j true).map fun b₁ b => cond b b₁ b₀
  have htable_eval (j : C) (s : Bool) :
      tablePMF.map (fun δ => δ j s) = dev.switch (fun _ => ()) j s := by
    have hcomp : (fun δ : ∀ m : C, Bool → Bool => δ j s) =
        (fun f : Bool → Bool => f s) ∘ (fun δ => δ j) := rfl
    rw [hcomp, ← PMF.map_comp]
    dsimp only [tablePMF]
    rw [PMF.pi_map_eval]
    cases s
    · rw [PMF.map_bind]
      have hinner (b₀ : Bool) :
          ((dev.switch (fun _ => ()) j true).map fun b₁ b => cond b b₁ b₀).map
              (fun f => f false) = PMF.pure b₀ := by
        rw [PMF.map_comp]
        exact PMF.map_const _ b₀
      simp_rw [hinner]
      exact PMF.bind_pure _
    · rw [PMF.map_bind]
      have hinner (b₀ : Bool) :
          ((dev.switch (fun _ => ()) j true).map fun b₁ b => cond b b₁ b₀).map
              (fun f => f true) = dev.switch (fun _ => ()) j true := by
        rw [PMF.map_comp]
        exact PMF.map_id _
      simp_rw [hinner]
      exact PMF.bind_const _ _
  have hpi_eq (sC : ∀ j : C, Bool) :
      PMF.pi (fun j : C => dev.switch (fun _ => ()) j (sC j)) =
        tablePMF.map (fun δ (j : C) => δ j (sC j)) := by
    have hmap :
        PMF.pi (fun j : C => ((dev.switch (fun _ => ()) j false).bind fun b₀ =>
          (dev.switch (fun _ => ()) j true).map fun b₁ b => cond b b₁ b₀).map
            fun f => f (sC j)) =
          tablePMF.map (fun δ (j : C) => δ j (sC j)) :=
      PMF.pi_map (fun j : C => (dev.switch (fun _ => ()) j false).bind fun b₀ =>
        (dev.switch (fun _ => ()) j true).map fun b₁ b => cond b b₁ b₀)
        (fun j f => f (sC j))
    rw [← hmap]
    congr 1
    funext j
    have heq := htable_eval j (sC j)
    have hcomp : (fun δ : ∀ m : C, Bool → Bool => δ j (sC j)) =
        (fun f : Bool → Bool => f (sC j)) ∘ (fun δ => δ j) := rfl
    rw [hcomp, ← PMF.map_comp] at heq
    dsimp only [tablePMF] at heq
    rw [PMF.pi_map_eval] at heq
    exact heq.symm
  have havg :
      (1 / 4 : ℝ) * ∑ p : Bool × Bool,
        ∑ aC : ∀ j : C, Bool,
          (PMF.pi (fun j : C => dev.switch (fun _ => ()) j (match j.val with
              | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2)) aC).toReal *
            parityAntiCoordGame.payoff i
              (patchCoalition C aC fun m =>
                match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2) =
      ∑ δ : ∀ j : C, Bool → Bool, (tablePMF δ).toReal *
        ((1 / 4 : ℝ) * ∑ p : Bool × Bool,
          parityAntiCoordGame.payoff i
            (patchCoalition C (fun j : C => δ j (match j.val with
              | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2))
              (fun m => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, _⟩ => p.1 ^^ p.2))) := by
    simp_rw [hpi_eq, PMF.sum_map_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [havg]
  exact PMF.sum_mul_le tablePMF _ (3 / 2) hdet

private theorem sum_sub_three_le_zero {α : Type*} [Fintype α] (w : α → ℝ)
    (rhs pay : Fin 3 → α → ℝ)
    (hstep : ∀ k : Fin 3, ∑ s, w s * rhs k s ≤ ∑ s, w s * pay k s) :
    ∑ s, w s * ((∑ k : Fin 3, rhs k s) - ∑ k : Fin 3, pay k s) ≤ 0 := by
  have hlhs :
      ∑ s, w s * ((∑ k : Fin 3, rhs k s) - ∑ k : Fin 3, pay k s) =
        (∑ k : Fin 3, ∑ s, w s * rhs k s) - ∑ k : Fin 3, ∑ s, w s * pay k s := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hlhs, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith [hstep 0, hstep 1, hstep 2]

private theorem isInterim2ResilientCE_pair_pure_le {S : Fin 3 → Type*} [∀ j, Fintype (S j)]
    {G₀ : PayoffGame (Fin 3) S} {f : Mediator (Fin 3) (fun _ => Unit) S}
    (hf : (Game.ofPayoffGame G₀).IsInterimKResilientCE 2 f) (k j : Fin 3)
    (act : (∀ m : ({k, j} : Finset (Fin 3)), S m.val) → ∀ m : ({k, j} : Finset (Fin 3)), S m.val) :
    ∑ s : ∀ m, S m, (f (fun _ => some ()) s).toReal *
        G₀.payoff k (patchCoalition ({k, j} : Finset (Fin 3)) (act fun m => s m.val) s) ≤
      ∑ s : ∀ m, S m, (f (fun _ => some ()) s).toReal * G₀.payoff k s := by
  let C : Finset (Fin 3) := {k, j}
  let dev : InterimCoalitionDev (fun _ => Unit) S C :=
    { report := fun _ _ => some ()
      play := fun _ sC => PMF.pure (act sC) }
  have hle := hf C Finset.card_le_two dev k (Finset.mem_insert_self _ _)
  rw [Game.ofPayoffGame_expectedPayoff, Game.ofPayoffGame_expectedPayoff,
    Mediator.sum_interimDeviateKernel_mul, Mediator.honestKernel] at hle
  have hrep : patchCoalition C (dev.report fun _ => ()) (fun _ => some ()) = fun _ => some () := by
    funext m; by_cases hm : m ∈ C <;> simp [patchCoalition, dev, hm]
  rw [hrep] at hle
  refine le_trans ?_ hle
  refine Finset.sum_le_sum fun s _ => ?_
  rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _)]

/-- **Non-existence of `2`-resilient interim CE in `parityAntiCoordGame`** ([DodisRabin2007],
Section 8.4.1, p. 192): no mediator `f` is a `2`-resilient interim correlated equilibrium of
`parityAntiCoordGame`. -/
theorem not_exists_isInterim2ResilientCE_parityAntiCoordGame :
    ¬ ∃ f : Mediator (Fin 3) (fun _ => Unit) (fun _ => Bool),
        (Game.ofPayoffGame parityAntiCoordGame).IsInterimKResilientCE 2 f := by
  rintro ⟨f, hf⟩
  let σ : PMF (Fin 3 → Bool) := f fun _ => some ()
  have hstep1 (i : Fin 3) :
      ∑ s : Fin 3 → Bool, (σ s).toReal * (1 + if s (i + 2) = true then (1 : ℝ) else 0) ≤
        ∑ s : Fin 3 → Bool, (σ s).toReal * parityAntiCoordGame.payoff i s := by
    refine le_trans ?_ (isInterim2ResilientCE_pair_pure_le hf i (i + 1)
      fun _ j => if j.val = i then false else true)
    refine Finset.sum_le_sum fun s _ => ?_
    have hval : parityAntiCoordGame.payoff i
        (patchCoalition ({i, i + 1} : Finset (Fin 3))
          (fun j : ({i, i + 1} : Finset (Fin 3)) => if j.val = i then false else true) s) =
        1 + if s (i + 2) = true then (1 : ℝ) else 0 := by
      rw [parityAntiCoordGame_eq_natCast]
      fin_cases i
      · simp only [Fin.zero_eta, zero_add, patchCoalition, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte, or_true, true_or, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (s 2) with h2 | h2 <;> norm_num [h2, parityPayoffNat]
      · simp only [Fin.mk_one, Fin.reduceAdd, patchCoalition, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte, or_true, true_or, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;> norm_num [h0, parityPayoffNat]
      · simp only [Fin.reduceFinMk, Fin.reduceAdd, patchCoalition, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte, or_true, true_or, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (s 1) with h1 | h1 <;> norm_num [h1, parityPayoffNat]
    rw [hval]
  have hsum1 :
      ∑ s : Fin 3 → Bool, (σ s).toReal *
        ((∑ i : Fin 3, (1 + if s (i + 2) = true then (1 : ℝ) else 0)) -
          ∑ i : Fin 3, parityAntiCoordGame.payoff i s) ≤ 0 :=
    sum_sub_three_le_zero (fun s => (σ s).toReal)
      (fun i s => 1 + if s (i + 2) = true then (1 : ℝ) else 0)
      (fun i s => parityAntiCoordGame.payoff i s) hstep1
  have hdiff_nonneg (s : Fin 3 → Bool) :
      0 ≤ (∑ i : Fin 3, (1 + if s (i + 2) = true then (1 : ℝ) else 0)) -
        ∑ i : Fin 3, parityAntiCoordGame.payoff i s := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp_rw [parityAntiCoordGame_eq_natCast]
    have h02 : ((0 : Fin 3) + 2) = 2 := rfl
    have h12 : ((1 : Fin 3) + 2) = 0 := rfl
    have h22 : ((2 : Fin 3) + 2) = 1 := rfl
    rw [h02, h12, h22]
    linarith [parityPayoffNat_sum_le_rhs_real (s 0) (s 1) (s 2)]
  have hodd_zero (s : Fin 3 → Bool) (hodd : (s 0 ^^ s 1 ^^ s 2) = true) :
      (σ s).toReal = 0 := by
    have hstrict :
        2 ≤ (∑ i : Fin 3, (1 + if s (i + 2) = true then (1 : ℝ) else 0)) -
          ∑ i : Fin 3, parityAntiCoordGame.payoff i s := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp_rw [parityAntiCoordGame_eq_natCast]
      have h02 : ((0 : Fin 3) + 2) = 2 := rfl
      have h12 : ((1 : Fin 3) + 2) = 0 := rfl
      have h22 : ((2 : Fin 3) + 2) = 1 := rfl
      rw [h02, h12, h22]
      linarith [parityPayoffNat_sum_add_two_le_rhs_real (s 0) (s 1) (s 2) hodd]
    have hterm_le :
        (σ s).toReal *
            ((∑ i : Fin 3, (1 + if s (i + 2) = true then (1 : ℝ) else 0)) -
              ∑ i : Fin 3, parityAntiCoordGame.payoff i s) ≤ 0 :=
      le_trans
        (Finset.single_le_sum (fun s' _ => mul_nonneg ENNReal.toReal_nonneg (hdiff_nonneg s'))
          (Finset.mem_univ s))
        hsum1
    nlinarith [ENNReal.toReal_nonneg (a := σ s)]
  have hstep2 (i : Fin 3) :
      2 ≤ ∑ s : Fin 3 → Bool, (σ s).toReal * parityAntiCoordGame.payoff i s := by
    have hle := isInterim2ResilientCE_pair_pure_le hf i (i + 2)
      fun sC j => if j.val = i then
        !(sC ⟨i, Finset.mem_insert_self _ _⟩ ^^
          sC ⟨i + 2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      else true
    have h2eq :
        ∑ s : Fin 3 → Bool, (σ s).toReal *
            parityAntiCoordGame.payoff i
              (patchCoalition ({i, i + 2} : Finset (Fin 3))
                (fun j : ({i, i + 2} : Finset (Fin 3)) =>
                  if j.val = i then !(s i ^^ s (i + 2)) else true) s) = 2 := by
      have hterm (s : Fin 3 → Bool) :
          (σ s).toReal *
              parityAntiCoordGame.payoff i
                (patchCoalition ({i, i + 2} : Finset (Fin 3))
                  (fun j : ({i, i + 2} : Finset (Fin 3)) =>
                    if j.val = i then !(s i ^^ s (i + 2)) else true) s) =
            (σ s).toReal * 2 := by
        by_cases hodd : (s 0 ^^ s 1 ^^ s 2) = true
        · simp [hodd_zero s hodd]
        · have heven : (s 0 ^^ s 1 ^^ s 2) = false := by cases h : (s 0 ^^ s 1 ^^ s 2) <;> simp_all
          congr 1
          rw [parityAntiCoordGame_eq_natCast]
          have hgoal_nat := parityPayoffNat_interim_eq_two i (s 0) (s 1) (s 2) heven
          fin_cases i
          · simp only [Fin.zero_eta, zero_add, patchCoalition, Finset.mem_insert,
              Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte, or_true, true_or,
              ↓reduceIte] at hgoal_nat ⊢
            rw [hgoal_nat]; norm_num
          · simp only [Fin.mk_one, Fin.reduceAdd, patchCoalition, Finset.mem_insert,
              Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte, or_true, true_or,
              ↓reduceIte] at hgoal_nat ⊢
            rw [hgoal_nat]; norm_num
          · simp only [Fin.reduceFinMk, Fin.reduceAdd, patchCoalition, Finset.mem_insert,
              Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte, or_true, true_or,
              ↓reduceIte] at hgoal_nat ⊢
            rw [hgoal_nat]; norm_num
      simp_rw [hterm]
      rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    linarith
  have hsum_le_five :
      ∑ i : Fin 3, ∑ s : Fin 3 → Bool, (σ s).toReal * parityAntiCoordGame.payoff i s ≤ 5 := by
    rw [Finset.sum_comm]
    have hpt (s : Fin 3 → Bool) : ∑ i : Fin 3, parityAntiCoordGame.payoff i s ≤ 5 := by
      rw [Fin.sum_univ_three]
      simp_rw [parityAntiCoordGame_eq_natCast]
      have h := parityPayoffNat_sum_le_five (s 0) (s 1) (s 2)
      exact_mod_cast h
    calc
      ∑ s : Fin 3 → Bool, ∑ i : Fin 3, (σ s).toReal * parityAntiCoordGame.payoff i s
        = ∑ s : Fin 3 → Bool, (σ s).toReal * ∑ i : Fin 3, parityAntiCoordGame.payoff i s := by
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ ≤ 5 := PMF.sum_mul_le σ _ 5 hpt
  have h0 := hstep2 0
  have h1 := hstep2 1
  have h2 := hstep2 2
  rw [Fin.sum_univ_three] at hsum_le_five
  linarith

/-- **3-player safe parity-anticoordination game** (`Option Bool` actions) witnessing that a
`2`-resilient ex-ante CE can strictly Pareto-dominate every `2`-resilient interim CE in a game
where `2`-resilient interim CEs exist ([DodisRabin2007], Section 8.4.1, p. 192): if every player
chooses `some b_j`, payoffs match `parityAntiCoordGame`; if any player opts out with `none`,
every player receives `0`. -/
@[expose] def safeParityAntiCoordGame : PayoffGame (Fin 3) (fun _ => Option Bool) where
  payoff i a :=
    match a 0, a 1, a 2 with
    | some b₀, some b₁, some b₂ =>
        parityAntiCoordGame.payoff i fun j =>
          match j with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁ | ⟨2, _⟩ => b₂
    | _, _, _ => 0

/-- All-`none` is a `2`-resilient interim correlated equilibrium of `safeParityAntiCoordGame`
(with payoff `0` for every player). -/
theorem none_isInterim2ResilientCE_safeParityAntiCoordGame :
    (Game.ofPayoffGame safeParityAntiCoordGame).IsInterimKResilientCE 2
      (Mediator.ofDist (PMF.pure fun _ => none)) := by
  intro C hC dev i hi
  have hex : ∃ j₀ : Fin 3, j₀ ∉ C := by
    have hlt : C.card < (Finset.univ : Finset (Fin 3)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨j₀, hj₀⟩
  obtain ⟨j₀, hj₀⟩ := hex
  rw [Game.ofPayoffGame_expectedPayoff, Mediator.sum_interimDeviateKernel_mul,
    Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel]
  simp only [Mediator.ofDist]
  rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), PMF.sum_pure_toReal_mul (Finset.mem_univ _)]
  have hzero (aC : ∀ j : C, Option Bool) :
      safeParityAntiCoordGame.payoff i (patchCoalition C aC fun _ => none) = 0 := by
    have hj₀_eq : patchCoalition C aC (fun _ => none) j₀ = none :=
      patchCoalition_notMem aC (fun _ => none) hj₀
    fin_cases j₀
    · have h0 : patchCoalition C aC (fun _ => none) 0 = none := hj₀_eq
      simp [safeParityAntiCoordGame, h0]
    · have h1 : patchCoalition C aC (fun _ => none) 1 = none := hj₀_eq
      simp [safeParityAntiCoordGame, h1]
    · have h2 : patchCoalition C aC (fun _ => none) 2 = none := hj₀_eq
      simp [safeParityAntiCoordGame, h2]
  simp_rw [hzero, mul_zero, Finset.sum_const_zero]
  simp [safeParityAntiCoordGame]

/-- Every `2`-resilient interim correlated equilibrium of `safeParityAntiCoordGame` gives expected
payoff `0` to every player. -/
theorem expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityAntiCoordGame
    {f : Mediator (Fin 3) (fun _ => Unit) (fun _ => Option Bool)}
    (hf : (Game.ofPayoffGame safeParityAntiCoordGame).IsInterimKResilientCE 2 f) (i : Fin 3) :
    (Game.ofPayoffGame safeParityAntiCoordGame).expectedPayoff f.honestKernel i = 0 := by
  let σ : PMF (Fin 3 → Option Bool) := f fun _ => some ()
  have hhonest (k : Fin 3) :
      (Game.ofPayoffGame safeParityAntiCoordGame).expectedPayoff f.honestKernel k =
        ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff k s := by
    rw [Game.ofPayoffGame_expectedPayoff, Mediator.honestKernel]
  have hpay_nonneg (k : Fin 3) (s : Fin 3 → Option Bool) :
      0 ≤ safeParityAntiCoordGame.payoff k s := by
    cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
      simp only [safeParityAntiCoordGame, parityAntiCoordGame, h0, h1, h2] <;>
      positivity
  let embed (b : Fin 3 → Bool) : Fin 3 → Option Bool := fun j => some (b j)
  let rhs (k : Fin 3) (s : Fin 3 → Option Bool) : ℝ :=
    match s 0, s 1, s 2 with
    | some b₀, some b₁, some b₂ =>
        let b : Fin 3 → Bool := fun j =>
          match j with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁ | ⟨2, _⟩ => b₂
        1 + if b (k + 2) = true then (1 : ℝ) else 0
    | _, _, _ => 0
  have hstep1 (k : Fin 3) :
      ∑ s : Fin 3 → Option Bool, (σ s).toReal * rhs k s ≤
        ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff k s := by
    refine le_trans ?_ (isInterim2ResilientCE_pair_pure_le hf k (k + 1)
      fun sC j =>
        if (sC ⟨k, Finset.mem_insert_self _ _⟩).isSome &&
            (sC ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).isSome then
          some (if j.val = k then false else true)
        else none)
    refine Finset.sum_le_sum fun s _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    cases h0 : s 0 with
    | none =>
      fin_cases k <;> simp [rhs, safeParityAntiCoordGame, patchCoalition, h0]
    | some b₀ =>
      cases h1 : s 1 with
      | none =>
        fin_cases k <;> simp [rhs, safeParityAntiCoordGame, patchCoalition, h0, h1]
      | some b₁ =>
        cases h2 : s 2 with
        | none =>
          fin_cases k <;> simp [rhs, safeParityAntiCoordGame, patchCoalition, h0, h1, h2]
        | some b₂ =>
          fin_cases k
          · simp only [Fin.zero_eta, zero_add, rhs, safeParityAntiCoordGame, patchCoalition,
              Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte,
              or_true, true_or, ↓reduceIte, h0, h1, h2, Option.isSome_some, Bool.and_self,
              parityAntiCoordGame_eq_natCast]
            cases b₂ <;> norm_num [parityPayoffNat]
          · simp only [Fin.mk_one, Fin.reduceAdd, rhs, safeParityAntiCoordGame, patchCoalition,
              Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte,
              or_true, true_or, ↓reduceIte, h0, h1, h2, Option.isSome_some, Bool.and_self,
              parityAntiCoordGame_eq_natCast]
            cases b₀ <;> norm_num [parityPayoffNat]
          · simp only [Fin.reduceFinMk, Fin.reduceAdd, rhs, safeParityAntiCoordGame, patchCoalition,
              Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte,
              or_true, true_or, ↓reduceIte, h0, h1, h2, Option.isSome_some, Bool.and_self,
              parityAntiCoordGame_eq_natCast]
            cases b₁ <;> norm_num [parityPayoffNat]
  have hodd_zero (b : Fin 3 → Bool) (hodd : (b 0 ^^ b 1 ^^ b 2) = true) :
      (σ (embed b)).toReal = 0 := by
    have hdiff_nn (s : Fin 3 → Option Bool) :
        0 ≤ (∑ k : Fin 3, rhs k s) - ∑ k : Fin 3, safeParityAntiCoordGame.payoff k s := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      cases h0 : s 0 with
      | none => simp [rhs, safeParityAntiCoordGame, h0]
      | some b₀ =>
        cases h1 : s 1 with
        | none => simp [rhs, safeParityAntiCoordGame, h0, h1]
        | some b₁ =>
          cases h2 : s 2 with
          | none => simp [rhs, safeParityAntiCoordGame, h0, h1, h2]
          | some b₂ =>
            have h02 : ((0 : Fin 3) + 2) = 2 := rfl
            have h12 : ((1 : Fin 3) + 2) = 0 := rfl
            have h22 : ((2 : Fin 3) + 2) = 1 := rfl
            simp only [rhs, safeParityAntiCoordGame, h0, h1, h2, h02, h12, h22,
              parityAntiCoordGame_eq_natCast]
            linarith [parityPayoffNat_sum_le_rhs_real b₀ b₁ b₂]
    have hsum1 :
        ∑ s : Fin 3 → Option Bool, (σ s).toReal *
          ((∑ k : Fin 3, rhs k s) - ∑ k : Fin 3, safeParityAntiCoordGame.payoff k s) ≤ 0 :=
      sum_sub_three_le_zero (fun s => (σ s).toReal) rhs
        (fun k s => safeParityAntiCoordGame.payoff k s) hstep1
    have hstrict :
        2 ≤ (∑ k : Fin 3, rhs k (embed b)) -
          ∑ k : Fin 3, safeParityAntiCoordGame.payoff k (embed b) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h02 : ((0 : Fin 3) + 2) = 2 := rfl
      have h12 : ((1 : Fin 3) + 2) = 0 := rfl
      have h22 : ((2 : Fin 3) + 2) = 1 := rfl
      simp only [rhs, embed, safeParityAntiCoordGame, h02, h12, h22,
        parityAntiCoordGame_eq_natCast]
      linarith [parityPayoffNat_sum_add_two_le_rhs_real (b 0) (b 1) (b 2) hodd]
    have hterm_le :
        (σ (embed b)).toReal *
            ((∑ k : Fin 3, rhs k (embed b)) -
              ∑ k : Fin 3, safeParityAntiCoordGame.payoff k (embed b)) ≤ 0 :=
      le_trans
        (Finset.single_le_sum (fun s' _ => mul_nonneg ENNReal.toReal_nonneg (hdiff_nn s'))
          (Finset.mem_univ (embed b)))
        hsum1
    nlinarith [ENNReal.toReal_nonneg (a := σ (embed b))]
  let isAllSome (s : Fin 3 → Option Bool) : Prop :=
    (s 0).isSome ∧ (s 1).isSome ∧ (s 2).isSome
  classical
  have hstep2 (k : Fin 3) :
      2 * (∑ s : Fin 3 → Option Bool, if isAllSome s then (σ s).toReal else 0) ≤
        ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff k s := by
    refine le_trans ?_ (isInterim2ResilientCE_pair_pure_le hf k (k + 2)
      fun sC j =>
        match sC ⟨k, Finset.mem_insert_self _ _⟩,
            sC ⟨k + 2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ with
        | some b₁, some b₂ => some (if j.val = k then !(b₁ ^^ b₂) else true)
        | _, _ => none)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    dsimp only [isAllSome]
    rcases h0 : s 0 with _ | b₀
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (hpay_nonneg k _)
    · rcases h1 : s 1 with _ | b₁
      · simp only [Option.isSome_none, Bool.false_eq_true, false_and, and_false, ↓reduceIte,
          mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (hpay_nonneg k _)
      · rcases h2 : s 2 with _ | b₂
        · simp only [Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte, mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (hpay_nonneg k _)
        · have hs_eq : s = embed (fun j =>
              match j with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁ | ⟨2, _⟩ => b₂) := by
            funext j; fin_cases j <;> simp [embed, h0, h1, h2]
          by_cases hodd : (b₀ ^^ b₁ ^^ b₂) = true
          · have hzero : (σ s).toReal = 0 := by rw [hs_eq]; exact hodd_zero _ hodd
            simp only [Option.isSome_some, and_self, ↓reduceIte, hzero, mul_zero]
            exact mul_nonneg ENNReal.toReal_nonneg (hpay_nonneg k _)
          · have heven : (b₀ ^^ b₁ ^^ b₂) = false := by cases h : (b₀ ^^ b₁ ^^ b₂) <;> simp_all
            have hgoal_nat := parityPayoffNat_interim_eq_two k b₀ b₁ b₂ heven
            have hpay : safeParityAntiCoordGame.payoff k
                (patchCoalition ({k, k + 2} : Finset (Fin 3))
                  (fun j : ({k, k + 2} : Finset (Fin 3)) =>
                    match s k, s (k + 2) with
                    | some x, some y => some (if j.val = k then !(x ^^ y) else true)
                    | _, _ => none) s) = 2 := by
              fin_cases k
              · simp only [Fin.zero_eta, zero_add, safeParityAntiCoordGame, patchCoalition,
                  Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte,
                  or_true, true_or, ↓reduceIte, h0, h1, h2, parityAntiCoordGame_eq_natCast]
                simpa using congrArg (Nat.cast (R := ℝ)) hgoal_nat
              · simp only [Fin.mk_one, Fin.reduceAdd, safeParityAntiCoordGame, patchCoalition,
                  Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte,
                  or_true, true_or, ↓reduceIte, h0, h1, h2, parityAntiCoordGame_eq_natCast]
                simpa using congrArg (Nat.cast (R := ℝ)) hgoal_nat
              · simp only [Fin.reduceFinMk, Fin.reduceAdd, safeParityAntiCoordGame, patchCoalition,
                  Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, ↓reduceDIte,
                  or_true, true_or, ↓reduceIte, h0, h1, h2, parityAntiCoordGame_eq_natCast]
                simpa using congrArg (Nat.cast (R := ℝ)) hgoal_nat
            simp only [Option.isSome_some, and_self, ↓reduceIte]
            rw [hpay]; ring_nf; exact le_rfl
  have hsum_le :
      ∑ k : Fin 3, ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff k s ≤
        5 * (∑ s : Fin 3 → Option Bool, if isAllSome s then (σ s).toReal else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum]
    dsimp only [isAllSome]
    rcases h0 : s 0 with _ | b₀
    · simp [h0, safeParityAntiCoordGame]
    · rcases h1 : s 1 with _ | b₁
      · simp [h1, safeParityAntiCoordGame]
      · rcases h2 : s 2 with _ | b₂
        · simp [h2, safeParityAntiCoordGame]
        · simp only [Option.isSome_some, and_self, ↓reduceIte]
          have hpt : ∑ k : Fin 3, safeParityAntiCoordGame.payoff k s ≤ 5 := by
            rw [Fin.sum_univ_three]
            simp only [safeParityAntiCoordGame, h0, h1, h2, parityAntiCoordGame_eq_natCast]
            have h := parityPayoffNat_sum_le_five b₀ b₁ b₂
            exact_mod_cast h
          nlinarith [ENNReal.toReal_nonneg (a := σ s)]
  have h0 := hstep2 0
  have h1 := hstep2 1
  have h2 := hstep2 2
  have hsum_le' := hsum_le
  rw [Fin.sum_univ_three] at hsum_le'
  have hall_nonneg : 0 ≤ ∑ s : Fin 3 → Option Bool, if isAllSome s then (σ s).toReal else 0 :=
    Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  have hall_zero : (∑ s : Fin 3 → Option Bool, if isAllSome s then (σ s).toReal else 0) = 0 := by
    linarith
  have hle_zero :
      ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff i s ≤ 0 := by
    calc
      ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff i s
        ≤ ∑ k : Fin 3, ∑ s : Fin 3 → Option Bool,
            (σ s).toReal * safeParityAntiCoordGame.payoff k s :=
          Finset.single_le_sum
            (f := fun k => ∑ s : Fin 3 → Option Bool,
              (σ s).toReal * safeParityAntiCoordGame.payoff k s)
            (fun k _ =>
              Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (hpay_nonneg k s))
            (Finset.mem_univ i)
      _ ≤ 5 * (∑ s : Fin 3 → Option Bool, if isAllSome s then (σ s).toReal else 0) := hsum_le
      _ = 0 := by rw [hall_zero, mul_zero]
  have hge_zero :
      0 ≤ ∑ s : Fin 3 → Option Bool, (σ s).toReal * safeParityAntiCoordGame.payoff i s :=
    Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (hpay_nonneg i s)
  rw [hhonest]
  linarith

/-- In `safeParityAntiCoordGame`, lifting `evenParityUniform` via `Option.some` gives a
`2`-resilient ex-ante correlated equilibrium whose payoff `3 / 2` strictly Pareto-dominates every
`2`-resilient interim correlated equilibrium (all of which yield `0`). -/
theorem evenParityUniformSome_isExAnte2ResilientCE_safeParityAntiCoordGame :
    (Game.ofPayoffGame safeParityAntiCoordGame).IsExAnteKResilientCE 2
      (Mediator.ofDist (evenParityUniform.map fun a j => some (a j))) ∧
    ∀ i : Fin 3,
      (Game.ofPayoffGame safeParityAntiCoordGame).expectedPayoff
        (Mediator.ofDist (evenParityUniform.map fun a j => some (a j))).honestKernel i = 3 / 2 := by
  have hhonest (i : Fin 3) :
      (Game.ofPayoffGame safeParityAntiCoordGame).expectedPayoff
          (Mediator.ofDist (evenParityUniform.map fun a j => some (a j))).honestKernel i =
        3 / 2 := by
    rw [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel, PMF.sum_map_mul]
    have heq (a : Fin 3 → Bool) :
        safeParityAntiCoordGame.payoff i (fun j => some (a j)) =
          parityAntiCoordGame.payoff i a := by
      simp only [safeParityAntiCoordGame]
      congr 1
      funext j; fin_cases j <;> rfl
    simp_rw [heq]
    simpa [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel] using
      expectedPayoff_evenParityUniform_parityAntiCoordGame i
  refine ⟨fun C hC dev i hi => ?_, hhonest⟩
  let projDev : ExAnteCoalitionDev (fun _ => Unit) (fun _ => Bool) C :=
    { report := fun _ _ => some ()
      switch := fun tC j b => (dev.switch tC j (some b)).map fun o => o.getD false }
  have hproj := evenParityUniform_isExAnte2ResilientCE C hC projDev i hi
  rw [expectedPayoff_evenParityUniform_parityAntiCoordGame i] at hproj
  rw [hhonest i]
  refine le_trans ?_ hproj
  rw [Game.ofPayoffGame_expectedPayoff, Game.ofPayoffGame_expectedPayoff,
    Mediator.exAnteDeviateKernel, Mediator.exAnteDeviateKernel,
    Mediator.sum_interimDeviateKernel_mul, Mediator.sum_interimDeviateKernel_mul]
  simp only [Mediator.ofDist, ExAnteCoalitionDev.toInterim]
  rw [PMF.sum_map_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hpi_map :
      PMF.pi (fun j : C => projDev.switch (fun _ => ()) j (a j.val)) =
        (PMF.pi (fun j : C => dev.switch (fun _ => ()) j (some (a j.val)))).map
          (fun aC j => (aC j).getD false) :=
    PMF.pi_map (fun j : C => dev.switch (fun _ => ()) j (some (a j.val)))
      (fun _ o => o.getD false)
  rw [hpi_map, PMF.sum_map_mul]
  refine Finset.sum_le_sum fun aC _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hnn : 0 ≤ parityAntiCoordGame.payoff i
      (patchCoalition C (fun j => (aC j).getD false) a) := by
    simp only [parityAntiCoordGame]; positivity
  have hcoord (m : Fin 3) : (patchCoalition C aC fun j => some (a j)) m = none ∨
      (patchCoalition C aC fun j => some (a j)) m =
        some ((patchCoalition C (fun j => (aC j).getD false) a) m) := by
    by_cases hm : m ∈ C
    · cases h : aC ⟨m, hm⟩ <;> simp [patchCoalition, hm, h]
    · right; simp [patchCoalition, hm]
  rcases hcoord 0 with h0 | h0 <;> rcases hcoord 1 with h1 | h1 <;> rcases hcoord 2 with h2 | h2
  all_goals try (simpa only [safeParityAntiCoordGame, h0, h1, h2] using hnn)
  simp only [safeParityAntiCoordGame, h0, h1, h2]
  exact le_of_eq (congrArg (parityAntiCoordGame.payoff i) (by funext j; fin_cases j <;> rfl))

end Separation

end Cslib.GameTheory.Bayesian
