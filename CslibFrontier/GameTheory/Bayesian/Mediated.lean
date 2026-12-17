/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bayesian.Basic
public import CslibFrontier.GameTheory.Strategic.Correlated
public import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Mediated games and `k`-resilient correlated equilibria

This module formalizes mediated Bayesian games ([DodisRabin2007], Section 8.2, pp. 187–189) and
the **strict-all-gain** variant of interim versus ex-ante `k`-resilient correlated equilibria
(distinguished in [DodisRabin2007], Section 8.4.1, footnote 3, p. 192 from the stronger per-member
quantifier `∀ i ∈ C, dev i ≤ honest i` of [AbrahamDolevGonenHalpern2006], Definition 1 and
[DodisRabin2007], Section 8.4.1):

* **Mediated games** ([DodisRabin2007], Section 8.2, p. 188): a mediator
  `f : Mediator ι T S := (∀ i, Option (T i)) → PMF (∀ i, S i)` receives reported types in
  `Option (T i)` (`none` represents the invalid/refusal symbol `⊥`) and samples a correlated
  action recommendation profile `s : ∀ i, S i`.
* **Correlated interim vs. ex-ante coalition deviations with pre-mediation shared randomness**
  (motivated by [DodisRabin2007], Section 8.4.1, p. 192; compare [AbrahamDolevGonenHalpern2006]):
  - In an **interim** coalition deviation (`InterimCoalitionDev`), a coalition `C` pools its true
    types `t|_C` and uses arbitrary pre-mediation shared randomness to sample a joint pure interim
    strategy `PureInterimDev` (joint reports `report` to the mediator and a joint action rule
    `play` observing the full vector of recommendations `s|_C`). Behavioral post-mediation
    deviations embed via `InterimCoalitionDev.ofBehavioral`.
  - In an **ex-ante** coalition deviation (`ExAnteCoalitionDev`), coalition `C` pools its true
    types `t|_C` *before* contacting the mediator and uses arbitrary pre-mediation shared
    randomness to sample joint reports and correlated per-member local switching functions
    `PureExAnteDev` (without sharing recommendations across coalition members). Independent local
    switching kernels embed via `ExAnteCoalitionDev.ofLocal`, and every ex-ante deviation embeds
    into an interim deviation via `ExAnteCoalitionDev.toInterim`.
  - Both deviation classes are closed under arbitrary discrete pre-type (`t|_C`-independent) shared
    randomness (`InterimCoalitionDev.bind`, `ExAnteCoalitionDev.bind`), while `dist` itself accepts
    `t|_C`-dependent pre-mediation shared randomness.
* **Strict-all-gain `k`-resilient correlated equilibria**:
  - `Game.IsInterimKResilientCE` and `Game.IsExAnteKResilientCE` formalize **strict-all-gain
    `k`-resilience**: no nonempty coalition `C` of size at most `k` has a deviation under which
    *every* member `i ∈ C` strictly gains (`¬ ∀ i ∈ C, honest i < dev i`). [DodisRabin2007],
    Section 8.4.1, footnote 3 (p. 192) explicitly distinguishes this variant from the per-member
    quantifier (`∀ i ∈ C, dev i ≤ honest i`) used in [AbrahamDolevGonenHalpern2006], Definition 1
    and [DodisRabin2007], Section 8.4.1; mathematically, strict-all-gain is strictly weaker for
    `k ≥ 2`.
  - Every interim `k`-resilient CE is an ex-ante `k`-resilient CE
    (`IsInterimKResilientCE.toExAnte`), and both notions coincide with
    `CostGame.IsCorrelatedEquilibrium` at `k = 1` on complete-information games
    (`ofPayoffGame_isInterimKResilientCE_one_iff`, `ofPayoffGame_isExAnteKResilientCE_one_iff`).
* **Library-original strict-all-gain `2`-resilient ex-ante vs. interim CE separations**
  (motivated by the ex-ante vs. interim discussion in [DodisRabin2007], Section 8.4.1, p. 192,
  which uses the stronger per-member quantifier; the per-member separation remains open under
  #7789):
  - In the library-original 3-player parity-election game `parityElectionGame` (actions
    `ParityElectionAction`: either `coop b` cooperating with bit `b`, or `elect w b` voting to
    award `3` to `w` while guessing the outsider's bit `b`), the uniform even-parity cooperation
    distribution `evenParityUniformCoop` is a strict-all-gain `2`-resilient ex-ante CE
    (`evenParityUniformCoop_isExAnte2ResilientCE`) with payoff `1` for every player
    (`expectedPayoff_evenParityUniformCoop_parityElectionGame`), whereas **no** mediator is a
    strict-all-gain `2`-resilient interim CE
    (`not_exists_isInterim2ResilientCE_parityElectionGame`).
  - Adding an opt-out action (`safeParityElectionGame`, actions `Option ParityElectionAction`)
    yields a library-original 3-player game in which strict-all-gain `2`-resilient interim CEs
    exist (all-`none` is one, `none_isInterim2ResilientCE_safeParityElectionGame`), every
    strict-all-gain `2`-resilient interim CE pays `0` to every player
    (`expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityElectionGame`), and lifting
    `evenParityUniformCoop` yields a strict-all-gain `2`-resilient ex-ante CE paying `1 > 0` to
    every player (`evenParityUniformSomeCoop_isExAnte2ResilientCE_safeParityElectionGame`).

## Main definitions

* `Cslib.GameTheory.Bayesian.Mediator`, `Mediator.honestKernel`, `Mediator.ofDist`:
  type-dependent mediators accepting `Option (T i)` (`T_i ∪ {⊥}`) reports.
* `Cslib.GameTheory.Bayesian.PureInterimDev`, `Cslib.GameTheory.Bayesian.InterimCoalitionDev`,
  `Mediator.pureInterimKernel`, `Mediator.interimDeviateKernel`,
  `Cslib.GameTheory.Bayesian.Game.IsInterimKResilientCE`: strict-all-gain interim `k`-resilient
  correlated equilibria with pre-mediation shared randomness.
* `Cslib.GameTheory.Bayesian.PureExAnteDev`, `Cslib.GameTheory.Bayesian.ExAnteCoalitionDev`,
  `ExAnteCoalitionDev.toInterim`, `Mediator.pureExAnteKernel`, `Mediator.exAnteDeviateKernel`,
  `Cslib.GameTheory.Bayesian.Game.IsExAnteKResilientCE`: strict-all-gain ex-ante `k`-resilient
  correlated equilibria with pre-mediation shared randomness.
* `Cslib.GameTheory.Bayesian.ParityElectionAction`, `parityElectionGame`, `evenParityUniform`,
  `evenParityUniformCoop`, `safeParityElectionGame`: library-original 3-player finite witness games
  separating strict-all-gain `2`-resilient ex-ante and interim correlated equilibria.

## Main results

* `Cslib.GameTheory.Bayesian.Game.IsInterimKResilientCE.toExAnte`: every strict-all-gain interim
  `k`-resilient CE is a strict-all-gain ex-ante `k`-resilient CE.
* `Cslib.GameTheory.Bayesian.Game.IsInterimKResilientCE.not_forall_lt_randomized`,
  `Cslib.GameTheory.Bayesian.Game.IsExAnteKResilientCE.not_forall_lt_randomized`: closure of
  strict-all-gain interim and ex-ante `k`-resilient CEs under arbitrary discrete pre-type
  (`t|_C`-independent) shared randomness.
* `Cslib.GameTheory.Bayesian.Game.ofPayoffGame_isInterimKResilientCE_one_iff`,
  `Cslib.GameTheory.Bayesian.Game.ofPayoffGame_isExAnteKResilientCE_one_iff`: exact equivalence
  with `CostGame.IsCorrelatedEquilibrium` on complete-information games at `k = 1`.
* `Cslib.GameTheory.Bayesian.expectedPayoff_evenParityUniformCoop_parityElectionGame`,
  `Cslib.GameTheory.Bayesian.evenParityUniformCoop_isExAnte2ResilientCE`,
  `Cslib.GameTheory.Bayesian.not_exists_isInterim2ResilientCE_parityElectionGame`: library-original
  existence of a strict-all-gain `2`-resilient ex-ante CE paying `1` to every player in a game with
  no strict-all-gain `2`-resilient interim CE.
* `Cslib.GameTheory.Bayesian.none_isInterim2ResilientCE_safeParityElectionGame`,
  `expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityElectionGame`,
  `evenParityUniformSomeCoop_isExAnte2ResilientCE_safeParityElectionGame`:
  library-original strict Pareto payoff dominance of a strict-all-gain `2`-resilient ex-ante CE
  over every strict-all-gain `2`-resilient interim CE.

## References

* [I. Abraham, D. Dolev, R. Gonen, J. Y. Halpern,
  *Distributed Computing Meets Game Theory*][AbrahamDolevGonenHalpern2006], Definition 1
  (motivation/comparison; uses the stronger per-member `k`-resilience quantifier)
* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.2
  (pp. 187–189) and Section 8.4.1, p. 192 & footnote 3 (motivation/comparison; uses the stronger
  per-member quantifier and distinguishes strict-all-gain in footnote 3)
-/

public section

namespace Cslib.GameTheory.Bayesian

open Cslib.GameTheory Cslib.Probability Cslib.Probability.PMF
open Finset Function

/-! ### Mediators and coalition deviations (§8.2; cf. §8.4.1) -/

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

/-- A deterministic (pure) **interim coalition strategy** for coalition `C` at a fixed pooled type
profile: a joint report vector `report` sent to the mediator and a joint action rule `play`
mapping the coalition's pooled recommendations `s|_C` to actions. -/
@[ext]
structure PureInterimDev {ι : Type*} (T S : ι → Type*) (C : Finset ι) where
  /-- Joint report vector submitted by `C` to the mediator. -/
  report : ∀ j : C, Option (T j.val)
  /-- Joint action rule played by `C` given pooled recommendations `sC`. -/
  play : (∀ j : C, S j.val) → ∀ j : C, S j.val

/-- A deterministic (pure) **ex-ante coalition strategy** for coalition `C` at a fixed pooled type
profile: a joint report vector `report` sent to the mediator and per-member local switching
functions `switch j : S j.val → S j.val` that do not share recommendations across members of `C`.
-/
@[ext]
structure PureExAnteDev {ι : Type*} (T S : ι → Type*) (C : Finset ι) where
  /-- Joint report vector submitted by `C` to the mediator. -/
  report : ∀ j : C, Option (T j.val)
  /-- Local switching function for each member `j ∈ C`, depending only on `j`'s own
  recommendation. -/
  switch : ∀ j : C, S j.val → S j.val

/-- Every pure ex-ante coalition strategy embeds as a pure interim coalition strategy whose
post-mediation action choice applies each member's local switching function independently. -/
@[expose] def PureExAnteDev.toInterim {ι : Type*} {T S : ι → Type*} {C : Finset ι}
    (d : PureExAnteDev T S C) : PureInterimDev T S C where
  report := d.report
  play sC j := d.switch j (sC j)

/-- An **interim coalition deviation** by coalition `C` in a mediated game (motivated by
[DodisRabin2007], Section 8.4.1, p. 192; compare [AbrahamDolevGonenHalpern2006]): coalition `C`
pools its true types `t|_C`, uses arbitrary pre-mediation shared randomness to sample a joint pure
interim strategy `PureInterimDev T S C`, submits its joint reports to the mediator, observes the
full vector of recommendations `s|_C`, and executes the sampled joint action rule. -/
structure InterimCoalitionDev {ι : Type*} (T S : ι → Type*) (C : Finset ι) where
  /-- Joint distribution over pure interim strategies given pooled true types `tC`. -/
  dist : (∀ j : C, T j.val) → PMF (PureInterimDev T S C)

/-- An **ex-ante coalition deviation** by coalition `C` in a mediated game (motivated by
[DodisRabin2007], Section 8.4.1, p. 192; compare [AbrahamDolevGonenHalpern2006]): coalition `C`
pools its true types `t|_C` *before* contacting the mediator and uses arbitrary pre-mediation
shared randomness to sample joint reports and correlated per-member local switching rules
`PureExAnteDev T S C`, so members may correlate their switching functions ex-ante but do not share
recommendations after receiving them from the mediator. -/
structure ExAnteCoalitionDev {ι : Type*} (T S : ι → Type*) (C : Finset ι) where
  /-- Joint distribution over pure ex-ante strategies given pooled true types `tC`. -/
  dist : (∀ j : C, T j.val) → PMF (PureExAnteDev T S C)

namespace InterimCoalitionDev

variable {ι : Type*} {T S : ι → Type*} {C : Finset ι}

/-- Construct a deterministic interim coalition deviation from type-indexed report and action rules.
-/
@[expose] noncomputable def pure
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (play : (∀ j : C, T j.val) → (∀ j : C, S j.val) → ∀ j : C, S j.val) :
    InterimCoalitionDev T S C where
  dist tC := PMF.pure ⟨report tC, play tC⟩

/-- Construct an interim coalition deviation from deterministic reports and behavioral
post-mediation action distributions `play tC sC : PMF (∀ j : C, S j.val)`. -/
@[expose] noncomputable def ofBehavioral [DecidableEq ι] [∀ j, Fintype (S j)]
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (play : (∀ j : C, T j.val) → (∀ j : C, S j.val) → PMF (∀ j : C, S j.val)) :
    InterimCoalitionDev T S C where
  dist tC := (PMF.pi fun sC => play tC sC).map fun g => ⟨report tC, g⟩

/-- Mix a family of interim coalition deviations using pre-type (`t|_C`-independent) shared
randomness `μ : PMF α` (`InterimCoalitionDev.dist` itself also accepts `t|_C`-dependent
pre-mediation shared randomness). -/
@[expose] noncomputable def bind {α : Type*} (μ : PMF α) (dev : α → InterimCoalitionDev T S C) :
    InterimCoalitionDev T S C where
  dist tC := μ.bind fun a => (dev a).dist tC

end InterimCoalitionDev

namespace ExAnteCoalitionDev

variable {ι : Type*} {T S : ι → Type*} {C : Finset ι}

/-- Construct a deterministic ex-ante coalition deviation from type-indexed reports and local
switching functions. -/
@[expose] noncomputable def pure
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (switch : (∀ j : C, T j.val) → ∀ j : C, S j.val → S j.val) :
    ExAnteCoalitionDev T S C where
  dist tC := PMF.pure ⟨report tC, switch tC⟩

/-- Construct an ex-ante coalition deviation from deterministic reports and independent per-member
local switching kernels `switch tC j : S j.val → PMF (S j.val)`. -/
@[expose] noncomputable def ofLocal [∀ j, Fintype (S j)]
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (switch : (∀ j : C, T j.val) → ∀ j : C, S j.val → PMF (S j.val)) :
    ExAnteCoalitionDev T S C where
  dist tC :=
    (PMF.pi fun j : C => PMF.pi fun b : S j.val => switch tC j b).map fun sw => ⟨report tC, sw⟩

/-- Mix a family of ex-ante coalition deviations using pre-type (`t|_C`-independent) shared
randomness `μ : PMF α` (`ExAnteCoalitionDev.dist` itself also accepts `t|_C`-dependent
pre-mediation shared randomness). -/
@[expose] noncomputable def bind {α : Type*} (μ : PMF α) (dev : α → ExAnteCoalitionDev T S C) :
    ExAnteCoalitionDev T S C where
  dist tC := μ.bind fun a => (dev a).dist tC

/-- Every ex-ante coalition deviation embeds as an interim coalition deviation by lifting each
sampled local switching profile via `PureExAnteDev.toInterim`. -/
@[expose] noncomputable def toInterim (dev : ExAnteCoalitionDev T S C) :
    InterimCoalitionDev T S C where
  dist tC := (dev.dist tC).map PureExAnteDev.toInterim

end ExAnteCoalitionDev

namespace Mediator

variable {ι : Type*} {T S : ι → Type*} [DecidableEq ι]

/-- The action-profile kernel induced when coalition `C` executes a pure interim strategy `d` and
outsiders `j ∉ C` report `some (t j)` and follow their recommendations. -/
@[expose] noncomputable def pureInterimKernel (f : Mediator ι T S) (C : Finset ι)
    (d : PureInterimDev T S C) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  let r : ∀ j, Option (T j) := patchCoalition C d.report (fun j => some (t j))
  (f r).map fun s => patchCoalition C (d.play fun j : C => s j.val) s

/-- The action-profile kernel induced when coalition `C` executes a pure ex-ante strategy `d`. -/
@[expose] noncomputable def pureExAnteKernel (f : Mediator ι T S) (C : Finset ι)
    (d : PureExAnteDev T S C) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  f.pureInterimKernel C d.toInterim t

/-- The action-profile kernel induced when coalition `C` executes interim deviation `dev` and
outsiders `j ∉ C` report `some (t j)` and follow their recommendations. -/
@[expose] noncomputable def interimDeviateKernel (f : Mediator ι T S) (C : Finset ι)
    (dev : InterimCoalitionDev T S C) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  (dev.dist fun j : C => t j.val).bind fun d => f.pureInterimKernel C d t

/-- The action-profile kernel induced when coalition `C` executes ex-ante deviation `dev`. -/
@[expose] noncomputable def exAnteDeviateKernel (f : Mediator ι T S) (C : Finset ι)
    (dev : ExAnteCoalitionDev T S C) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  f.interimDeviateKernel C dev.toInterim t

/-- An ex-ante deviation kernel averages `pureExAnteKernel` over the sampled pure ex-ante
strategies. -/
theorem exAnteDeviateKernel_eq_bind (f : Mediator ι T S) (C : Finset ι)
    (dev : ExAnteCoalitionDev T S C) (t : ∀ j, T j) :
    f.exAnteDeviateKernel C dev t =
      (dev.dist fun j : C => t j.val).bind fun d => f.pureExAnteKernel C d t := by
  simp only [exAnteDeviateKernel, interimDeviateKernel, ExAnteCoalitionDev.toInterim,
    pureExAnteKernel, PMF.bind_map, Function.comp_def]

/-- Evaluating an interim deviation kernel on a deterministic deviation recovers
`pureInterimKernel`. -/
theorem interimDeviateKernel_pure (f : Mediator ι T S) (C : Finset ι)
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (play : (∀ j : C, T j.val) → (∀ j : C, S j.val) → ∀ j : C, S j.val) (t : ∀ j, T j) :
    f.interimDeviateKernel C (InterimCoalitionDev.pure report play) t =
      f.pureInterimKernel C ⟨report fun j => t j.val, play fun j => t j.val⟩ t := by
  simp only [interimDeviateKernel, InterimCoalitionDev.pure, PMF.pure_bind]

/-- Evaluating an ex-ante deviation kernel on a deterministic deviation recovers
`pureExAnteKernel`. -/
theorem exAnteDeviateKernel_pure (f : Mediator ι T S) (C : Finset ι)
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (switch : (∀ j : C, T j.val) → ∀ j : C, S j.val → S j.val) (t : ∀ j, T j) :
    f.exAnteDeviateKernel C (ExAnteCoalitionDev.pure report switch) t =
      f.pureExAnteKernel C ⟨report fun j => t j.val, switch fun j => t j.val⟩ t := by
  simp only [exAnteDeviateKernel_eq_bind, ExAnteCoalitionDev.pure, PMF.pure_bind]

/-- Mixing interim deviations via pre-type (`t|_C`-independent) shared randomness `μ : PMF α`
mixes their induced action-profile kernels. -/
theorem interimDeviateKernel_bind {α : Type*} (f : Mediator ι T S) (C : Finset ι)
    (μ : PMF α) (dev : α → InterimCoalitionDev T S C) (t : ∀ j, T j) :
    f.interimDeviateKernel C (InterimCoalitionDev.bind μ dev) t =
      μ.bind fun a => f.interimDeviateKernel C (dev a) t := by
  simp only [interimDeviateKernel, InterimCoalitionDev.bind, PMF.bind_bind]

/-- Mixing ex-ante deviations via pre-type (`t|_C`-independent) shared randomness `μ : PMF α` mixes
their induced action-profile kernels. -/
theorem exAnteDeviateKernel_bind {α : Type*} (f : Mediator ι T S) (C : Finset ι)
    (μ : PMF α) (dev : α → ExAnteCoalitionDev T S C) (t : ∀ j, T j) :
    f.exAnteDeviateKernel C (ExAnteCoalitionDev.bind μ dev) t =
      μ.bind fun a => f.exAnteDeviateKernel C (dev a) t := by
  simp only [exAnteDeviateKernel_eq_bind, ExAnteCoalitionDev.bind, PMF.bind_bind]

/-- A behavioral interim deviation induces the expected two-stage bind over recommendations and
correlated post-mediation action choices. -/
theorem interimDeviateKernel_ofBehavioral [∀ j, Fintype (S j)] (f : Mediator ι T S) (C : Finset ι)
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (play : (∀ j : C, T j.val) → (∀ j : C, S j.val) → PMF (∀ j : C, S j.val)) (t : ∀ j, T j) :
    f.interimDeviateKernel C (InterimCoalitionDev.ofBehavioral report play) t =
      (f (patchCoalition C (report fun j => t j.val) (fun j => some (t j)))).bind fun s =>
        (play (fun j => t j.val) (fun j : C => s j.val)).map fun aC => patchCoalition C aC s := by
  simp only [interimDeviateKernel, InterimCoalitionDev.ofBehavioral, pureInterimKernel,
    PMF.bind_map, Function.comp_def]
  pmf_swap with s
  have heval :
      (PMF.pi fun sC : ∀ j : C, S j.val => play (fun j => t j.val) sC).map
          (fun g => g fun j : C => s j.val) =
        play (fun j => t j.val) (fun j : C => s j.val) :=
    PMF.pi_map_eval (fun sC => play (fun j => t j.val) sC) (fun j : C => s j.val)
  rw [← heval, PMF.map_comp]
  rfl

/-- Independent per-member local switching kernels induce the product-kernel ex-ante deviation. -/
theorem exAnteDeviateKernel_ofLocal [∀ j, Fintype (S j)] (f : Mediator ι T S) (C : Finset ι)
    (report : (∀ j : C, T j.val) → ∀ j : C, Option (T j.val))
    (switch : (∀ j : C, T j.val) → ∀ j : C, S j.val → PMF (S j.val)) (t : ∀ j, T j) :
    f.exAnteDeviateKernel C (ExAnteCoalitionDev.ofLocal report switch) t =
      (f (patchCoalition C (report fun j => t j.val) (fun j => some (t j)))).bind fun s =>
        (PMF.pi fun j : C => switch (fun m => t m.val) j (s j.val)).map
          fun aC => patchCoalition C aC s := by
  simp only [exAnteDeviateKernel_eq_bind, ExAnteCoalitionDev.ofLocal, pureExAnteKernel,
    pureInterimKernel, PureExAnteDev.toInterim, PMF.bind_map, Function.comp_def]
  pmf_swap with s
  have hpi :
      (PMF.pi fun j : C => PMF.pi fun b : S j.val => switch (fun m => t m.val) j b).map
          (fun sw (j : C) => sw j (s j.val)) =
        PMF.pi fun j : C => switch (fun m => t m.val) j (s j.val) := by
    simpa only [PMF.pi_map_eval] using
      (PMF.pi_map (fun j : C => PMF.pi fun b : S j.val => switch (fun m => t m.val) j b)
        (fun j g => g (s j.val))).symm
  rw [← hpi, PMF.map_comp]
  rfl

/-- Expectation formula for a pure interim deviation kernel `pureInterimKernel`. -/
theorem sum_pureInterimKernel_mul [Fintype ι] [∀ j, Fintype (S j)]
    (f : Mediator ι T S) (C : Finset ι) (d : PureInterimDev T S C)
    (t : ∀ j, T j) (g : (∀ j, S j) → ℝ) :
    ∑ a : ∀ j, S j, (f.pureInterimKernel C d t a).toReal * g a =
      ∑ s : ∀ j, S j,
        (f (patchCoalition C d.report (fun j => some (t j))) s).toReal *
          g (patchCoalition C (d.play fun j : C => s j.val) s) := by
  rw [pureInterimKernel, PMF.sum_map_mul]

end Mediator

namespace Game

section MediatedEquilibria

variable {ι : Type*} {T S : ι → Type*}
  [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
  (G : Game ι T S)

/-- A mediator `f` is a **strict-all-gain interim `k`-resilient correlated equilibrium** of `G` if
no nonempty coalition `C` of cardinality at most `k` has an interim coalition deviation
`dev : InterimCoalitionDev T S C` (pooling types, sharing pre-mediation randomness, and sharing
mediator recommendations) under which every member `i ∈ C` strictly improves its ex-ante expected
payoff. Note: [DodisRabin2007], Section 8.4.1, footnote 3 (p. 192) distinguishes this
strict-all-gain quantifier (`¬ ∀ i ∈ C, honest i < dev i`) from the stronger per-member quantifier
(`∀ i ∈ C, dev i ≤ honest i`) used in [AbrahamDolevGonenHalpern2006], Definition 1 and
[DodisRabin2007], Section 8.4.1. -/
@[expose] def IsInterimKResilientCE (k : ℕ) (f : Mediator ι T S) : Prop :=
  ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ (dev : InterimCoalitionDev T S C),
    ¬ ∀ i ∈ C,
      G.expectedPayoff f.honestKernel i < G.expectedPayoff (f.interimDeviateKernel C dev) i

/-- A mediator `f` is a **strict-all-gain ex-ante `k`-resilient correlated equilibrium** of `G` if
no nonempty coalition `C` of cardinality at most `k` has an ex-ante coalition deviation
`dev : ExAnteCoalitionDev T S C` (pooling types and sharing pre-mediation randomness to choose
reports and local switching rules, without sharing recommendations after mediation) under which
every member `i ∈ C` strictly improves its ex-ante expected payoff. Note: [DodisRabin2007],
Section 8.4.1, footnote 3 (p. 192) distinguishes this strict-all-gain quantifier
(`¬ ∀ i ∈ C, honest i < dev i`) from the stronger per-member quantifier
(`∀ i ∈ C, dev i ≤ honest i`) used in [AbrahamDolevGonenHalpern2006], Definition 1 and
[DodisRabin2007], Section 8.4.1. -/
@[expose] def IsExAnteKResilientCE (k : ℕ) (f : Mediator ι T S) : Prop :=
  ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ (dev : ExAnteCoalitionDev T S C),
    ¬ ∀ i ∈ C,
      G.expectedPayoff f.honestKernel i < G.expectedPayoff (f.exAnteDeviateKernel C dev) i

/-- Equivalent existential form of `IsInterimKResilientCE`: under every interim deviation of a
nonempty coalition `C` of size at most `k`, at least one member of `C` fails to strictly gain. -/
theorem isInterimKResilientCE_iff_exists_le {k : ℕ} {f : Mediator ι T S} :
    G.IsInterimKResilientCE k f ↔
      ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ (dev : InterimCoalitionDev T S C),
        ∃ i ∈ C,
          G.expectedPayoff (f.interimDeviateKernel C dev) i ≤
            G.expectedPayoff f.honestKernel i := by
  simp only [IsInterimKResilientCE, Classical.not_forall, not_lt, exists_prop]

/-- Equivalent existential form of `IsExAnteKResilientCE`: under every ex-ante deviation of a
nonempty coalition `C` of size at most `k`, at least one member of `C` fails to strictly gain. -/
theorem isExAnteKResilientCE_iff_exists_le {k : ℕ} {f : Mediator ι T S} :
    G.IsExAnteKResilientCE k f ↔
      ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ (dev : ExAnteCoalitionDev T S C),
        ∃ i ∈ C,
          G.expectedPayoff (f.exAnteDeviateKernel C dev) i ≤
            G.expectedPayoff f.honestKernel i := by
  simp only [IsExAnteKResilientCE, Classical.not_forall, not_lt, exists_prop]

/-- Every strict-all-gain interim `k`-resilient correlated equilibrium is an ex-ante `k`-resilient
correlated equilibrium (analogous to [DodisRabin2007], Section 8.4.1, p. 192). -/
theorem IsInterimKResilientCE.toExAnte {G : Game ι T S} {k : ℕ} {f : Mediator ι T S}
    (h : G.IsInterimKResilientCE k f) : G.IsExAnteKResilientCE k f :=
  fun C hCne hC dev => h C hCne hC dev.toInterim

/-- Interim `k`-resilient correlated equilibrium is antitone in `k`. -/
theorem IsInterimKResilientCE.anti {G : Game ι T S} {k₁ k₂ : ℕ} {f : Mediator ι T S}
    (h : G.IsInterimKResilientCE k₂ f) (hk : k₁ ≤ k₂) : G.IsInterimKResilientCE k₁ f :=
  fun C hCne hC dev => h C hCne (hC.trans hk) dev

/-- Ex-ante `k`-resilient correlated equilibrium is antitone in `k`. -/
theorem IsExAnteKResilientCE.anti {G : Game ι T S} {k₁ k₂ : ℕ} {f : Mediator ι T S}
    (h : G.IsExAnteKResilientCE k₂ f) (hk : k₁ ≤ k₂) : G.IsExAnteKResilientCE k₁ f :=
  fun C hCne hC dev => h C hCne (hC.trans hk) dev

/-- **Closure under pre-type shared randomness (interim)**: sampling an interim deviation `dev a`
from any `t|_C`-independent discrete distribution `μ : PMF α` cannot strictly improve every member
of a nonempty coalition of size at most `k` (`t|_C`-dependent randomness is already captured by
`InterimCoalitionDev.dist`). -/
theorem IsInterimKResilientCE.not_forall_lt_randomized {G : Game ι T S} {k : ℕ}
    {f : Mediator ι T S} (h : G.IsInterimKResilientCE k f) {C : Finset ι} (hCne : C.Nonempty)
    (hC : C.card ≤ k) {α : Type*} (μ : PMF α) (dev : α → InterimCoalitionDev T S C) :
    ¬ ∀ i ∈ C, G.expectedPayoff f.honestKernel i <
        G.expectedPayoff (fun t => μ.bind fun a => f.interimDeviateKernel C (dev a) t) i := by
  have hkern : (fun t => μ.bind fun a => f.interimDeviateKernel C (dev a) t) =
      f.interimDeviateKernel C (InterimCoalitionDev.bind μ dev) :=
    funext fun t => (f.interimDeviateKernel_bind C μ dev t).symm
  rw [hkern]
  exact h C hCne hC (InterimCoalitionDev.bind μ dev)

/-- **Closure under pre-type shared randomness (ex-ante)**: sampling an ex-ante deviation `dev a`
from any `t|_C`-independent discrete distribution `μ : PMF α` cannot strictly improve every member
of a nonempty coalition of size at most `k` (`t|_C`-dependent randomness is already captured by
`ExAnteCoalitionDev.dist`). -/
theorem IsExAnteKResilientCE.not_forall_lt_randomized {G : Game ι T S} {k : ℕ}
    {f : Mediator ι T S} (h : G.IsExAnteKResilientCE k f) {C : Finset ι} (hCne : C.Nonempty)
    (hC : C.card ≤ k) {α : Type*} (μ : PMF α) (dev : α → ExAnteCoalitionDev T S C) :
    ¬ ∀ i ∈ C, G.expectedPayoff f.honestKernel i <
        G.expectedPayoff (fun t => μ.bind fun a => f.exAnteDeviateKernel C (dev a) t) i := by
  have hkern : (fun t => μ.bind fun a => f.exAnteDeviateKernel C (dev a) t) =
      f.exAnteDeviateKernel C (ExAnteCoalitionDev.bind μ dev) :=
    funext fun t => (f.exAnteDeviateKernel_bind C μ dev t).symm
  rw [hkern]
  exact h C hCne hC (ExAnteCoalitionDev.bind μ dev)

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
  have hpure_eq (i : ι) (d : PureInterimDev (fun _ => Unit) S {i}) :
      (ofPayoffGame G₀).expectedPayoff ((Mediator.ofDist σ).pureInterimKernel {i} d) i =
        -((toStdSimplex σ).weights.sum fun s w =>
            w * G₀.toCostGame.cost i (Function.update s i
              (d.play (fun j => (Finset.mem_singleton.mp j.property).symm ▸ s i)
                ⟨i, Finset.mem_singleton_self i⟩))) := by
    rw [ofPayoffGame_expectedPayoff, Mediator.sum_pureInterimKernel_mul,
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs_eq : (fun j : ({i} : Finset ι) => s j.val) =
        fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ s i := by
      funext ⟨j, hj⟩
      obtain rfl := Finset.mem_singleton.mp hj
      rfl
    simp only [Mediator.ofDist, patchCoalition_singleton, hs_eq]
    simp [toStdSimplex, PayoffGame.toCostGame_cost]
  constructor
  · intro h i δ
    by_contra hlt
    push Not at hlt
    let d : PureInterimDev (fun _ => Unit) S {i} :=
      { report := fun _ => some ()
        play := fun sC j =>
          (Finset.mem_singleton.mp j.property).symm ▸ δ (sC ⟨i, Finset.mem_singleton_self i⟩) }
    let dev : InterimCoalitionDev (fun _ => Unit) S {i} :=
      InterimCoalitionDev.pure (fun _ => d.report) (fun _ => d.play)
    refine h {i} ⟨i, Finset.mem_singleton_self i⟩ (by simp) dev fun m hm => ?_
    rw [Finset.mem_singleton.mp hm, show (Mediator.ofDist σ).interimDeviateKernel {i} dev =
        (Mediator.ofDist σ).pureInterimKernel {i} d from
      funext fun t => (Mediator.ofDist σ).interimDeviateKernel_pure {i} _ _ t,
      hpure_eq i d, hhonest i]
    simpa [d] using hlt
  · intro hce C ⟨i, hi⟩ hC dev hall
    have hCeq : C = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => Finset.card_le_one.mp hC j hj i hi⟩
    subst hCeq
    have hle :
        (ofPayoffGame G₀).expectedPayoff ((Mediator.ofDist σ).interimDeviateKernel {i} dev) i ≤
          (ofPayoffGame G₀).expectedPayoff (Mediator.ofDist σ).honestKernel i := by
      refine (ofPayoffGame G₀).expectedPayoff_bind_le (dev.dist fun _ => ()) _ i fun d _ => ?_
      rw [hpure_eq i d, hhonest i]
      linarith [hce i fun a =>
        d.play (fun j => (Finset.mem_singleton.mp j.property).symm ▸ a)
          ⟨i, Finset.mem_singleton_self i⟩]
    exact hle.not_gt (hall i (Finset.mem_singleton_self i))

/-- At `k = 1`, ex-ante and interim `1`-resilient correlated equilibria coincide on
complete-information games (and equal `CostGame.IsCorrelatedEquilibrium`). -/
theorem ofPayoffGame_isExAnteKResilientCE_one_iff (G₀ : PayoffGame ι S)
    (σ : PMF (∀ j, S j)) :
    (ofPayoffGame G₀).IsExAnteKResilientCE 1 (Mediator.ofDist σ) ↔
      G₀.toCostGame.IsCorrelatedEquilibrium (toStdSimplex σ) := by
  classical
  refine ⟨fun h => ?_, fun h =>
    ((ofPayoffGame_isInterimKResilientCE_one_iff G₀ σ).mpr h).toExAnte⟩
  rw [← ofPayoffGame_isInterimKResilientCE_one_iff]
  intro C ⟨i, hi⟩ hC dev hall
  have hCeq : C = {i} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hi, fun j hj => Finset.card_le_one.mp hC j hj i hi⟩
  subst hCeq
  let toEA (d : PureInterimDev (fun _ => Unit) S {i}) : PureExAnteDev (fun _ => Unit) S {i} :=
    { report := d.report
      switch := fun j a =>
        d.play (fun m => (Finset.mem_singleton.mp m.property).symm ▸
          ((Finset.mem_singleton.mp j.property) ▸ a)) j }
  let devEA : ExAnteCoalitionDev (fun _ => Unit) S {i} :=
    { dist := fun tC => (dev.dist tC).map toEA }
  have hkern : (Mediator.ofDist σ).interimDeviateKernel {i} dev =
      (Mediator.ofDist σ).exAnteDeviateKernel {i} devEA := by
    funext t
    rw [Mediator.exAnteDeviateKernel_eq_bind]
    simp only [Mediator.interimDeviateKernel, devEA, PMF.bind_map]
    refine congrArg _ (funext fun d => ?_)
    have hto : (toEA d).toInterim = d := by
      apply PureInterimDev.ext
      · rfl
      · funext sC j
        have hs_eq : (fun m : ({i} : Finset ι) =>
            (Finset.mem_singleton.mp m.property).symm ▸
              ((Finset.mem_singleton.mp j.property) ▸ sC j)) = sC := by
          funext ⟨m, hm⟩
          obtain ⟨j, hj⟩ := j
          obtain rfl := Finset.mem_singleton.mp hj
          obtain rfl := Finset.mem_singleton.mp hm
          rfl
        simp only [PureExAnteDev.toInterim, toEA, hs_eq]
    dsimp only [Mediator.pureExAnteKernel, Function.comp_def]
    rw [hto]
  exact h {i} ⟨i, Finset.mem_singleton_self i⟩ (by simp) devEA (hkern ▸ hall)

end MediatedEquilibria

end Game

/-! ### Strict-all-gain `2`-resilient ex-ante vs. interim CE separation (library-original) -/

section Separation

/-- The uniform distribution over the four even-parity profiles `(b₀, b₁, b₀ ^^ b₁) : Fin 3 → Bool`.
Each pair of coordinates uniquely determines the third, while every single coordinate is
independent of each other coordinate. -/
@[expose] noncomputable def evenParityUniform : PMF (Fin 3 → Bool) :=
  (PMF.uniformOfFintype (Bool × Bool)).map fun p i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
    | ⟨2, _⟩ => p.1 ^^ p.2

/-- Explicit formula for expectations under `evenParityUniform`. -/
theorem sum_evenParityUniform_mul (g : (Fin 3 → Bool) → ℝ) :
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

private def evenParityTriple (p : Bool × Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2
  | ⟨2, _⟩ => p.1 ^^ p.2

/-- Actions in the library-original 3-player **parity-election game** separating strict-all-gain
`2`-resilient ex-ante and interim correlated equilibria:
* `coop b`: cooperate with bit `b : Bool`;
* `elect w b`: vote to award the prize of `3` to player `w : Fin 3` while guessing that the
  outsider's action carries bit `b : Bool`. -/
inductive ParityElectionAction where
  | coop (b : Bool)
  | elect (w : Fin 3) (b : Bool)
  deriving DecidableEq

namespace ParityElectionAction

/-- Underlying bit carried by a `ParityElectionAction`. -/
@[expose] def bit : ParityElectionAction → Bool
  | .coop b => b
  | .elect _ b => b

instance : Fintype ParityElectionAction :=
  Fintype.ofEquiv (Bool ⊕ (Fin 3 × Bool))
    { toFun
        | Sum.inl b => .coop b
        | Sum.inr (w, b) => .elect w b
      invFun
        | .coop b => Sum.inl b
        | .elect w b => Sum.inr (w, b)
      left_inv x := by rcases x with b | ⟨w, b⟩ <;> rfl
      right_inv a := by cases a <;> rfl }

end ParityElectionAction

/-- Decides whether profile `a` triggers a 2-player election coup awarding the prize of `3` to
player `w`: some outsider `k ≠ w` has both other players playing `.elect w (a k).bit`. -/
@[expose] def isElectionWinner (a : Fin 3 → ParityElectionAction) (w : Fin 3) : Bool :=
  decide (∃ k : Fin 3, k ≠ w ∧ ∀ m : Fin 3, m ≠ k → a m = .elect w (a k).bit)

/-- Decides whether all three players cooperate with even XOR parity. -/
@[expose] def isEvenCoop (a : Fin 3 → ParityElectionAction) : Bool :=
  match a 0, a 1, a 2 with
  | .coop b₀, .coop b₁, .coop b₂ => !(b₀ ^^ b₁ ^^ b₂)
  | _, _, _ => false

/-- Library-original **3-player parity-election game** witnessing a sharp separation between
strict-all-gain `2`-resilient ex-ante and `2`-resilient interim correlated equilibria (motivated by
the ex-ante vs. interim discussion in [DodisRabin2007], Section 8.4.1, p. 192, where the stronger
per-member quantifier is used; the per-member separation remains open under #7789):
* if some outsider `k ≠ i` has both other players playing `.elect i (a k).bit`, player `i` receives
  `3` (and the other two players receive `0`);
* otherwise, if all three players cooperate (`.coop b_j`) with even XOR parity, every player
  receives `1`;
* otherwise every player receives `0`. -/
@[expose] def parityElectionGame : PayoffGame (Fin 3) (fun _ => ParityElectionAction) where
  payoff i a :=
    if isElectionWinner a i then (3 : ℝ)
    else if isEvenCoop a then (1 : ℝ)
    else 0

/-- The uniform even-parity cooperation distribution on `Fin 3 → ParityElectionAction`. -/
@[expose] noncomputable def evenParityUniformCoop : PMF (Fin 3 → ParityElectionAction) :=
  evenParityUniform.map fun a j => .coop (a j)

private theorem parityElectionGame_payoff_nonneg (i : Fin 3) (a : Fin 3 → ParityElectionAction) :
    0 ≤ parityElectionGame.payoff i a := by
  simp only [parityElectionGame]
  split_ifs <;> norm_num

private theorem exists_third_fin3 (k₁ k₂ : Fin 3) : ∃ m : Fin 3, m ≠ k₁ ∧ m ≠ k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private theorem isElectionWinner_unique {a : Fin 3 → ParityElectionAction} {w₁ w₂ : Fin 3}
    (h₁ : isElectionWinner a w₁ = true) (h₂ : isElectionWinner a w₂ = true) : w₁ = w₂ := by
  rw [isElectionWinner, decide_eq_true_eq] at h₁ h₂
  obtain ⟨k₁, -, hk₁⟩ := h₁
  obtain ⟨k₂, -, hk₂⟩ := h₂
  obtain ⟨m, hm₁, hm₂⟩ := exists_third_fin3 k₁ k₂
  have heq := (hk₁ m hm₁).symm.trans (hk₂ m hm₂)
  exact (ParityElectionAction.elect.inj heq).1

private theorem isEvenCoop_eq_false_of_isElectionWinner {a : Fin 3 → ParityElectionAction}
    {w : Fin 3} (hw : isElectionWinner a w = true) : isEvenCoop a = false := by
  rw [isElectionWinner, decide_eq_true_eq] at hw
  obtain ⟨k, hkw, hk⟩ := hw
  have haw := hk w hkw.symm
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl <;>
    simp [isEvenCoop, haw]

private theorem sum_parityElectionGame_payoff_le (a : Fin 3 → ParityElectionAction) :
    ∑ i : Fin 3, parityElectionGame.payoff i a ≤ 3 := by
  by_cases hwin : ∃ w : Fin 3, isElectionWinner a w = true
  · obtain ⟨w, hw⟩ := hwin
    have hcoop := isEvenCoop_eq_false_of_isElectionWinner hw
    have hterm (i : Fin 3) :
        parityElectionGame.payoff i a = if i = w then (3 : ℝ) else 0 := by
      by_cases hi : i = w
      · subst hi
        simp [parityElectionGame, hw]
      · have hwi : isElectionWinner a i = false := by
          by_contra htrue
          exact hi (isElectionWinner_unique (Bool.eq_true_of_not_eq_false htrue) hw)
        simp [parityElectionGame, hi, hwi, hcoop]
    simp_rw [hterm]
    simp
  · push Not at hwin
    have hle (i : Fin 3) : parityElectionGame.payoff i a ≤ 1 := by
      have hwi : isElectionWinner a i = false := Bool.eq_false_iff.mpr (hwin i)
      simp only [parityElectionGame, hwi, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    exact (Finset.sum_le_sum fun i _ => hle i).trans (by norm_num)

/-- Honest expected payoff of every player under `evenParityUniformCoop` in `parityElectionGame`
is `1`. -/
theorem expectedPayoff_evenParityUniformCoop_parityElectionGame (i : Fin 3) :
    (Game.ofPayoffGame parityElectionGame).expectedPayoff
        (Mediator.ofDist evenParityUniformCoop).honestKernel i = 1 := by
  rw [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel, evenParityUniformCoop,
    PMF.sum_map_mul, sum_evenParityUniform_mul]
  have hval (p : Bool × Bool) :
      parityElectionGame.payoff i (fun j => .coop (evenParityTriple p j)) = 1 := by
    have hno : isElectionWinner (fun j => .coop (evenParityTriple p j)) i = false := by
      rw [isElectionWinner, decide_eq_false_iff_not]
      rintro ⟨k, hki, hk⟩
      exact ParityElectionAction.noConfusion (hk i hki.symm)
    have hcoop : isEvenCoop (fun j => .coop (evenParityTriple p j)) = true := by
      rcases p with ⟨b₀, b₁⟩
      cases b₀ <;> cases b₁ <;> rfl
    simp [parityElectionGame, hno, hcoop]
  change (1 / 4 : ℝ) * ∑ p : Bool × Bool,
      parityElectionGame.payoff i (fun j => .coop (evenParityTriple p j)) = 1
  simp_rw [hval]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- Pointwise upper bound on the pair payoff sum from player `i`'s action `u` when outsider `k`
cooperates with bit `b`. -/
private def exAntePairBound (u : ParityElectionAction) (b : Bool) : ℝ :=
  match u with
  | .coop _ => 2
  | .elect _ b₁ => if b₁ = b then 3 else 0

private theorem parityElectionGame_pair_sum_le_bound {i j k : Fin 3} (hij : i ≠ j)
    (hki : k ≠ i) (a : Fin 3 → ParityElectionAction) {b : Bool} (hk : a k = .coop b) :
    parityElectionGame.payoff i a + parityElectionGame.payoff j a ≤ exAntePairBound (a i) b := by
  by_cases hwin : ∃ w : Fin 3, isElectionWinner a w = true
  · obtain ⟨w, hw⟩ := hwin
    rw [isElectionWinner, decide_eq_true_eq] at hw
    obtain ⟨k', -, hk'⟩ := hw
    have hk'eq : k' = k := by
      by_contra hne
      have hbad := hk' k (Ne.symm hne)
      rw [hk] at hbad
      exact ParityElectionAction.noConfusion hbad
    rw [hk'eq] at hk'
    have hai : a i = .elect w b := by simpa [hk, ParityElectionAction.bit] using hk' i hki.symm
    have hpair_le : parityElectionGame.payoff i a + parityElectionGame.payoff j a ≤
        ∑ m : Fin 3, parityElectionGame.payoff m a := by
      simpa [Finset.sum_pair hij] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin 3)))
          fun m _ _ => parityElectionGame_payoff_nonneg m a
    simpa [hai, exAntePairBound] using hpair_le.trans (sum_parityElectionGame_payoff_le a)
  · push Not at hwin
    by_cases hc : isEvenCoop a = true
    · have hai : ∃ b₁, a i = .coop b₁ := by
        cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp only [isEvenCoop, h0, h1, h2, Bool.false_eq_true] at hc
        fin_cases i <;> simp_all
      obtain ⟨b₁, hai⟩ := hai
      simp only [parityElectionGame, Bool.eq_false_iff.mpr (hwin i),
        Bool.eq_false_iff.mpr (hwin j), hc, hai, exAntePairBound, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · simp only [parityElectionGame, Bool.eq_false_iff.mpr (hwin i),
        Bool.eq_false_iff.mpr (hwin j), Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
        add_zero]
      cases a i <;> simp only [exAntePairBound] <;> (try split_ifs) <;> norm_num

private theorem sum_exAntePairBound_le (di : Bool → ParityElectionAction) :
    ∑ x : Bool, ∑ y : Bool, exAntePairBound (di x) (x ^^ y) ≤ 8 := by
  have hrow (u : ParityElectionAction) (x : Bool) :
      ∑ y : Bool, exAntePairBound u (x ^^ y) ≤ 4 := by
    cases u with
    | coop _ =>
      simp only [exAntePairBound, Fintype.sum_bool]
      norm_num
    | elect _ b₁ =>
      cases x <;> cases b₁ <;> simp only [exAntePairBound, Fintype.sum_bool] <;> norm_num
  exact (Finset.sum_le_sum fun x _ => hrow (di x) x).trans (by norm_num)

/-- Pure ex-ante pair-sum bound on `evenParityUniformCoop`: for any 2-player coalition `C` and any
pure ex-ante strategy `d`, the sum of the two coalition members' expected payoffs is at most `2`.
-/
private theorem pureExAnte_pair_sum_le_parityElectionGame {C : Finset (Fin 3)}
    (hC : C.card = 2) (d : PureExAnteDev (fun _ => Unit) (fun _ => ParityElectionAction) C) :
    ∑ m ∈ C, (Game.ofPayoffGame parityElectionGame).expectedPayoff
      ((Mediator.ofDist evenParityUniformCoop).pureExAnteKernel C d) m ≤ 2 := by
  obtain ⟨i, j, hij, hCeq⟩ := Finset.card_eq_two.mp hC
  subst hCeq
  obtain ⟨k, hki, hkj⟩ := exists_third_fin3 i j
  have hkC : k ∉ ({i, j} : Finset (Fin 3)) := by simp [hki, hkj]
  rw [Finset.sum_pair hij]
  simp only [Game.ofPayoffGame_expectedPayoff, Mediator.pureExAnteKernel,
    Mediator.sum_pureInterimKernel_mul, Mediator.ofDist, evenParityUniformCoop, PMF.sum_map_mul,
    sum_evenParityUniform_mul, PureExAnteDev.toInterim]
  rw [← mul_add, ← Finset.sum_add_distrib]
  let di (b : Bool) : ParityElectionAction := d.switch ⟨i, Finset.mem_insert_self _ _⟩ (.coop b)
  let pat (p : Bool × Bool) : Fin 3 → ParityElectionAction :=
    patchCoalition {i, j} (fun m => d.switch m (.coop (evenParityTriple p m.val)))
      fun m => .coop (evenParityTriple p m)
  have hpt (p : Bool × Bool) :
      parityElectionGame.payoff i (pat p) + parityElectionGame.payoff j (pat p) ≤
        exAntePairBound (di (evenParityTriple p i)) (evenParityTriple p k) := by
    have hk_eq : pat p k = .coop (evenParityTriple p k) := patchCoalition_notMem _ _ hkC
    simpa only [di, pat, patchCoalition_mem _ _ (Finset.mem_insert_self i {j})] using
      parityElectionGame_pair_sum_le_bound hij hki (pat p) hk_eq
  have hsum_eq :
      ∑ p : Bool × Bool, exAntePairBound (di (evenParityTriple p i)) (evenParityTriple p k) =
        ∑ x : Bool, ∑ y : Bool, exAntePairBound (di x) (x ^^ y) := by
    fin_cases i <;> fin_cases k <;>
      simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, evenParityTriple,
        Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true] <;>
      ring
  have hle_sum :
      ∑ p : Bool × Bool,
          (parityElectionGame.payoff i (pat p) + parityElectionGame.payoff j (pat p)) ≤ 8 :=
    (Finset.sum_le_sum fun p _ => hpt p).trans (hsum_eq ▸ sum_exAntePairBound_le di)
  change (1 / 4 : ℝ) * ∑ p : Bool × Bool,
      (parityElectionGame.payoff i (pat p) + parityElectionGame.payoff j (pat p)) ≤ 2
  linarith

private theorem pureExAnte_singleton_le_parityElectionGame {i : Fin 3}
    (d : PureExAnteDev (fun _ => Unit) (fun _ => ParityElectionAction) {i}) :
    (Game.ofPayoffGame parityElectionGame).expectedPayoff
      ((Mediator.ofDist evenParityUniformCoop).pureExAnteKernel {i} d) i ≤ 1 := by
  rw [Game.ofPayoffGame_expectedPayoff, Mediator.pureExAnteKernel,
    Mediator.sum_pureInterimKernel_mul]
  simp only [Mediator.ofDist, evenParityUniformCoop, PMF.sum_map_mul, sum_evenParityUniform_mul,
    PureExAnteDev.toInterim]
  let pat (p : Bool × Bool) : Fin 3 → ParityElectionAction :=
    patchCoalition {i} (fun m => d.switch m (.coop (evenParityTriple p m.val)))
      fun m => .coop (evenParityTriple p m)
  have hpt (p : Bool × Bool) : parityElectionGame.payoff i (pat p) ≤ 1 := by
    have hno : isElectionWinner (pat p) i = false := by
      rw [isElectionWinner, decide_eq_false_iff_not]
      rintro ⟨k, hki, hk⟩
      obtain ⟨m, hmi, hmk⟩ := exists_third_fin3 i k
      have hm_not : m ∉ ({i} : Finset (Fin 3)) := by simp [hmi]
      have hbad := hk m hmk
      dsimp only [pat] at hbad
      rw [patchCoalition_notMem _ _ hm_not] at hbad
      exact ParityElectionAction.noConfusion hbad
    simp only [parityElectionGame, hno, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num
  have hsum : ∑ p : Bool × Bool, parityElectionGame.payoff i (pat p) ≤ 4 :=
    (Finset.sum_le_sum fun p _ => hpt p).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      norm_num)
  change (1 / 4 : ℝ) * ∑ p : Bool × Bool, parityElectionGame.payoff i (pat p) ≤ 1
  linarith

private theorem pureExAnte_sum_le_parityElectionGame {C : Finset (Fin 3)}
    (hCne : C.Nonempty) (hC : C.card ≤ 2)
    (d : PureExAnteDev (fun _ => Unit) (fun _ => ParityElectionAction) C) :
    ∑ m ∈ C, (Game.ofPayoffGame parityElectionGame).expectedPayoff
      ((Mediator.ofDist evenParityUniformCoop).pureExAnteKernel C d) m ≤ (C.card : ℝ) := by
  have hpos : 0 < C.card := Finset.card_pos.mpr hCne
  have hcard : C.card = 1 ∨ C.card = 2 := by omega
  rcases hcard with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simpa using pureExAnte_singleton_le_parityElectionGame d
  · rw [h2]
    simpa using pureExAnte_pair_sum_le_parityElectionGame h2 d

/-- Shared helper reducing `IsExAnteKResilientCE 2` (against arbitrary shared-randomness ex-ante
deviations) to pure-deviation coalition payoff-sum bounds when honest expected payoffs equal `1`.
-/
private theorem isExAnte2ResilientCE_of_pure_sum_le {S : Fin 3 → Type*} [∀ m, Fintype (S m)]
    (G₀ : PayoffGame (Fin 3) S) (σ : PMF (∀ m, S m))
    (hhonest : ∀ i : Fin 3,
      (Game.ofPayoffGame G₀).expectedPayoff (Mediator.ofDist σ).honestKernel i = 1)
    (hpure : ∀ (C : Finset (Fin 3)), C.Nonempty → C.card ≤ 2 →
      ∀ d : PureExAnteDev (fun _ => Unit) S C,
        ∑ m ∈ C, (Game.ofPayoffGame G₀).expectedPayoff
          ((Mediator.ofDist σ).pureExAnteKernel C d) m ≤ (C.card : ℝ)) :
    (Game.ofPayoffGame G₀).IsExAnteKResilientCE 2 (Mediator.ofDist σ) := by
  intro C hCne hC dev hall
  have hkern : (Mediator.ofDist σ).exAnteDeviateKernel C dev =
      fun t => (dev.dist fun _ => ()).bind fun d =>
        (Mediator.ofDist σ).pureExAnteKernel C d t :=
    funext fun t => (Mediator.ofDist σ).exAnteDeviateKernel_eq_bind C dev t
  have hsum_le :
      ∑ m ∈ C, (Game.ofPayoffGame G₀).expectedPayoff
        ((Mediator.ofDist σ).exAnteDeviateKernel C dev) m ≤ (C.card : ℝ) := by
    rw [hkern]
    exact (Game.ofPayoffGame G₀).expectedPayoff_sum_bind_le (dev.dist fun _ => ()) _ C
      fun d _ => hpure C hCne hC d
  have hsum_lt : (C.card : ℝ) <
      ∑ m ∈ C, (Game.ofPayoffGame G₀).expectedPayoff
        ((Mediator.ofDist σ).exAnteDeviateKernel C dev) m := by
    simpa [hhonest] using Finset.sum_lt_sum_of_nonempty hCne fun m hm => hall m hm
  exact hsum_le.not_gt hsum_lt

/-- **Ex-ante `2`-resilience of `evenParityUniformCoop`** in `parityElectionGame` (library-original
separation witness for the strict-all-gain model, including arbitrary pre-mediation shared
randomness): no nonempty coalition of size at most `2` can strictly improve every member's expected
payoff above `1`. -/
theorem evenParityUniformCoop_isExAnte2ResilientCE :
    (Game.ofPayoffGame parityElectionGame).IsExAnteKResilientCE 2
      (Mediator.ofDist evenParityUniformCoop) :=
  isExAnte2ResilientCE_of_pure_sum_le parityElectionGame evenParityUniformCoop
    expectedPayoff_evenParityUniformCoop_parityElectionGame
    fun _ hCne hC d => pureExAnte_sum_le_parityElectionGame hCne hC d

/-! ### Interim `2`-resilience impossibility via randomized pair election attacks -/

/-- Smart outsider-bit prediction rule for a pair observing recommendations `(aᵢ, aⱼ)`:
XOR the two bits if both cooperate, otherwise reuse `aᵢ.bit`. -/
private def smartGuessBit (aᵢ aⱼ : ParityElectionAction) : Bool :=
  match aᵢ, aⱼ with
  | .coop b₁, .coop b₂ => b₁ ^^ b₂
  | a, _ => a.bit

/-- Four-way uniform guess rule: `smartGuessBit` with probability `1/2`, `false` with `1/4`,
and `true` with `1/4`. -/
private def interimGuessBit (idx : Fin 4) (aᵢ aⱼ : ParityElectionAction) : Bool :=
  match idx with
  | ⟨0, _⟩ => smartGuessBit aᵢ aⱼ
  | ⟨1, _⟩ => smartGuessBit aᵢ aⱼ
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true

/-- Expected total prize won by pair `(i, j)` (outsider `k`) under the randomized interim
election attack on profile `a`. -/
private noncomputable def pairAttackVal (i j k : Fin 3) (a : Fin 3 → ParityElectionAction) : ℝ :=
  (3 / 4 : ℝ) + (3 / 2 : ℝ) * if smartGuessBit (a i) (a j) = (a k).bit then 1 else 0

private theorem parityElectionGame_patch_elect {i j k w : Fin 3} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hw : w = i ∨ w = j) (b : Bool)
    (a : Fin 3 → ParityElectionAction) :
    let patched := patchCoalition ({i, j} : Finset (Fin 3)) (fun _ => .elect w b) a
    parityElectionGame.payoff w patched = (if b = (a k).bit then (3 : ℝ) else 0) ∧
      ∀ m : Fin 3, m ≠ w → parityElectionGame.payoff m patched = 0 := by
  intro patched
  have hkw : k ≠ w := by rcases hw with rfl | rfl <;> assumption
  have hk_not : k ∉ ({i, j} : Finset (Fin 3)) := by simp [hki, hkj]
  have hpat_k : patched k = a k := patchCoalition_notMem _ _ hk_not
  have hpat_ne_k (m : Fin 3) (hm : m ≠ k) : patched m = .elect w b := by
    have hmC : m ∈ ({i, j} : Finset (Fin 3)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
    exact patchCoalition_mem _ _ hmC
  have hcoop : isEvenCoop patched = false := by
    have hpat_w : patched w = .elect w b := hpat_ne_k w hkw.symm
    rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl <;>
      simp [isEvenCoop, hpat_w]
  have hwin_iff : isElectionWinner patched w = true ↔ b = (a k).bit := by
    rw [isElectionWinner, decide_eq_true_eq]
    constructor
    · rintro ⟨k', hk'w, hk'⟩
      by_cases hkk' : k' = k
      · subst hkk'
        have h1 := hk' w hkw.symm
        rw [hpat_ne_k w hkw.symm, hpat_k] at h1
        exact (ParityElectionAction.elect.inj h1).2
      · have h1 := hk' k (Ne.symm hkk')
        rw [hpat_k, hpat_ne_k k' hkk'] at h1
        simpa [ParityElectionAction.bit] using (congrArg ParityElectionAction.bit h1).symm
    · intro hb
      exact ⟨k, hkw, fun m hm => by rw [hpat_ne_k m hm, hpat_k, hb]⟩
  have hno_other (m : Fin 3) (hm : m ≠ w) : isElectionWinner patched m = false := by
    rw [isElectionWinner, decide_eq_false_iff_not]
    rintro ⟨k', _, hk'⟩
    obtain ⟨r, hrk, hrk'⟩ := exists_third_fin3 k k'
    have h1 := hk' r hrk'
    rw [hpat_ne_k r hrk] at h1
    exact hm (ParityElectionAction.elect.inj h1).1.symm
  constructor
  · by_cases hb : b = (a k).bit
    · simp [parityElectionGame, hwin_iff.mpr hb, hb]
    · simp [parityElectionGame, Bool.eq_false_iff.mpr (fun h => hb (hwin_iff.mp h)), hcoop, hb]
  · intro m hm
    simp [parityElectionGame, hno_other m hm, hcoop]

private theorem smartGuessBit_hit_of_isElectionWinner {a : Fin 3 → ParityElectionAction}
    {w i j k : Fin 3} (hw : isElectionWinner a w = true) (hij : i ≠ j) :
    smartGuessBit (a i) (a j) = (a k).bit := by
  rw [isElectionWinner, decide_eq_true_eq] at hw
  obtain ⟨k₀, -, hk₀⟩ := hw
  have hbit (m : Fin 3) : (a m).bit = (a k₀).bit := by
    by_cases hm : m = k₀
    · subst hm
      rfl
    · rw [hk₀ m hm]
      rfl
  have hnotboth : ¬ ((∃ b₁, a i = .coop b₁) ∧ (∃ b₂, a j = .coop b₂)) := by
    rintro ⟨⟨b₁, hi⟩, ⟨b₂, hj⟩⟩
    have hne : i ≠ k₀ ∨ j ≠ k₀ := by
      by_contra h
      push Not at h
      exact hij (h.1.trans h.2.symm)
    rcases hne with hi₀ | hj₀
    · rw [hk₀ i hi₀] at hi
      exact ParityElectionAction.noConfusion hi
    · rw [hk₀ j hj₀] at hj
      exact ParityElectionAction.noConfusion hj
  cases hi : a i <;> cases hj : a j
  · exact absurd ⟨⟨_, hi⟩, ⟨_, hj⟩⟩ hnotboth
  all_goals simp only [smartGuessBit, ← hi, hbit i, hbit k]

private theorem smartGuessBit_hit_of_isEvenCoop {a : Fin 3 → ParityElectionAction}
    {i j k : Fin 3} (hc : isEvenCoop a = true) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    smartGuessBit (a i) (a j) = (a k).bit := by
  cases h0 : a 0 with
  | elect _ _ => simp [isEvenCoop, h0] at hc
  | coop b₀ =>
    cases h1 : a 1 with
    | elect _ _ => simp [isEvenCoop, h0, h1] at hc
    | coop b₁ =>
      cases h2 : a 2 with
      | elect _ _ => simp [isEvenCoop, h0, h1, h2] at hc
      | coop b₂ =>
        simp only [isEvenCoop, h0, h1, h2, Bool.not_eq_true'] at hc
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, smartGuessBit,
            ParityElectionAction.bit] <;>
          (cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all)

/-- Pointwise interim attack gap on every profile `a`: the sum of the three pair-attack values
strictly exceeds twice the total honest payoff by at least `3 / 4`. -/
private theorem pairAttackVal_sum_gap (a : Fin 3 → ParityElectionAction) :
    2 * (∑ m : Fin 3, parityElectionGame.payoff m a) + 3 / 4 ≤
      pairAttackVal 0 1 2 a + pairAttackVal 1 2 0 a + pairAttackVal 2 0 1 a := by
  by_cases hpos : (∃ w : Fin 3, isElectionWinner a w = true) ∨ isEvenCoop a = true
  · have hhit {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
        smartGuessBit (a i) (a j) = (a k).bit := by
      rcases hpos with ⟨w, hw⟩ | hc
      · exact smartGuessBit_hit_of_isElectionWinner hw hij
      · exact smartGuessBit_hit_of_isEvenCoop hc hij hki hkj
    simp only [pairAttackVal,
      hhit (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      hhit (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
      hhit (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide), ↓reduceIte]
    linarith [sum_parityElectionGame_payoff_le a]
  · push Not at hpos
    have hzero (m : Fin 3) : parityElectionGame.payoff m a = 0 := by
      simp [parityElectionGame, Bool.eq_false_iff.mpr (hpos.1 m), Bool.eq_false_iff.mpr hpos.2]
    simp only [hzero, Finset.sum_const_zero, mul_zero, zero_add, pairAttackVal]
    split_ifs <;> norm_num

/-- Shared core impossibility lemma: any nonnegative weight table `w` on
`Fin 3 → ParityElectionAction` that admits no strict-all-gain randomized pair election attack must
vanish identically. -/
private theorem parityElection_weights_eq_zero (w : (Fin 3 → ParityElectionAction) → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (hno : ∀ (i j k : Fin 3), i ≠ j → k ≠ i → k ≠ j → ∀ (p : unitInterval),
      ¬ ((∑ a, w a * parityElectionGame.payoff i a) <
            (p : ℝ) * ∑ a, w a * pairAttackVal i j k a ∧
         (∑ a, w a * parityElectionGame.payoff j a) <
            (1 - (p : ℝ)) * ∑ a, w a * pairAttackVal i j k a))
    (a₀ : Fin 3 → ParityElectionAction) : w a₀ = 0 := by
  by_contra hne
  have hW : 0 < ∑ a, w a := lt_of_lt_of_le (lt_of_le_of_ne (hw a₀) (Ne.symm hne))
    (Finset.single_le_sum (fun a _ => hw a) (Finset.mem_univ a₀))
  let u (m : Fin 3) : ℝ := ∑ a, w a * parityElectionGame.payoff m a
  have hu_nonneg (m : Fin 3) : 0 ≤ u m :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (parityElectionGame_payoff_nonneg m a)
  let M (i j k : Fin 3) : ℝ := ∑ a, w a * pairAttackVal i j k a
  have hgap_sum :
      2 * (u 0 + u 1 + u 2) + (3 / 4 : ℝ) * (∑ a, w a) ≤ M 0 1 2 + M 1 2 0 + M 2 0 1 := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (pairAttackVal_sum_gap a) (hw a)
    simp_rw [Fin.sum_univ_three] at h
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      mul_left_comm (w _) (2 : ℝ)] at h
    linarith
  have hcontra_pair {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
      (hlt : u i + u j < M i j k) : False := by
    have hMpos : 0 < M i j k := by linarith [hu_nonneg i, hu_nonneg j]
    let pVal : ℝ := (u i + (M i j k - u i - u j) / 2) / M i j k
    have hp0 : 0 ≤ pVal := div_nonneg (by linarith [hu_nonneg i, hu_nonneg j]) hMpos.le
    have hp1 : pVal ≤ 1 := (div_le_one hMpos).mpr (by linarith [hu_nonneg i, hu_nonneg j])
    refine hno i j k hij hki hkj ⟨pVal, hp0, hp1⟩ ⟨?_, ?_⟩
    · change u i < pVal * M i j k
      rw [div_mul_cancel₀ _ hMpos.ne']
      linarith
    · change u j < (1 - pVal) * M i j k
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne']
      linarith
  by_cases h01 : u 0 + u 1 < M 0 1 2
  · exact hcontra_pair (by decide) (by decide) (by decide) h01
  · by_cases h12 : u 1 + u 2 < M 1 2 0
    · exact hcontra_pair (by decide) (by decide) (by decide) h12
    · exact hcontra_pair (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
        (by linarith)

private theorem sum_fin4_interimGuess (b₁ : Bool) (aᵢ aⱼ : ParityElectionAction) :
    ∑ idx : Fin 4, ((PMF.uniformOfFintype (Fin 4)) idx).toReal *
        (if interimGuessBit idx aᵢ aⱼ = b₁ then (3 : ℝ) else 0) =
      (3 / 4 : ℝ) + (3 / 2 : ℝ) * if smartGuessBit aᵢ aⱼ = b₁ then 1 else 0 := by
  simp only [Fin.sum_univ_four, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, interimGuessBit]
  by_cases h : smartGuessBit aᵢ aⱼ = b₁ <;> cases b₁ <;> simp [h] <;> norm_num

/-- Shared pair-attack refutation helper: given a `w`-weighted pure-attack correspondence on pair
`{i, j}`, an interim `2`-resilient CE `f` cannot allow `PMF.coin p` + `PMF.uniformOfFintype (Fin 4)`
to strictly beat `u_i` and `u_j` simultaneously. -/
private theorem interimAttack_refutes_pair {S : Fin 3 → Type*} [∀ m, Fintype (S m)]
    (G₀ : PayoffGame (Fin 3) S) (f : Mediator (Fin 3) (fun _ => Unit) S)
    (hf : (Game.ofPayoffGame G₀).IsInterimKResilientCE 2 f)
    (w : (Fin 3 → ParityElectionAction) → ℝ)
    (hhonest : ∀ m : Fin 3,
      ∑ a, w a * parityElectionGame.payoff m a =
        (Game.ofPayoffGame G₀).expectedPayoff f.honestKernel m)
    {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (p : unitInterval)
    (play : Bool → Fin 4 →
      (∀ m : ({i, j} : Finset (Fin 3)), S m.val) → ∀ m : ({i, j} : Finset (Fin 3)), S m.val)
    (hplay : ∀ (chooseI : Bool) (idx : Fin 4) (m : Fin 3),
      (Game.ofPayoffGame G₀).expectedPayoff
          (f.pureInterimKernel {i, j} ⟨fun _ => some (), play chooseI idx⟩) m =
        ∑ a, w a * parityElectionGame.payoff m
          (patchCoalition {i, j}
            (fun _ => .elect (if chooseI then i else j) (interimGuessBit idx (a i) (a j))) a)) :
    ¬ ((∑ a, w a * parityElectionGame.payoff i a) <
          (p : ℝ) * ∑ a, w a * pairAttackVal i j k a ∧
       (∑ a, w a * parityElectionGame.payoff j a) <
          (1 - (p : ℝ)) * ∑ a, w a * pairAttackVal i j k a) := by
  rintro ⟨hlti, hltj⟩
  let dev : InterimCoalitionDev (fun _ => Unit) S {i, j} :=
    { dist := fun _ =>
        (PMF.coin p).bind fun chooseI =>
          (PMF.uniformOfFintype (Fin 4)).map fun idx => ⟨fun _ => some (), play chooseI idx⟩ }
  have hkern_eq :
      f.interimDeviateKernel {i, j} dev =
        fun t => (PMF.coin p).bind fun chooseI =>
          (PMF.uniformOfFintype (Fin 4)).bind fun idx =>
            f.pureInterimKernel {i, j} ⟨fun _ => some (), play chooseI idx⟩ t := by
    funext t
    simp only [Mediator.interimDeviateKernel, dev, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hinner (chooseI : Bool) (m : Fin 3) :
      (Game.ofPayoffGame G₀).expectedPayoff
          (fun t => (PMF.uniformOfFintype (Fin 4)).bind fun idx =>
            f.pureInterimKernel {i, j} ⟨fun _ => some (), play chooseI idx⟩ t) m =
        if m = (if chooseI then i else j) then ∑ a, w a * pairAttackVal i j k a else 0 := by
    have hw' : (if chooseI then i else j) = i ∨ (if chooseI then i else j) = j := by
      cases chooseI <;> simp
    rw [Game.expectedPayoff_bind]
    by_cases hmw : m = (if chooseI then i else j)
    · rw [ite_eq_left hmw, hmw]
      simp_rw [hplay chooseI, fun idx a =>
        (parityElectionGame_patch_elect hij hki hkj hw' (interimGuessBit idx (a i) (a j)) a).1,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_left_comm ((PMF.uniformOfFintype (Fin 4) _).toReal) (w a)]
      rw [← Finset.mul_sum, sum_fin4_interimGuess]
      rfl
    · rw [ite_eq_right hmw]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [hplay chooseI, Finset.sum_eq_zero fun a _ => by
        rw [(parityElectionGame_patch_elect hij hki hkj hw' _ a).2 m hmw, mul_zero], mul_zero]
  refine hf {i, j} ⟨i, Finset.mem_insert_self _ _⟩ Finset.card_le_two dev fun m hm => ?_
  have hmj : m = i ∨ m = j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rw [← hhonest m, hkern_eq, Game.expectedPayoff_bind]
  simp_rw [hinner _ m, Fintype.sum_bool, PMF.coin_apply_toReal]
  rcases hmj with rfl | rfl
  · simpa [hij] using hlti
  · simpa [hij.symm] using hltj

/-- **Non-existence of strict-all-gain `2`-resilient interim CE in `parityElectionGame`**
(library-original separation for the strict-all-gain model; motivated by [DodisRabin2007],
Section 8.4.1, p. 192 & footnote 3, leaving the stronger per-member quantifier open under #7789):
no mediator `f` satisfies `IsInterimKResilientCE 2 f`. Together with
`evenParityUniformCoop_isExAnte2ResilientCE` and
`expectedPayoff_evenParityUniformCoop_parityElectionGame`, this sharply separates strict-all-gain
`2`-resilient ex-ante and interim correlated equilibria. -/
theorem not_exists_isInterim2ResilientCE_parityElectionGame :
    ¬ ∃ f : Mediator (Fin 3) (fun _ => Unit) (fun _ => ParityElectionAction),
        (Game.ofPayoffGame parityElectionGame).IsInterimKResilientCE 2 f := by
  rintro ⟨f, hf⟩
  let σ := f fun _ => some ()
  have hzero := parityElection_weights_eq_zero (fun a => (σ a).toReal)
    (fun _ => ENNReal.toReal_nonneg) fun i j k hij hki hkj p =>
      interimAttack_refutes_pair parityElectionGame f hf (fun a => (σ a).toReal)
        (fun m => (Game.ofPayoffGame_expectedPayoff parityElectionGame f.honestKernel m).symm)
        hij hki hkj p
        (fun chooseI idx sC _ => .elect (if chooseI then i else j)
          (interimGuessBit idx (sC ⟨i, Finset.mem_insert_self _ _⟩)
            (sC ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)))
        (fun chooseI idx m => by
          rw [Game.ofPayoffGame_expectedPayoff, Mediator.sum_pureInterimKernel_mul]
          dsimp only
          rw [patchCoalition_self (s := fun _ : Fin 3 => some ())])
  simpa [hzero] using σ.sum_toReal

/-- Library-original **3-player safe parity-election game** (`Option ParityElectionAction` actions)
witnessing that a strict-all-gain `2`-resilient ex-ante CE can strictly Pareto-dominate every
strict-all-gain `2`-resilient interim CE in a game where strict-all-gain `2`-resilient interim CEs
exist (library-original for the strict-all-gain model; cf. [DodisRabin2007], Section 8.4.1, p. 192
& footnote 3, leaving the stronger per-member quantifier open under #7789): if every player
chooses `some (a j)`, payoffs match `parityElectionGame`; if any player opts out with `none`,
every player receives `0`. -/
@[expose] def safeParityElectionGame :
    PayoffGame (Fin 3) (fun _ => Option ParityElectionAction) where
  payoff i a :=
    match a 0, a 1, a 2 with
    | some a₀, some a₁, some a₂ =>
        parityElectionGame.payoff i fun j =>
          match j with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂
    | _, _, _ => 0

private theorem safeParityElection_payoff_some (i : Fin 3) (a : Fin 3 → ParityElectionAction) :
    safeParityElectionGame.payoff i (fun j => some (a j)) = parityElectionGame.payoff i a := by
  simp only [safeParityElectionGame]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem safeParityElection_payoff_of_none {s : Fin 3 → Option ParityElectionAction}
    (i j : Fin 3) (hj : s j = none) : safeParityElectionGame.payoff i s = 0 := by
  fin_cases j <;> norm_num at hj <;> simp [safeParityElectionGame, hj]

/-- All-`none` is a strict-all-gain `2`-resilient interim correlated equilibrium of
`safeParityElectionGame` (with payoff `0` for every player). -/
theorem none_isInterim2ResilientCE_safeParityElectionGame :
    (Game.ofPayoffGame safeParityElectionGame).IsInterimKResilientCE 2
      (Mediator.ofDist (PMF.pure fun _ => none)) := by
  intro C ⟨i, hi⟩ hC dev hall
  have hlt : C.card < (Finset.univ : Finset (Fin 3)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hle :
      (Game.ofPayoffGame safeParityElectionGame).expectedPayoff
          ((Mediator.ofDist (PMF.pure fun _ => none)).interimDeviateKernel C dev) i ≤
        (Game.ofPayoffGame safeParityElectionGame).expectedPayoff
          (Mediator.ofDist (PMF.pure fun _ => none)).honestKernel i := by
    refine (Game.ofPayoffGame safeParityElectionGame).expectedPayoff_bind_le
      (dev.dist fun _ => ()) _ i fun d _ => ?_
    rw [Game.ofPayoffGame_expectedPayoff, Mediator.sum_pureInterimKernel_mul,
      Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel]
    simp only [Mediator.ofDist]
    rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), PMF.sum_pure_toReal_mul (Finset.mem_univ _)]
    rw [safeParityElection_payoff_of_none i j₀ (patchCoalition_notMem _ (fun _ => none) hj₀)]
    simp [safeParityElectionGame]
  exact hle.not_gt (hall i hi)

/-- Every strict-all-gain `2`-resilient interim correlated equilibrium of `safeParityElectionGame`
gives expected payoff `0` to every player. -/
theorem expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityElectionGame
    {f : Mediator (Fin 3) (fun _ => Unit) (fun _ => Option ParityElectionAction)}
    (hf : (Game.ofPayoffGame safeParityElectionGame).IsInterimKResilientCE 2 f) (i : Fin 3) :
    (Game.ofPayoffGame safeParityElectionGame).expectedPayoff f.honestKernel i = 0 := by
  let σ := f fun _ => some ()
  let embed (a : Fin 3 → ParityElectionAction) (m : Fin 3) : Option ParityElectionAction :=
    some (a m)
  let w (a : Fin 3 → ParityElectionAction) : ℝ := (σ (embed a)).toReal
  have restrict (m : Fin 3)
      (d : (Fin 3 → ParityElectionAction) → Fin 3 → ParityElectionAction)
      (D : (Fin 3 → Option ParityElectionAction) → Fin 3 → Option ParityElectionAction)
      (hon : ∀ a, D (embed a) = embed (d a))
      (hoff : ∀ s r, s r = none → ∃ r', D s r' = none) :
      ∑ a, w a * parityElectionGame.payoff m (d a) =
        ∑ s, (σ s).toReal * safeParityElectionGame.payoff m (D s) := by
    apply Fintype.sum_of_injective embed
      (fun a b h => funext fun r => Option.some.inj (congrFun h r))
    · intro s hs
      have habstain : ∃ r, s r = none := by
        by_contra! hall
        exact hs ⟨fun r => (s r).getD (.coop false),
          funext fun r => Option.getD_of_ne_none (hall r) (.coop false)⟩
      obtain ⟨r, hr⟩ := habstain
      obtain ⟨r', hr'⟩ := hoff s r hr
      rw [safeParityElection_payoff_of_none m r' hr', mul_zero]
    · intro a
      rw [hon, safeParityElection_payoff_some]
  have honest (m : Fin 3) :
      ∑ a, w a * parityElectionGame.payoff m a =
        (Game.ofPayoffGame safeParityElectionGame).expectedPayoff f.honestKernel m := by
    rw [Game.ofPayoffGame_expectedPayoff, Mediator.honestKernel]
    exact restrict m id id (fun _ => rfl) (fun _ r hr => ⟨r, hr⟩)
  let safePlay (u v : Fin 3) (chooseU : Bool) (idx : Fin 4)
      (sC : ∀ m : ({u, v} : Finset (Fin 3)), Option ParityElectionAction)
      (_ : ({u, v} : Finset (Fin 3))) : Option ParityElectionAction :=
    match sC ⟨u, Finset.mem_insert_self _ _⟩,
          sC ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ with
    | some aᵤ, some aᵥ =>
        some (.elect (if chooseU then u else v) (interimGuessBit idx aᵤ aᵥ))
    | _, _ => none
  have hzero := parityElection_weights_eq_zero w (fun _ => ENNReal.toReal_nonneg)
    fun u v k huv hku hkv p =>
      interimAttack_refutes_pair safeParityElectionGame f hf w honest huv hku hkv p (safePlay u v)
        fun chooseU idx m => by
          rw [Game.ofPayoffGame_expectedPayoff, Mediator.sum_pureInterimKernel_mul]
          dsimp only
          rw [patchCoalition_self (s := fun _ : Fin 3 => some ())]
          symm
          refine restrict m _ _ (fun a => ?_) (fun s r hr => ?_)
          · funext r
            by_cases hr : r ∈ ({u, v} : Finset (Fin 3)) <;>
              simp [patchCoalition, embed, safePlay, hr]
          · by_cases hrC : r ∈ ({u, v} : Finset (Fin 3))
            · refine ⟨u, ?_⟩
              rw [patchCoalition_mem _ _ (Finset.mem_insert_self u {v})]
              rw [Finset.mem_insert, Finset.mem_singleton] at hrC
              rcases hrC with rfl | rfl
              · simp [safePlay, hr]
              · cases s u <;> simp [safePlay, hr]
            · exact ⟨r, by rw [patchCoalition_notMem _ _ hrC, hr]⟩
  exact (honest i).symm.trans (by simp [hzero])

/-- In `safeParityElectionGame`, lifting `evenParityUniformCoop` via `Option.some` gives a
strict-all-gain `2`-resilient ex-ante correlated equilibrium with payoff `1` for every player.
Together with `expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityElectionGame`, this gives
library-original strict Pareto dominance over every strict-all-gain `2`-resilient interim
correlated equilibrium. -/
theorem evenParityUniformSomeCoop_isExAnte2ResilientCE_safeParityElectionGame :
    (Game.ofPayoffGame safeParityElectionGame).IsExAnteKResilientCE 2
      (Mediator.ofDist (evenParityUniformCoop.map fun a j => some (a j))) ∧
    ∀ i : Fin 3,
      (Game.ofPayoffGame safeParityElectionGame).expectedPayoff
        (Mediator.ofDist (evenParityUniformCoop.map fun a j => some (a j))).honestKernel i =
        1 := by
  let σSafe := evenParityUniformCoop.map fun a j => some (a j)
  have hhonest (i : Fin 3) :
      (Game.ofPayoffGame safeParityElectionGame).expectedPayoff
        (Mediator.ofDist σSafe).honestKernel i = 1 := by
    rw [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel, PMF.sum_map_mul]
    simp_rw [safeParityElection_payoff_some]
    simpa [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel] using
      expectedPayoff_evenParityUniformCoop_parityElectionGame i
  refine ⟨isExAnte2ResilientCE_of_pure_sum_le safeParityElectionGame σSafe hhonest
    fun C hCne hC d => ?_, hhonest⟩
  let projPure : PureExAnteDev (fun _ => Unit) (fun _ => ParityElectionAction) C :=
    { report := fun _ => some ()
      switch := fun j a => (d.switch j (some a)).getD (.coop false) }
  have hpure_le (m : Fin 3) :
      (Game.ofPayoffGame safeParityElectionGame).expectedPayoff
          ((Mediator.ofDist σSafe).pureExAnteKernel C d) m ≤
        (Game.ofPayoffGame parityElectionGame).expectedPayoff
          ((Mediator.ofDist evenParityUniformCoop).pureExAnteKernel C projPure) m := by
    rw [Game.ofPayoffGame_expectedPayoff, Game.ofPayoffGame_expectedPayoff,
      Mediator.pureExAnteKernel, Mediator.pureExAnteKernel,
      Mediator.sum_pureInterimKernel_mul, Mediator.sum_pureInterimKernel_mul]
    simp only [Mediator.ofDist, PureExAnteDev.toInterim, σSafe]
    rw [PMF.sum_map_mul]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases habstain : ∃ j : C, d.switch j (some (a j.val)) = none
    · obtain ⟨j, hj⟩ := habstain
      rw [safeParityElection_payoff_of_none m j.val (by rw [patchCoalition_mem _ _ j.property, hj])]
      exact parityElectionGame_payoff_nonneg m _
    · have hsome (j : C) := Option.getD_of_ne_none (fun hj => habstain ⟨j, hj⟩) (.coop false)
      have heq :
          patchCoalition C (fun j : C => d.switch j (some (a j.val))) (fun j => some (a j)) =
            fun j =>
              some (patchCoalition C (fun r : C => projPure.switch r (a r.val)) a j) := by
        funext j
        by_cases hj : j ∈ C <;> simp [patchCoalition, projPure, hj, hsome]
      rw [heq, safeParityElection_payoff_some]
  exact (Finset.sum_le_sum fun m _ => hpure_le m).trans
    (pureExAnte_sum_le_parityElectionGame hCne hC projPure)

end Separation

end Cslib.GameTheory.Bayesian
