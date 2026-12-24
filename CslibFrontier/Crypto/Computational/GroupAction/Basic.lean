/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Hard homogeneous spaces and cryptographic group-action assumptions

A **hard homogeneous space** (algebraic core: a principal homogeneous space, or regular
commutative group action; [Smith2018], Section 8, Definition 3, p. 14; [DAlconzo2022], Section
1.1.1, Definition 1, pp. 2–3) is a finite abelian group `G` (written additively) acting freely and
transitively on a finite set `X` with a distinguished base element `base : X`. Regularity implies
that for every `x : X`, the orbit map `g ↦ act g x` is a bijection `G ≃ X`, giving a unique
displacement `diff x y : G` with `act (diff x y) x = y` and exact transport of the uniform
distribution from `G` to `X`.

An asymptotic **effective group action family** (`GroupActionFamily`, following [DAlconzo2022],
Section 1.1.1, Definition 2, p. 3; [GalbraithPannySmithVercauteren2021], Section 2, Definition 1,
p. 2; and [Zhandry2025], Section 2.3, pp. 16–18) indexes a family of hard homogeneous spaces by
public parameters `d : Desc`, with canonical bit-string encodings `encGroup d` and `encElem d`,
polynomial-time group operations (`zeroWord`, `addWord`, `negWord`) and action evaluation
(`evalActWord`), and a uniform strict-PPT near-uniform group sampler `sampleGroup n d` within
negligible statistical distance `sampleErr n` of `PMF.uniformOfFintype (Group d)`.

Over a `GroupActionFamily` and a setup law `setup : ℕ → PMF F.Desc`, we formalize the three
canonical hardness assumptions ([Zhandry2025], Section 2.3, Assumptions 2.4–2.6, p. 18;
[Smith2018], Section 9, Definitions 4–5, p. 15; [DAlconzo2022], Section 1.1.2, Definition 3,
p. 4, and Section 2.1, Definition 12, p. 7; [CastryckHoubenVercauterenWesolowski2022], Section 1,
p. 1) against classical uniform strict-PPT adversaries (`IsPPTOn`):

* **`Vectorization` (GAIP)**: given `(n, d, a ★ x₀)`, recover `a' : F.Group d` with
  `a' ★ x₀ = a ★ x₀` (equivalently `a' = a` by freeness).
* **`GACDH` (Parallelization / GA-CDH)**: given `(n, d, a ★ x₀, b ★ x₀)`, compute `(a + b) ★ x₀`.
* **`GADDH` (GA-DDH)**: distinguish `(n, d, a ★ x₀, b ★ x₀, (a + b) ★ x₀)` from
  `(n, d, a ★ x₀, b ★ x₀, c ★ x₀)` for independent uniform `a, b, c : F.Group d`.

We prove the reduction hierarchy `GADDH ⇒ GACDH ⇒ Vectorization` with explicit uniform strict-PPT
certificates (`isPPT_vecToGACDH`, `isPPT_gaCDHToGADDH`), concrete fixed-space and family bounds,
and asymptotic theorems (`GACDH.vectorization`, `GADDH.gaCDH`, `GADDH.vectorization`).

To witness non-vacuity and negative attacks, we construct the trivial additive translation family
`zmodTranslationFamily` on `ZMod q` (for positive `q : ℕ+`, where `act g x = g + x` and
`base = 0`), proving explicit PPT attacks achieving `succProbability = 1` for `Vectorization` and
`GACDH` and exact `advantage = 1 - 1 / q` for `GADDH`, alongside fixed-parameter refutations for
arbitrary `GroupActionFamily` instances and dummy-adversary witnesses with success
probability `< 1`.

## Main definitions

* `Cslib.Crypto.HardHomogeneousSpace`: finite regular commutative group action with base point.
* `Cslib.Crypto.HardHomogeneousSpace.diff`: unique displacement `diff x y : G` mapping `x` to `y`.
* `Cslib.Crypto.HardHomogeneousSpace.vecExperiment`, `gaCDHExperiment`, `gaDDHRealExperiment`,
  `gaDDHRandomExperiment`: fixed-space vectorization, parallelization, and GA-DDH experiments.
* `Cslib.Crypto.GroupActionFamily`: effective family of hard homogeneous spaces with PPT group
  arithmetic, action evaluation, and near-uniform group sampling.
* `Cslib.Crypto.GroupActionFamily.VecInput`, `GACDHInput`, `GADDHInput`: documented adversary
  input structures with `enc_structure` encodings.
* `Cslib.Crypto.GroupActionFamily.Vectorization`, `GACDH`, `GADDH`: asymptotic hardness
  assumptions.
* `Cslib.Crypto.GroupActionFamily.vecToGACDH`, `gaCDHToGADDH`: explicit PPT reductions.
* `Cslib.Crypto.zmodTranslationFamily`: concrete trivial `ZMod q` additive translation family.

## Main results

* `Cslib.Crypto.HardHomogeneousSpace.existsUnique_act`,
  `Cslib.Crypto.HardHomogeneousSpace.map_act_uniformOfFintype`: regularity and uniform transport.
* `Cslib.Crypto.HardHomogeneousSpace.vecAdvantage_le_gaCDHAdvantage_vecToGACDH`,
  `Cslib.Crypto.HardHomogeneousSpace.probability_gaDDHRandomExperiment_gaCDHToGADDH_le`,
  `Cslib.Crypto.HardHomogeneousSpace.gaCDHAdvantage_le_gaDDHAdvantage_add`: concrete reduction
  bounds.
* `Cslib.Crypto.GroupActionFamily.isPPT_vecToGACDH`, `GACDH.vectorization`,
  `isPPT_gaCDHToGADDH`, `GADDH.gaCDH`, `GADDH.vectorization`: asymptotic hierarchy reductions.
* `Cslib.Crypto.GroupActionFamily.not_vectorization_const`, `not_gaCDH_const`, `not_gaDDH_const`:
  fixed-parameter refutations for any family.
* `Cslib.Crypto.not_vectorization_zmodTranslationFamily`,
  `not_gaCDH_zmodTranslationFamily`, `not_gaDDH_zmodTranslationFamily`: explicit PPT attacks on
  `zmodTranslationFamily` with `succProbability = 1` and `advantage = 1 - 1 / q`.

## References

* [M. Zhandry, *Quantum Money from Abelian Group Actions*][Zhandry2025], arXiv:2307.12120v5,
  Section 2.3 (Assumptions 2.4–2.6, pp. 16–18).
* [B. Smith, *Pre- and Post-Quantum Diffie–Hellman from Groups, Actions, and Isogenies*][Smith2018],
  arXiv:1809.04803v3, Sections 8–11 (Definitions 3–6, pp. 14–18).
* [G. D'Alconzo, *A Note on the Hardness of Problems from Cryptographic Group
  Actions*][DAlconzo2022], arXiv:2202.13810v1, Sections 1.1 and 2.1 (Definitions 1–3 and 12,
  pp. 2–4 and 7).
* [S. Galbraith, L. Panny, B. Smith, F. Vercauteren, *Quantum Equivalence of the DLP and CDHP for
  Group Actions*][GalbraithPannySmithVercauteren2021], arXiv:1812.09116v2, Section 2 (Definition 1,
  p. 2).
* [W. Castryck, M. Houben, F. Vercauteren, B. Wesolowski, *On the Decisional Diffie–Hellman
  Problem for Class Group Actions on Oriented Elliptic
  Curves*][CastryckHoubenVercauterenWesolowski2022], arXiv:2210.01160v1, Section 1 (pp. 1–2).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Hard homogeneous spaces (fixed finite regular commutative group action) -/

/-- A hard homogeneous space (algebraic core: a principal homogeneous space, or regular
commutative group action; [Smith2018], Section 8, Definition 3, p. 14; [DAlconzo2022], Section
1.1.1, Definition 1, pp. 2–3): a finite abelian group `G` acting freely and transitively on a finite
set `X` with a distinguished base element `base : X`. -/
structure HardHomogeneousSpace (G X : Type) [AddCommGroup G] [Fintype G] [Fintype X] where
  /-- The group action `(g, x) ↦ act g x` of `G` on `X`. -/
  act : G → X → X
  /-- The distinguished base element `x₀ ∈ X`. -/
  base : X
  /-- Identity axiom: `0 ★ x = x`. -/
  zero_act : ∀ x, act 0 x = x
  /-- Compatibility axiom: `(g + h) ★ x = g ★ (h ★ x)`. -/
  add_act : ∀ g h x, act (g + h) x = act g (act h x)
  /-- Transitivity: every pair `(x, y)` in `X` is connected by some `g ∈ G`. -/
  transitive : ∀ x y, ∃ g, act g x = y
  /-- Freeness: only the identity `0 ∈ G` fixes any point of `X`. -/
  free : ∀ g x, act g x = x → g = 0

namespace HardHomogeneousSpace

variable {G X : Type} [AddCommGroup G] [Fintype G] [Fintype X] (H : HardHomogeneousSpace G X)

attribute [simp, scoped grind =] HardHomogeneousSpace.zero_act HardHomogeneousSpace.add_act

include H in
/-- `X` is nonempty because it has the distinguished base element `H.base`. -/
theorem nonempty_set : Nonempty X := ⟨H.base⟩

/-- Because `G` is abelian, the action is commutative: `g ★ (h ★ x) = h ★ (g ★ x)`. -/
theorem act_comm (g h : G) (x : X) : H.act g (H.act h x) = H.act h (H.act g x) := by
  rw [← H.add_act, add_comm, H.add_act]

/-- Acting by `-g` cancels acting by `g`. -/
@[simp, scoped grind =]
theorem neg_act_act (g : G) (x : X) : H.act (-g) (H.act g x) = x := by
  rw [← H.add_act, neg_add_cancel, H.zero_act]

/-- Acting by `g` cancels acting by `-g`. -/
@[simp, scoped grind =]
theorem act_neg_act (g : G) (x : X) : H.act g (H.act (-g) x) = x := by
  rw [← H.add_act, add_neg_cancel, H.zero_act]

/-- Acting by `g - h` on `h ★ x` yields `g ★ x`. -/
@[simp, scoped grind =]
theorem sub_act_act (g h : G) (x : X) : H.act (g - h) (H.act h x) = H.act g x := by
  rw [← H.add_act, sub_add_cancel]

/-- For every fixed `x : X`, the orbit map `g ↦ g ★ x` is injective. -/
theorem act_left_injective (x : X) : Function.Injective fun g => H.act g x := by
  intro g h hgh
  dsimp only at hgh
  have h0 : H.act (g - h) x = x := by
    rw [sub_eq_add_neg, H.add_act, H.act_comm, hgh, H.neg_act_act]
  exact sub_eq_zero.mp (H.free (g - h) x h0)

/-- For every fixed `x : X`, `g ★ x = h ★ x ↔ g = h`. -/
@[simp, scoped grind =]
theorem act_left_inj (x : X) {g h : G} : H.act g x = H.act h x ↔ g = h :=
  (H.act_left_injective x).eq_iff

/-- For every fixed `x : X`, the orbit map `g ↦ g ★ x` is surjective. -/
theorem act_left_surjective (x : X) : Function.Surjective fun g => H.act g x :=
  fun y => H.transitive x y

/-- For every fixed `x : X`, the orbit map `g ↦ g ★ x` is a bijection `G → X`. -/
theorem act_left_bijective (x : X) : Function.Bijective fun g => H.act g x :=
  ⟨H.act_left_injective x, H.act_left_surjective x⟩

/-- For every `g : G`, the permutation `x ↦ g ★ x` is injective. -/
theorem act_right_injective (g : G) : Function.Injective (H.act g) := by
  intro x y hxy
  have := congrArg (H.act (-g)) hxy
  simpa only [H.neg_act_act] using this

/-- For every `g : G`, `g ★ x = g ★ y ↔ x = y`. -/
@[simp, scoped grind =]
theorem act_right_inj (g : G) {x y : X} : H.act g x = H.act g y ↔ x = y :=
  (H.act_right_injective g).eq_iff

/-- For every `g : G`, the map `x ↦ g ★ x` is a bijection `X → X`. -/
theorem act_right_bijective (g : G) : Function.Bijective (H.act g) :=
  ⟨H.act_right_injective g, fun y => ⟨H.act (-g) y, H.act_neg_act g y⟩⟩

/-- Regularity: for every `x, y : X`, there is a unique `g : G` such that `g ★ x = y`. -/
theorem existsUnique_act (x y : X) : ∃! g : G, H.act g x = y := by
  obtain ⟨g, hg⟩ := H.transitive x y
  exact ⟨g, hg, fun g' hg' => (H.act_left_inj x).mp (hg'.trans hg.symm)⟩

/-- The equivalence `G ≃ X` given by acting on a fixed point `x : X`. -/
noncomputable def equivOfPoint (x : X) : G ≃ X :=
  Equiv.ofBijective (fun g => H.act g x) (H.act_left_bijective x)

/-- Evaluation of `equivOfPoint x` is `H.act · x`. -/
@[simp, scoped grind =]
theorem equivOfPoint_apply (x : X) (g : G) : H.equivOfPoint x g = H.act g x := by
  unfold equivOfPoint; rfl

include H in
/-- The group `G` and set `X` have the same cardinality. -/
theorem card_eq : Fintype.card G = Fintype.card X :=
  Fintype.card_congr (H.equivOfPoint H.base)

/-- Canonical difference `diff x y : G` ([DAlconzo2022], Section 1.1.1, p. 3): the unique group
element sending `x` to `y`. -/
noncomputable def diff (x y : X) : G :=
  (H.equivOfPoint x).symm y

/-- `H.diff x y` maps `x` to `y`. -/
@[simp, scoped grind =]
theorem act_diff (x y : X) : H.act (H.diff x y) x = y :=
  (H.equivOfPoint x).apply_symm_apply y

/-- The difference from `x` to `g ★ x` is `g`. -/
@[simp, scoped grind =]
theorem diff_act_self (g : G) (x : X) : H.diff x (H.act g x) = g :=
  (H.equivOfPoint x).symm_apply_apply g

/-- The difference from `x` to itself is `0`. -/
@[simp, scoped grind =]
theorem diff_self (x : X) : H.diff x x = 0 := by
  simpa only [H.zero_act] using H.diff_act_self 0 x

/-- The difference from `g ★ x` to `h ★ x` is `h - g`. -/
@[simp, scoped grind =]
theorem diff_act_act (g h : G) (x : X) : H.diff (H.act g x) (H.act h x) = h - g :=
  (H.act_left_inj (H.act g x)).mp (by rw [H.act_diff, H.sub_act_act])

/-- Reversing endpoints negates the difference. -/
theorem diff_swap (x y : X) : H.diff y x = -H.diff x y := by
  refine (H.act_left_inj y).mp ?_
  rw [H.act_diff]
  calc
    x = H.act (-H.diff x y) (H.act (H.diff x y) x) := (H.neg_act_act _ _).symm
    _ = H.act (-H.diff x y) y := by rw [H.act_diff]

/-- Cocycle identity: `diff y z + diff x y = diff x z`. -/
theorem diff_add_diff (x y z : X) : H.diff y z + H.diff x y = H.diff x z :=
  (H.act_left_inj x).mp (by rw [H.add_act, H.act_diff, H.act_diff, H.act_diff])

/-- **Uniform transport**: acting on any fixed `x : X` by a uniform `g ← G` produces the exact
uniform distribution on `X`. -/
theorem map_act_uniformOfFintype [Nonempty X] (x : X) :
    (PMF.uniformOfFintype G).map (fun g => H.act g x) = PMF.uniformOfFintype X :=
  PMF.uniformOfFintype_map_equiv (H.equivOfPoint x)

/-- Binding a continuation after `g ↦ g ★ x` for uniform `g ← G` equals binding over uniform
`y ← X`. -/
theorem bind_act_uniformOfFintype [Nonempty X] {α : Type*} (x : X) (f : X → PMF α) :
    (PMF.uniformOfFintype G).bind (fun g => f (H.act g x)) =
      (PMF.uniformOfFintype X).bind f :=
  PMF.uniformOfFintype_bind_bijective (H.act_left_bijective x) fun _ => rfl

/-- Acting by any fixed `g : G` preserves `PMF.uniformOfFintype X`. -/
theorem map_act_fixed_uniformOfFintype [Nonempty X] (g : G) :
    (PMF.uniformOfFintype X).map (H.act g) = PMF.uniformOfFintype X :=
  PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (H.act g) (H.act_right_bijective g))

/-! ### Fixed-space cryptographic experiments and concrete reductions -/

section FixedGADDH

/-- Fixed-space real GA-DDH experiment ([Zhandry2025], Assumption 2.6, p. 18): sample uniform
`a, b ← G` and run `D` on `(a ★ base, b ★ base, (a + b) ★ base)`. -/
@[expose] noncomputable def gaDDHRealExperiment (D : X → X → X → ProbComp Bool) : Experiment := do
  let a ← $ᵗ G
  let b ← $ᵗ G
  D (H.act a H.base) (H.act b H.base) (H.act (a + b) H.base)

/-- Fixed-space random GA-DDH experiment ([Zhandry2025], Assumption 2.6, p. 18): sample independent
uniform `a, b, c ← G` and run `D` on `(a ★ base, b ★ base, c ★ base)`. -/
@[expose] noncomputable def gaDDHRandomExperiment (D : X → X → X → ProbComp Bool) : Experiment := do
  let a ← $ᵗ G
  let b ← $ᵗ G
  let c ← $ᵗ G
  D (H.act a H.base) (H.act b H.base) (H.act c H.base)

/-- Law of `gaDDHRealExperiment` at the `PMF` level. -/
theorem eval_gaDDHRealExperiment (D : X → X → X → ProbComp Bool) :
    ProbComp.eval (H.gaDDHRealExperiment D) =
      (PMF.uniformOfFintype G).bind fun a =>
        (PMF.uniformOfFintype G).bind fun b =>
          ProbComp.eval (D (H.act a H.base) (H.act b H.base) (H.act (a + b) H.base)) := by
  simp only [gaDDHRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Law of `gaDDHRandomExperiment` at the `PMF` level. -/
theorem eval_gaDDHRandomExperiment (D : X → X → X → ProbComp Bool) :
    ProbComp.eval (H.gaDDHRandomExperiment D) =
      (PMF.uniformOfFintype G).bind fun a =>
        (PMF.uniformOfFintype G).bind fun b =>
          (PMF.uniformOfFintype G).bind fun c =>
            ProbComp.eval (D (H.act a H.base) (H.act b H.base) (H.act c H.base)) := by
  simp only [gaDDHRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

end FixedGADDH

section FixedExperiments

variable [DecidableEq X]

/-- Fixed-space vectorization (GAIP) experiment ([Zhandry2025], Assumption 2.4, p. 18;
[DAlconzo2022], Definition 3, p. 4): sample uniform `a ← G`, give `A` the element `a ★ base`, and
accept when `A`'s output `a'` satisfies `a' ★ base = a ★ base` (equivalently `a' = a`). -/
@[expose] noncomputable def vecExperiment (A : X → ProbComp G) : Experiment := do
  let a ← $ᵗ G
  let a' ← A (H.act a H.base)
  return decide (H.act a' H.base = H.act a H.base)

/-- By freeness, `vecExperiment` accepts iff the adversary outputs the exact acting element `a`. -/
theorem eval_vecExperiment [DecidableEq G] (A : X → ProbComp G) :
    ProbComp.eval (H.vecExperiment A) =
      (PMF.uniformOfFintype G).bind fun a =>
        (ProbComp.eval (A (H.act a H.base))).map fun a' => decide (a' = a) := by
  simp only [vecExperiment, H.act_left_inj, ProbComp.eval_uniform, pmf_norm, PMF.map]

/-- Fixed-space parallelization (GA-CDH) experiment ([Zhandry2025], Assumption 2.5, p. 18;
[Smith2018], Definition 5, p. 15): sample uniform `a, b ← G`, give `A` the elements `a ★ base` and
`b ★ base`, and accept when `A` outputs `(a + b) ★ base`. -/
@[expose] noncomputable def gaCDHExperiment (A : X → X → ProbComp X) : Experiment := do
  let a ← $ᵗ G
  let b ← $ᵗ G
  let z ← A (H.act a H.base) (H.act b H.base)
  return decide (z = H.act (a + b) H.base)

/-- Fixed-space reduction from vectorization to parallelization ([Smith2018], Section 11, p. 18):
given `(u, v)`, run the vectorization adversary `A` on `u` to obtain `a'` and output `a' ★ v`. -/
@[expose] def vecToGACDH (A : X → ProbComp G) (u v : X) : ProbComp X := do
  let a' ← A u
  return H.act a' v

/-- Fixed-space reduction from parallelization to GA-DDH: given `(u, v, w)`, run `A u v` and check
whether its output equals `w`. -/
@[expose] def gaCDHToGADDH (A : X → X → ProbComp X) (u v w : X) : ProbComp Bool := do
  let z ← A u v
  return decide (z = w)

/-- **Concrete Vectorization-to-GA-CDH bound**: whenever `A` recovers `a` from `a ★ base`,
`vecToGACDH A` computes `a ★ (b ★ base) = (a + b) ★ base`. -/
theorem vecAdvantage_le_gaCDHAdvantage_vecToGACDH (A : X → ProbComp G) :
    Experiment.succProbability (H.vecExperiment A) ≤
      Experiment.succProbability (H.gaCDHExperiment (H.vecToGACDH A)) := by
  classical
  simp only [Experiment.succProbability, vecExperiment, gaCDHExperiment, vecToGACDH, H.act_left_inj,
    ProbComp.eval_uniform, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun a _ => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype G) (PMF.bind _ _)]
  refine Game.succProbability_bind_mono_on_support _ fun b _ =>
    Game.succProbability_bind_mono_on_support _ fun a' _ => ?_
  by_cases h : a' = a
  · simp [Game.succProbability, h, H.add_act]
  · simp [Game.succProbability, h]

/-- In the real GA-DDH world, `gaCDHToGADDH A` runs `gaCDHExperiment A`. -/
@[simp] theorem gaDDHRealExperiment_gaCDHToGADDH (A : X → X → ProbComp X) :
    H.gaDDHRealExperiment (gaCDHToGADDH A) = H.gaCDHExperiment A := rfl

/-- In the random GA-DDH world, `gaCDHToGADDH A` accepts with probability at most `1 / |G|`: the
independent `c ★ base` matches `A`'s output for at most one `c ∈ G`. -/
theorem probability_gaDDHRandomExperiment_gaCDHToGADDH_le (A : X → X → ProbComp X) :
    Pr[H.gaDDHRandomExperiment (gaCDHToGADDH A)] ≤ 1 / Fintype.card G := by
  have hle : ProbComp.eval (H.gaDDHRandomExperiment (gaCDHToGADDH A)) true ≤
      (Fintype.card G : ℝ≥0∞)⁻¹ := by
    simp only [gaDDHRandomExperiment, gaCDHToGADDH, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    refine PMF.bind_apply_le_on_support _ fun a _ => ?_
    refine PMF.bind_apply_le_on_support _ fun b _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun z _ => ?_
    exact PMF.uniformOfFintype_bind_pure_apply_true_le fun c hc c' hc' =>
      H.act_left_injective H.base ((of_decide_eq_true hc).symm.trans (of_decide_eq_true hc'))
  have hne : (Fintype.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfin : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne
  change (ProbComp.eval _ true).toReal ≤ 1 / Fintype.card G
  ennreal_to_real at hle
  simpa only [one_div] using hle

/-- **Concrete GA-CDH-to-GA-DDH bound**: any parallelization adversary's success probability is at
most the GA-DDH advantage of `gaCDHToGADDH A` plus `1 / |G|`. -/
theorem gaCDHAdvantage_le_gaDDHAdvantage_add (A : X → X → ProbComp X) :
    Experiment.succProbability (H.gaCDHExperiment A) ≤
      Experiment.advantage (H.gaDDHRealExperiment (gaCDHToGADDH A))
        (H.gaDDHRandomExperiment (gaCDHToGADDH A)) + 1 / Fintype.card G := by
  have hsub : (Experiment.succProbability (H.gaCDHExperiment A) : ℝ) - 1 / Fintype.card G ≤
      Experiment.advantage (H.gaDDHRealExperiment (gaCDHToGADDH A))
        (H.gaDDHRandomExperiment (gaCDHToGADDH A)) :=
    Game.sub_le_coe_advantage_of_le (g₁ := ProbComp.eval (H.gaDDHRealExperiment (gaCDHToGADDH A)))
      le_rfl (H.probability_gaDDHRandomExperiment_gaCDHToGADDH_le A)
  rw [← NNReal.coe_le_coe]
  cast_linarith

end FixedExperiments

end HardHomogeneousSpace

/-! ### Asymptotic effective group action families -/

/-- An asymptotic effective group action family ([DAlconzo2022], Section 1.1.1, Definition 2, p. 3;
[GalbraithPannySmithVercauteren2021], Section 2, Definition 1, p. 2; [Zhandry2025], Section 2.3,
pp. 16–18): a family of finite regular commutative group actions indexed by public parameters
`d : Desc`, with canonical bit-string encodings, polynomial-time group arithmetic and action
evaluation, and a uniform strict-PPT near-uniform group sampler `sampleGroup n d`. -/
structure GroupActionFamily where
  /-- Public parameters selecting the group, set, and regular action within the family. -/
  Desc : Type
  /-- Bit-string encoding of public parameters. -/
  encDesc : Desc ↪ List Bool
  /-- The finite abelian acting group for parameters `d`. -/
  Group : Desc → Type
  /-- Abelian group structure on `Group d`. -/
  [addCommGroup : ∀ d, AddCommGroup (Group d)]
  /-- Finiteness of `Group d`. -/
  [fintypeGroup : ∀ d, Fintype (Group d)]
  /-- The finite set acted upon for parameters `d`. -/
  Elem : Desc → Type
  /-- Finiteness of `Elem d`. -/
  [fintypeElem : ∀ d, Fintype (Elem d)]
  /-- The hard homogeneous space structure on `(Group d, Elem d)`. -/
  space : ∀ d, HardHomogeneousSpace (Group d) (Elem d)
  /-- Canonical bit-string encoding of group elements. -/
  encGroup : ∀ d, Group d ↪ List Bool
  /-- Canonical bit-string encoding of set elements. -/
  encElem : ∀ d, Elem d ↪ List Bool
  /-- Word-level group identity `0 ∈ Group d`. -/
  zeroWord : Desc → List Bool
  /-- `zeroWord d` encodes `0 : Group d`. -/
  zeroWord_eq : ∀ d, zeroWord d = encGroup d 0
  /-- Word-level distinguished base element `base ∈ Elem d`. -/
  baseWord : Desc → List Bool
  /-- `baseWord d` encodes `(space d).base`. -/
  baseWord_eq : ∀ d, baseWord d = encElem d (space d).base
  /-- Word-level group addition. -/
  addWord : Desc × List Bool × List Bool → List Bool
  /-- `addWord` computes addition on encoded group elements. -/
  addWord_encode : ∀ d g h, addWord (d, encGroup d g, encGroup d h) = encGroup d (g + h)
  /-- Word-level group negation. -/
  negWord : Desc × List Bool → List Bool
  /-- `negWord` computes negation on encoded group elements. -/
  negWord_encode : ∀ d g, negWord (d, encGroup d g) = encGroup d (-g)
  /-- Word-level group action evaluation. -/
  evalActWord : Desc × List Bool × List Bool → List Bool
  /-- `evalActWord` computes the group action on encoded inputs. -/
  evalActWord_encode : ∀ d g x,
    evalActWord (d, encGroup d g, encElem d x) = encElem d ((space d).act g x)
  /-- `zeroWord` is computable in polynomial time. -/
  computableInPolyTime_zeroWord : ComputableInPolyTime zeroWord encDesc encBits
  /-- `baseWord` is computable in polynomial time. -/
  computableInPolyTime_baseWord : ComputableInPolyTime baseWord encDesc encBits
  /-- `addWord` is computable in polynomial time. -/
  computableInPolyTime_addWord :
    ComputableInPolyTime addWord (encProd encDesc (encProd encBits encBits)) encBits
  /-- `negWord` is computable in polynomial time. -/
  computableInPolyTime_negWord :
    ComputableInPolyTime negWord (encProd encDesc encBits) encBits
  /-- `evalActWord` is computable in polynomial time. -/
  computableInPolyTime_evalActWord :
    ComputableInPolyTime evalActWord (encProd encDesc (encProd encBits encBits)) encBits
  /-- Fair-coin `ProbComp` sampler for near-uniform elements of `Group d` at parameter `n`. -/
  sampleGroup : ℕ → (d : Desc) → ProbComp (Group d)
  /-- Statistical closeness bound of `sampleGroup n d` relative to uniform on `Group d`. -/
  sampleErr : ℕ → ℝ≥0
  /-- `sampleErr` is negligible in the security parameter `n`. -/
  negligible_sampleErr : Negligible sampleErr
  /-- `sampleGroup n d` is within statistical distance `sampleErr n` of uniform on `Group d`. -/
  closeTo_sampleGroup : ∀ n d,
    CloseTo (ProbComp.eval (sampleGroup n d)) (PMF.uniformOfFintype (Group d)) (sampleErr n)
  /-- `sampleGroup` is uniform strict PPT on `(1ⁿ, d)`. -/
  isPPTOn_sampleGroup :
    IsPPTOn (encProd encUnary encDesc) encBits fun p =>
      encGroup p.2 <$> sampleGroup p.1 p.2

namespace GroupActionFamily

variable (F : GroupActionFamily)

attribute [instance] addCommGroup fintypeGroup fintypeElem

/-- Nonemptiness of `F.Elem d` via the distinguished base element. -/
instance nonemptyElem (d : F.Desc) : Nonempty (F.Elem d) := ⟨(F.space d).base⟩

/-- Equality of group elements, decided on their injective encodings. -/
instance decidableEqGroup (d : F.Desc) : DecidableEq (F.Group d) := fun g h =>
  decidable_of_iff (F.encGroup d g = F.encGroup d h) (F.encGroup d).injective.eq_iff

/-- Equality of set elements, decided on their injective encodings. -/
instance decidableEqElem (d : F.Desc) : DecidableEq (F.Elem d) := fun x y =>
  decidable_of_iff (F.encElem d x = F.encElem d y) (F.encElem d).injective.eq_iff

/-- Shorthand for the group action of `F.space d`. -/
abbrev act (d : F.Desc) (g : F.Group d) (x : F.Elem d) : F.Elem d :=
  (F.space d).act g x

/-- Shorthand for the base element of `F.space d`. -/
abbrev base (d : F.Desc) : F.Elem d :=
  (F.space d).base

/-! ### Polynomial-time and PPT composition rules -/

section PolyTimeRules

variable {F}

/-- The encoded group identity is computable in polynomial time from computed parameters. -/
@[fun_prop] theorem computableInPolyTime_encGroup_zero {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => F.encGroup (d a) 0) enc encBits :=
  (F.computableInPolyTime_zeroWord.comp hd).of_enc_eq fun a => by simp [F.zeroWord_eq]

/-- The encoded base element is computable in polynomial time from computed parameters. -/
@[fun_prop] theorem computableInPolyTime_encElem_base {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => F.encElem (d a) (F.base (d a))) enc encBits :=
  (F.computableInPolyTime_baseWord.comp hd).of_enc_eq fun a => by simp [F.baseWord_eq]

/-- Word-level group addition is computable in polynomial time on computed inputs. -/
@[fun_prop] theorem computableInPolyTime_addWord_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g h : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime g enc encBits) (hh : ComputableInPolyTime h enc encBits) :
    ComputableInPolyTime (fun a => F.addWord (d a, g a, h a)) enc encBits := by
  have _ := F.computableInPolyTime_addWord
  realize_ppt

/-- Word-level group negation is computable in polynomial time on computed inputs. -/
@[fun_prop] theorem computableInPolyTime_negWord_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun a => F.negWord (d a, g a)) enc encBits :=
  F.computableInPolyTime_negWord.comp (hd.prod hg)

/-- Word-level action evaluation is computable in polynomial time on computed inputs. -/
@[fun_prop] theorem computableInPolyTime_evalActWord_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g x : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime g enc encBits) (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => F.evalActWord (d a, g a, x a)) enc encBits := by
  have _ := F.computableInPolyTime_evalActWord
  realize_ppt

/-- The encoded sum of computed group elements is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encGroup_add {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g h : (a : α) → F.Group (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime (fun a => F.encGroup (d a) (g a)) enc encBits)
    (hh : ComputableInPolyTime (fun a => F.encGroup (d a) (h a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encGroup (d a) (g a + h a)) enc encBits :=
  (computableInPolyTime_addWord_comp hd hg hh).of_enc_eq fun a => by simp [F.addWord_encode]

/-- The encoded negation of a computed group element is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encGroup_neg {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g : (a : α) → F.Group (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime (fun a => F.encGroup (d a) (g a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encGroup (d a) (-g a)) enc encBits :=
  (computableInPolyTime_negWord_comp hd hg).of_enc_eq fun a => by simp [F.negWord_encode]

/-- The encoded difference of computed group elements is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encGroup_sub {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g h : (a : α) → F.Group (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime (fun a => F.encGroup (d a) (g a)) enc encBits)
    (hh : ComputableInPolyTime (fun a => F.encGroup (d a) (h a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encGroup (d a) (g a - h a)) enc encBits := by
  simpa only [sub_eq_add_neg] using
    computableInPolyTime_encGroup_add hd hg (computableInPolyTime_encGroup_neg hd hh)

/-- The encoded group action on computed inputs is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encElem_act {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {g : (a : α) → F.Group (d a)} {x : (a : α) → F.Elem (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hg : ComputableInPolyTime (fun a => F.encGroup (d a) (g a)) enc encBits)
    (hx : ComputableInPolyTime (fun a => F.encElem (d a) (x a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encElem (d a) (F.act (d a) (g a) (x a))) enc encBits :=
  (computableInPolyTime_evalActWord_comp hd hg hx).of_enc_eq fun a => by
    simp [F.evalActWord_encode]

/-- Sampling an encoded group element via `F.sampleGroup` is uniform strict PPT on computed
parameters. -/
@[program_certificate] theorem isPPTOn_sampleGroup_comp {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encBits fun a => F.encGroup (d a) <$> F.sampleGroup (n a) (d a) :=
  F.isPPTOn_sampleGroup.preprocess (hn.prod hd)

end PolyTimeRules

/-! ### Statistical closeness helpers for `sampleGroup` -/

/-- Replacing one `sampleGroup n d` draw by an exact uniform draw on `F.Group d` changes
`Game.advantage` by at most `F.sampleErr n`. -/
theorem advantage_bind_sampleGroup_le (n : ℕ) (d : F.Desc) (k : F.Group d → Game) :
    Game.advantage ((ProbComp.eval (F.sampleGroup n d)).bind k)
      ((PMF.uniformOfFintype (F.Group d)).bind k) ≤ F.sampleErr n :=
  Game.advantage_bind_le_of_closeTo (F.closeTo_sampleGroup n d) k

/-- Replacing two independent `sampleGroup n d` draws by exact uniform draws changes
`Game.advantage` by at most `2 * F.sampleErr n`. -/
theorem advantage_bind_sampleGroup_pair_le (n : ℕ) (d : F.Desc)
    (k : F.Group d → F.Group d → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleGroup n d)).bind fun a =>
        (ProbComp.eval (F.sampleGroup n d)).bind fun b => k a b)
      ((PMF.uniformOfFintype (F.Group d)).bind fun a =>
        (PMF.uniformOfFintype (F.Group d)).bind fun b => k a b) ≤ 2 * F.sampleErr n := by
  have h1 := F.advantage_bind_sampleGroup_le n d fun a =>
    (ProbComp.eval (F.sampleGroup n d)).bind fun b => k a b
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (F.Group d)) _ _ fun a =>
    F.advantage_bind_sampleGroup_le n d (k a)
  calc
    _ ≤ F.sampleErr n + F.sampleErr n :=
      (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)
    _ = 2 * F.sampleErr n := (two_mul _).symm

/-! ### Adversary inputs and encodings -/

/-- The input of a vectorization (GAIP) adversary: the security parameter, public parameters `d`,
and a target element `a ★ base` in `F.Elem d`. -/
structure VecInput where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the hard homogeneous space. -/
  params : F.Desc
  /-- The target element `a ★ base`. -/
  target : F.Elem params

/-- The encoding of a vectorization input (`encVecInput_apply`). -/
enc_structure encVecInput (F : GroupActionFamily) : VecInput F where
  secParam : encUnary, params : F.encDesc,
  target : (F.encElem params) using ((F.encElem params).injective)

/-- The input of a parallelization (GA-CDH) adversary: the security parameter, public parameters
`d`, and two public elements `a ★ base` and `b ★ base`. -/
structure GACDHInput where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the hard homogeneous space. -/
  params : F.Desc
  /-- The first public element `a ★ base`. -/
  leftElem : F.Elem params
  /-- The second public element `b ★ base`. -/
  rightElem : F.Elem params

/-- The encoding of a parallelization input (`encGACDHInput_apply`). -/
enc_structure encGACDHInput (F : GroupActionFamily) : GACDHInput F where
  secParam : encUnary, params : F.encDesc,
  leftElem : (F.encElem params) using ((F.encElem params).injective),
  rightElem : (F.encElem params) using ((F.encElem params).injective)

/-- The input of a GA-DDH distinguisher: a GA-CDH input together with a candidate shared element
(either `(a + b) ★ base` in the real game or `c ★ base` in the random game). -/
structure GADDHInput extends F.GACDHInput where
  /-- The candidate shared element. -/
  candidate : F.Elem params

/-- The encoding of a GA-DDH input (`encGADDHInput_apply`). -/
enc_structure encGADDHInput (F : GroupActionFamily) : GADDHInput F
    flattened toGACDHInput : (F.encGACDHInput) where
  secParam : encUnary, params : F.encDesc,
  leftElem : (F.encElem params) using ((F.encElem params).injective),
  rightElem : (F.encElem params) using ((F.encElem params).injective),
  candidate : (F.encElem params) using ((F.encElem params).injective)

/-! ### Vectorization (GAIP), Parallelization (GA-CDH), and GA-DDH assumptions -/

/-- A vectorization (GAIP) adversary over `F`. -/
abbrev VecAdversary : Type :=
  ℕ → (d : F.Desc) → F.Elem d → ProbComp (F.Group d)

variable {F} in
/-- A vectorization adversary is uniform strict PPT when one machine reads `encVecInput` and writes
the encoded output group element. -/
@[expose] def VecAdversary.IsPPT (A : F.VecAdversary) : Prop :=
  IsPPTOn F.encVecInput encBits fun x =>
    F.encGroup x.params <$> A x.secParam x.params x.target

/-- The vectorization (GAIP) game ([Zhandry2025], Assumption 2.4, p. 18; [DAlconzo2022],
Definition 3, p. 4): draw parameters `d ← setup n` and run `(F.space d).vecExperiment`. -/
@[expose] noncomputable def vecGame (setup : ℕ → PMF F.Desc) (A : F.VecAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => (F.space d).vecExperiment (A n d)

/-- The Vectorization (Group Action Inverse Problem / GAIP) hardness assumption for `F` and
`setup` ([Zhandry2025], Section 2.3, Assumption 2.4, p. 18; [DAlconzo2022], Section 1.1.2,
Definition 3, p. 4; [Smith2018], Section 9, Definition 4, p. 15): every uniform strict-PPT
adversary wins `vecGame` with negligible probability. This is a hypothesis, not a theorem.

Compared with [Zhandry2025], Assumption 2.4, this classical formulation quantifies over uniform
strict-PPT adversaries (`IsPPTOn`) returning typed group elements in `F.Group d` (certified via
`F.encGroup d`, matching `PrimeOrderGroupFamily.CDH`'s typed-output convention rather than
arbitrary raw words) rather than QPT adversaries, and draws parameters from an arbitrary setup law
`setup : ℕ → PMF F.Desc` rather than a QPT procedure `Construct(1^λ)`. -/
@[expose] def Vectorization (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ A : F.VecAdversary, A.IsPPT →
    Negligible fun n => Game.succProbability (F.vecGame setup A n)

/-- A parallelization (GA-CDH) adversary over `F`. -/
abbrev GACDHAdversary : Type :=
  ℕ → (d : F.Desc) → F.Elem d → F.Elem d → ProbComp (F.Elem d)

variable {F} in
/-- A parallelization adversary is uniform strict PPT when one machine reads `encGACDHInput` and
writes the encoded output set element. -/
@[expose] def GACDHAdversary.IsPPT (A : F.GACDHAdversary) : Prop :=
  IsPPTOn F.encGACDHInput encBits fun x =>
    F.encElem x.params <$> A x.secParam x.params x.leftElem x.rightElem

/-- The parallelization (GA-CDH) game ([Zhandry2025], Assumption 2.5, p. 18; [Smith2018],
Definition 5, p. 15): draw parameters `d ← setup n` and run `(F.space d).gaCDHExperiment`. -/
@[expose] noncomputable def gaCDHGame (setup : ℕ → PMF F.Desc) (A : F.GACDHAdversary) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => (F.space d).gaCDHExperiment (A n d)

/-- The Group-Action Computational Diffie–Hellman (Parallelization / GA-CDH) hardness assumption
for `F` and `setup` ([Zhandry2025], Section 2.3, Assumption 2.5, p. 18; [Smith2018], Section 9,
Definition 5, p. 15): every uniform strict-PPT adversary wins `gaCDHGame` with negligible
probability. This is a hypothesis, not a theorem.

Compared with [Zhandry2025], Assumption 2.5, this classical formulation quantifies over uniform
strict-PPT adversaries (`IsPPTOn`) returning typed set elements in `F.Elem d` (certified via
`F.encElem d`, matching `PrimeOrderGroupFamily.CDH`'s typed-output convention rather than
arbitrary raw words) rather than QPT adversaries, and draws parameters from an arbitrary setup law
`setup : ℕ → PMF F.Desc` rather than a QPT procedure `Construct(1^λ)`. -/
@[expose] def GACDH (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ A : F.GACDHAdversary, A.IsPPT →
    Negligible fun n => Game.succProbability (F.gaCDHGame setup A n)

/-- A GA-DDH distinguisher over `F`. -/
abbrev GADDHDistinguisher : Type :=
  ℕ → (d : F.Desc) → F.Elem d → F.Elem d → F.Elem d → ProbComp Bool

variable {F} in
/-- A GA-DDH distinguisher is uniform strict PPT when one machine reads `encGADDHInput` and writes
its output bit. -/
@[expose] def GADDHDistinguisher.IsPPT (D : F.GADDHDistinguisher) : Prop :=
  IsPPTOn F.encGADDHInput encBool fun x =>
    D x.secParam x.params x.leftElem x.rightElem x.candidate

/-- The real GA-DDH game ([Zhandry2025], Assumption 2.6, p. 18): draw `d ← setup n` and run
`(F.space d).gaDDHRealExperiment`. -/
@[expose] noncomputable def gaDDHRealGame (setup : ℕ → PMF F.Desc) (D : F.GADDHDistinguisher)
    (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => (F.space d).gaDDHRealExperiment (D n d)

/-- The random GA-DDH game ([Zhandry2025], Assumption 2.6, p. 18): draw `d ← setup n` and run
`(F.space d).gaDDHRandomExperiment`. -/
@[expose] noncomputable def gaDDHRandomGame (setup : ℕ → PMF F.Desc) (D : F.GADDHDistinguisher)
    (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => (F.space d).gaDDHRandomExperiment (D n d)

/-- The Group-Action Decisional Diffie–Hellman (GA-DDH) hardness assumption for `F` and `setup`
([Zhandry2025], Section 2.3, Assumption 2.6, p. 18; [CastryckHoubenVercauterenWesolowski2022],
Section 1, p. 1): every uniform strict-PPT distinguisher has negligible advantage between
`gaDDHRealGame` and `gaDDHRandomGame`. This is a hypothesis, not a theorem.

Compared with [Zhandry2025], Assumption 2.6, this classical formulation quantifies over uniform
strict-PPT adversaries (`IsPPTOn`) rather than QPT adversaries, and draws parameters from an
arbitrary setup law `setup : ℕ → PMF F.Desc`. Compared with
[CastryckHoubenVercauterenWesolowski2022], Section 1, the adversary receives a single triple rather
than unlimited samples. -/
@[expose] def GADDH (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (F.gaDDHRealGame setup) (F.gaDDHRandomGame setup)
    GADDHDistinguisher.IsPPT

/-! ### Hierarchy reductions: `GADDH ⇒ GACDH ⇒ Vectorization` -/

/-- Turn a vectorization adversary into a parallelization adversary: given `(u, v)`, run `A` on
`u` to obtain `a'` and evaluate `a' ★ v`. -/
def vecToGACDH (A : F.VecAdversary) : F.GACDHAdversary :=
  fun n d => (F.space d).vecToGACDH (A n d)

/-- **Quantitative Vectorization-to-GA-CDH reduction**: the vectorization success probability of `A`
is at most the parallelization success probability of `vecToGACDH A`. -/
theorem succProbability_vecGame_le_gaCDHGame (setup : ℕ → PMF F.Desc) (A : F.VecAdversary)
    (n : ℕ) :
    Game.succProbability (F.vecGame setup A n) ≤
      Game.succProbability (F.gaCDHGame setup (F.vecToGACDH A) n) := by
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support _ _ fun d _ => ?_)
  exact (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    ((F.space d).vecAdvantage_le_gaCDHAdvantage_vecToGACDH (A n d))

/-- The Vectorization-to-GA-CDH reduction is uniform strict PPT whenever `A` is. -/
theorem isPPT_vecToGACDH {A : F.VecAdversary} (hA : A.IsPPT) : (F.vecToGACDH A).IsPPT := by
  refine ((hA.preprocess (prepare := fun x : F.GACDHInput =>
      (⟨x.secParam, x.params, x.leftElem⟩ : F.VecInput)) (by fun_prop)).map_with
    (f := fun x w => F.evalActWord (x.params, w, F.encElem x.params x.rightElem))
    (by fun_prop)).congr fun x => ?_
  simp only [vecToGACDH, HardHomogeneousSpace.vecToGACDH, F.evalActWord_encode, pmf_norm,
    PMF.map, Function.comp_def]

/-- **GA-CDH implies Vectorization** ([Smith2018], Section 11, p. 18; [Zhandry2025], Section 2.3):
if parallelization is hard for `setup`, then vectorization is hard for `setup`. -/
theorem GACDH.vectorization {F : GroupActionFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.GACDH setup) : F.Vectorization setup := by
  intro A hA
  have h := hCDH _ (F.isPPT_vecToGACDH hA)
  negligible using F.succProbability_vecGame_le_gaCDHGame setup A

/-- Turn a parallelization adversary into a GA-DDH distinguisher by running `A u v` and comparing
the result with `w`. -/
@[expose] def gaCDHToGADDH (A : F.GACDHAdversary) : F.GADDHDistinguisher :=
  fun n d => HardHomogeneousSpace.gaCDHToGADDH (A n d)

/-- In the real GA-DDH game, `gaCDHToGADDH A` runs `gaCDHGame setup A`. -/
@[simp] theorem gaDDHRealGame_gaCDHToGADDH (setup : ℕ → PMF F.Desc) (A : F.GACDHAdversary)
    (n : ℕ) :
    F.gaDDHRealGame setup (F.gaCDHToGADDH A) n = F.gaCDHGame setup A n := rfl

/-- In the random GA-DDH game, `gaCDHToGADDH A` accepts with probability at most `1 / m` whenever
every supported group has order at least `m > 0`. -/
theorem succProbability_gaDDHRandomGame_gaCDHToGADDH_le (setup : ℕ → PMF F.Desc)
    (A : F.GACDHAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ Fintype.card (F.Group d)) :
    Game.succProbability (F.gaDDHRandomGame setup (F.gaCDHToGADDH A) n) ≤ 1 / m :=
  Game.succProbability_withSetup_le _ _ fun d hd => by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact ((F.space d).probability_gaDDHRandomExperiment_gaCDHToGADDH_le (A n d)).trans
      (one_div_le_one_div_of_le (by exact_mod_cast hm0) (by exact_mod_cast hm d hd))

/-- **Quantitative GA-CDH-to-GA-DDH reduction**: when every supported group at parameter `n` has
order at least `m > 0`, any parallelization adversary's success probability is at most the GA-DDH
advantage of `gaCDHToGADDH A` plus `1 / m`. -/
theorem succProbability_gaCDHGame_le_advantage_gaDDH_add (setup : ℕ → PMF F.Desc)
    (A : F.GACDHAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ Fintype.card (F.Group d)) :
    Game.succProbability (F.gaCDHGame setup A n) ≤
      Game.advantage (F.gaDDHRealGame setup (F.gaCDHToGADDH A) n)
        (F.gaDDHRandomGame setup (F.gaCDHToGADDH A) n) + 1 / m := by
  game_trans using [F.gaDDHRealGame_gaCDHToGADDH setup A n, le_rfl,
    F.succProbability_gaDDHRandomGame_gaCDHToGADDH_le setup A n m hm0 hm]

/-- The GA-CDH-to-GA-DDH reduction is uniform strict PPT whenever `A` is. -/
theorem isPPT_gaCDHToGADDH {A : F.GACDHAdversary} (hA : A.IsPPT) :
    (F.gaCDHToGADDH A).IsPPT := by
  refine ((hA.preprocess (prepare := GADDHInput.toGACDHInput) (by fun_prop)).map_with
    (f := fun x w => decide (w = F.encElem x.params x.candidate))
    (by fun_prop)).congr fun x => ?_
  simp [gaCDHToGADDH, HardHomogeneousSpace.gaCDHToGADDH, (F.encElem x.params).injective.eq_iff]

/-- **GA-DDH implies GA-CDH** when every supported group at parameter `n` has order at least
`m n > 0` and `1 / m n` is negligible. -/
theorem GADDH.gaCDH {F : GroupActionFamily} {setup : ℕ → PMF F.Desc} (hDDH : F.GADDH setup)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ Fintype.card (F.Group d))
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) : F.GACDH setup := by
  intro A hA
  have hddh := hDDH _ (F.isPPT_gaCDHToGADDH hA)
  negligible using fun n =>
    F.succProbability_gaCDHGame_le_advantage_gaDDH_add setup A n (m n) (hm0 n) (hm n)

/-- **GA-DDH implies Vectorization** when every supported group at parameter `n` has order at least
`m n > 0` and `1 / m n` is negligible. -/
theorem GADDH.vectorization {F : GroupActionFamily} {setup : ℕ → PMF F.Desc} (hDDH : F.GADDH setup)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ Fintype.card (F.Group d))
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) : F.Vectorization setup :=
  (hDDH.gaCDH hm0 hm hinv).vectorization

/-! ### General non-vacuity and fixed-parameter refutation witnesses -/

/-- Dummy vectorization adversary that always outputs the group identity `0`. -/
def constZeroVecAdversary : F.VecAdversary :=
  fun _ _ _ => pure 0

/-- `constZeroVecAdversary` is uniform strict PPT. -/
theorem isPPT_constZeroVecAdversary : F.constZeroVecAdversary.IsPPT := by
  change IsPPTOn F.encVecInput encBits fun x => pure (F.encGroup x.params 0)
  exact (computableInPolyTime_encGroup_zero (by fun_prop)).isPPTOn

/-- On a fixed space `d`, `constZeroVecAdversary` wins `vecExperiment` with exact probability
`1 / |G|`. -/
theorem succProbability_vecExperiment_constZero (d : F.Desc) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval ((F.space d).vecExperiment (F.constZeroVecAdversary n d))) =
      (Fintype.card (F.Group d) : ℝ≥0)⁻¹ := by
  rw [(F.space d).eval_vecExperiment]
  simp only [constZeroVecAdversary, ProbComp.eval_pure, PMF.pure_map, Game.succProbability,
    PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one,
    mul_zero, tsum_ite_eq', PMF.uniformOfFintype_apply, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

/-- On a fixed space `d` with `2 ≤ |G|`, `constZeroVecAdversary` has success probability `< 1`
(non-vacuity witness). -/
theorem succProbability_vecGame_constZero_lt_one {d : F.Desc}
    (hd : 2 ≤ Fintype.card (F.Group d)) (n : ℕ) :
    Game.succProbability (F.vecGame (fun _ => PMF.pure d) F.constZeroVecAdversary n) < 1 := by
  have h1 : (1 : ℝ≥0) < Fintype.card (F.Group d) := by
    exact_mod_cast (by omega : 1 < Fintype.card (F.Group d))
  simpa only [vecGame, Game.withSetup, PMF.pure_bind,
    F.succProbability_vecExperiment_constZero d n] using inv_lt_one_of_one_lt₀ h1

/-- **Vectorization fails for any fixed parameter `d`**: guessing `0` wins with constant positive
probability `1 / |G|`. -/
theorem not_vectorization_const (d : F.Desc) : ¬ F.Vectorization fun _ => PMF.pure d := by
  intro h
  have hneg := h F.constZeroVecAdversary F.isPPT_constZeroVecAdversary
  have heq : (fun n => Game.succProbability
      (F.vecGame (fun _ => PMF.pure d) F.constZeroVecAdversary n)) =
      fun _ => (Fintype.card (F.Group d) : ℝ≥0)⁻¹ := funext fun n => by
    simpa only [vecGame, Game.withSetup, PMF.pure_bind] using
      F.succProbability_vecExperiment_constZero d n
  rw [heq] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hneg

/-- **GA-CDH fails for any fixed parameter `d`**, since it implies `Vectorization`. -/
theorem not_gaCDH_const (d : F.Desc) : ¬ F.GACDH fun _ => PMF.pure d :=
  fun h => F.not_vectorization_const d h.vectorization

/-- Dummy parallelization adversary that always outputs the base element `base d`. -/
def constBaseGACDHAdversary : F.GACDHAdversary :=
  fun _ d _ _ => pure (F.base d)

/-- `constBaseGACDHAdversary` is uniform strict PPT. -/
theorem isPPT_constBaseGACDHAdversary : F.constBaseGACDHAdversary.IsPPT := by
  change IsPPTOn F.encGACDHInput encBits fun x => pure (F.encElem x.params (F.base x.params))
  exact (computableInPolyTime_encElem_base (by fun_prop)).isPPTOn

/-- On a fixed space `d`, `constBaseGACDHAdversary` wins `gaCDHExperiment` with exact probability
`1 / |G|`. -/
theorem succProbability_gaCDHExperiment_constBase (d : F.Desc) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval ((F.space d).gaCDHExperiment (F.constBaseGACDHAdversary n d))) =
      (Fintype.card (F.Group d) : ℝ≥0)⁻¹ := by
  have hinner (a : F.Group d) :
      ((PMF.uniformOfFintype (F.Group d)).bind fun b =>
        PMF.pure (decide (F.base d = F.act d (a + b) (F.base d)))) true =
      (Fintype.card (F.Group d) : ℝ≥0∞)⁻¹ := by
    have hiff (b : F.Group d) :
        (F.base d = F.act d (a + b) (F.base d)) ↔ b = -a := by
      have h0 : (F.space d).act 0 (F.base d) = (F.space d).act (a + b) (F.base d) ↔
          (0 : F.Group d) = a + b :=
        (F.space d).act_left_inj (F.base d)
      rw [(F.space d).zero_act] at h0
      rw [h0, eq_comm, add_comm a b, add_eq_zero_iff_eq_neg]
    simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hiff,
      mul_ite, mul_one, mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply]
  have houter :
      ((PMF.uniformOfFintype (F.Group d)).bind fun a =>
        (PMF.uniformOfFintype (F.Group d)).bind fun b =>
          PMF.pure (decide (F.base d = F.act d (a + b) (F.base d)))) true =
      (Fintype.card (F.Group d) : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [HardHomogeneousSpace.gaCDHExperiment, constBaseGACDHAdversary, Game.succProbability,
    ProbComp.eval_uniform, pmf_norm]
  rw [houter, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- On a fixed space `d` with `2 ≤ |G|`, `constBaseGACDHAdversary` has success probability `< 1`. -/
theorem succProbability_gaCDHGame_constBase_lt_one {d : F.Desc}
    (hd : 2 ≤ Fintype.card (F.Group d)) (n : ℕ) :
    Game.succProbability (F.gaCDHGame (fun _ => PMF.pure d) F.constBaseGACDHAdversary n) < 1 := by
  have h1 : (1 : ℝ≥0) < Fintype.card (F.Group d) := by
    exact_mod_cast (by omega : 1 < Fintype.card (F.Group d))
  simpa only [gaCDHGame, Game.withSetup, PMF.pure_bind,
    F.succProbability_gaCDHExperiment_constBase d n] using inv_lt_one_of_one_lt₀ h1

/-- Dummy GA-DDH distinguisher that always outputs `false` (achieving advantage `0 < 1`). -/
def constFalseGADDHDistinguisher : F.GADDHDistinguisher :=
  fun _ _ _ _ _ => pure false

/-- `constFalseGADDHDistinguisher` is uniform strict PPT. -/
theorem isPPT_constFalseGADDHDistinguisher : F.constFalseGADDHDistinguisher.IsPPT :=
  (ComputableInPolyTime.const false).isPPTOn

/-- `constFalseGADDHDistinguisher` has advantage `0` in every GA-DDH game. -/
theorem advantage_gaDDH_constFalse (setup : ℕ → PMF F.Desc) (n : ℕ) :
    Game.advantage (F.gaDDHRealGame setup F.constFalseGADDHDistinguisher n)
      (F.gaDDHRandomGame setup F.constFalseGADDHDistinguisher n) = 0 := by
  simp only [gaDDHRealGame, gaDDHRandomGame, Game.withSetup,
    HardHomogeneousSpace.gaDDHRealExperiment, HardHomogeneousSpace.gaDDHRandomExperiment,
    constFalseGADDHDistinguisher, pmf_norm, PMF.bind_const, Game.advantage_self]

/-- Identity-test GA-DDH distinguisher: accepts iff `u = base d` and `w = v`. -/
def identityTestGADDH : F.GADDHDistinguisher :=
  fun _ d u v w => pure (decide (u = F.base d) && decide (w = v))

/-- `identityTestGADDH` is uniform strict PPT. -/
theorem isPPT_identityTestGADDH : F.identityTestGADDH.IsPPT := by
  suffices h : ComputableInPolyTime
      (fun x : F.GADDHInput =>
        decide (F.encElem x.params x.leftElem = F.encElem x.params (F.base x.params)) &&
          decide (F.encElem x.params x.candidate = F.encElem x.params x.rightElem))
      F.encGADDHInput encBool by
    refine h.isPPTOn.congr fun x => ?_
    simp [identityTestGADDH, (F.encElem x.params).injective.eq_iff]
  realize_ppt

/-- In the real GA-DDH experiment on `d`, `identityTestGADDH` accepts with probability `1 / |G|`. -/
theorem succProbability_gaDDHReal_identityTest (d : F.Desc) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval ((F.space d).gaDDHRealExperiment (F.identityTestGADDH n d))) =
      (Fintype.card (F.Group d) : ℝ≥0)⁻¹ := by
  rw [(F.space d).eval_gaDDHRealExperiment]
  have hcond (a b : F.Group d) :
      (decide (F.act d a (F.base d) = F.base d) &&
        decide (F.act d (a + b) (F.base d) = F.act d b (F.base d))) = decide (a = 0) := by
    by_cases ha : a = 0
    · simp [ha]
    · have h1 : F.act d a (F.base d) ≠ F.base d := fun h => ha ((F.space d).free a _ h)
      simp [ha, h1]
  simp only [identityTestGADDH, ProbComp.eval_pure, hcond, PMF.bind_const, Game.succProbability,
    PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one,
    mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

/-- In the random GA-DDH experiment on `d`, `identityTestGADDH` accepts with probability
`1 / |G|^2`. -/
theorem succProbability_gaDDHRandom_identityTest (d : F.Desc) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval ((F.space d).gaDDHRandomExperiment (F.identityTestGADDH n d))) =
      (Fintype.card (F.Group d) : ℝ≥0)⁻¹ ^ 2 := by
  rw [(F.space d).eval_gaDDHRandomExperiment]
  have h1 (a : F.Group d) : (F.act d a (F.base d) = F.base d) ↔ a = 0 := by
    have h0 : (F.space d).act a (F.base d) = (F.space d).act 0 (F.base d) ↔ a = 0 :=
      (F.space d).act_left_inj (F.base d)
    rwa [(F.space d).zero_act] at h0
  have hinner (a b : F.Group d) :
      ((PMF.uniformOfFintype (F.Group d)).bind fun c =>
        PMF.pure (decide (F.act d a (F.base d) = F.base d) &&
          decide (F.act d c (F.base d) = F.act d b (F.base d)))) true =
      if a = 0 then (Fintype.card (F.Group d) : ℝ≥0∞)⁻¹ else 0 := by
    by_cases ha : a = 0
    · simp only [ha, (F.space d).zero_act, decide_true, Bool.true_and, (F.space d).act_left_inj,
        PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one,
        mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, ↓reduceIte]
    · simp only [ha, ↓reduceIte, (h1 a).not.mpr ha, decide_false, Bool.false_and, PMF.bind_const,
        PMF.pure_apply, Bool.true_eq_false]
  have hmid (a : F.Group d) :
      ((PMF.uniformOfFintype (F.Group d)).bind fun b =>
        (PMF.uniformOfFintype (F.Group d)).bind fun c =>
          PMF.pure (decide (F.act d a (F.base d) = F.base d) &&
            decide (F.act d c (F.base d) = F.act d b (F.base d)))) true =
      if a = 0 then (Fintype.card (F.Group d) : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [identityTestGADDH, ProbComp.eval_pure, Game.succProbability]
  rw [PMF.bind_apply]
  simp_rw [hmid, mul_ite, mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, ← sq,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **GA-DDH fails for any fixed parameter `d` with `2 ≤ |G|`**: `identityTestGADDH` achieves
constant positive advantage `1 / |G| - 1 / |G|^2`. -/
theorem not_gaDDH_const {d : F.Desc} (hd : 2 ≤ Fintype.card (F.Group d)) :
    ¬ F.GADDH fun _ => PMF.pure d := by
  intro h
  have hneg := h F.identityTestGADDH F.isPPT_identityTestGADDH
  have hpos : (Fintype.card (F.Group d) : ℝ≥0)⁻¹ ^ 2 < (Fintype.card (F.Group d) : ℝ≥0)⁻¹ := by
    have hlt1 : (Fintype.card (F.Group d) : ℝ≥0)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < Fintype.card (F.Group d)))
    have hpos0 : (0 : ℝ≥0) < (Fintype.card (F.Group d) : ℝ≥0)⁻¹ :=
      inv_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card (F.Group d)))
    simpa only [sq, mul_one] using mul_lt_mul_of_pos_left hlt1 hpos0
  have heq : (fun n => Game.advantage (F.gaDDHRealGame (fun _ => PMF.pure d) F.identityTestGADDH n)
      (F.gaDDHRandomGame (fun _ => PMF.pure d) F.identityTestGADDH n)) =
      fun _ => (Fintype.card (F.Group d) : ℝ≥0)⁻¹ - (Fintype.card (F.Group d) : ℝ≥0)⁻¹ ^ 2 :=
    funext fun n => by
      simp only [gaDDHRealGame, gaDDHRandomGame, Game.withSetup, PMF.pure_bind, Game.advantage,
        F.succProbability_gaDDHReal_identityTest d n,
        F.succProbability_gaDDHRandom_identityTest d n, NNReal.nnDist_eq, max_eq_left_iff,
        tsub_eq_zero_of_le hpos.le, zero_le]
  rw [heq] at hneg
  exact not_negligible_const (tsub_pos_of_lt hpos).ne' hneg

end GroupActionFamily

/-! ### Concrete trivial family: additive translation on `ZMod q` -/

/-- The trivial additive translation space on `ZMod q` (`q : ℕ+`): `act g x = g + x`, `base = 0`. -/
@[expose] def zmodTranslationSpace (q : ℕ+) : HardHomogeneousSpace (ZMod q.val) (ZMod q.val) where
  act g x := g + x
  base := 0
  zero_act x := zero_add x
  add_act g h x := add_assoc g h x
  transitive x y := ⟨y - x, sub_add_cancel y x⟩
  free g x h := add_right_cancel (b := x) (by simpa only [zero_add] using h)

/-- Canonical bit-string encoding of `ZMod q.val` via `encNat` on its canonical residue. -/
private def zmodEncZMod (q : ℕ+) : ZMod q.val ↪ List Bool :=
  ⟨fun x => encNat x.val, encNat.injective.comp (ZMod.val_injective q.val)⟩

/-- Encoding of positive integers `ℕ+` via `encNat`. -/
private def zmodEncPNat : ℕ+ ↪ List Bool :=
  ⟨fun q => encNat q.val, encNat.injective.comp PNat.coe_injective⟩

/-- Extracting `q.val` from `q : ℕ+` is polynomial-time. -/
@[local fun_prop] private theorem computableInPolyTime_zmodPnatVal :
    ComputableInPolyTime (fun q : ℕ+ => q.val) zmodEncPNat encNat :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Modular addition on binary words modulo `q.val`. -/
private def zmodAddWord : ℕ+ × List Bool × List Bool → List Bool
  | (q, g, h) => ((ofBits g + ofBits h) % q.val).bits

/-- Modular negation on binary words modulo `q.val`. -/
private def zmodNegWord : ℕ+ × List Bool → List Bool
  | (q, g) => ((q.val - ofBits g % q.val) % q.val).bits

/-- Near-uniform fair-coin sampler on `ZMod q.val` with statistical error at most `1 / 2 ^ n`. -/
private noncomputable def zmodSampleGroup (n : ℕ) (q : ℕ+) : ProbComp (ZMod q.val) :=
  (Nat.cast : ℕ → ZMod q.val) <$> ProbComp.sampleModNat (n + (encNat q.val).length) q.val

/-- `zmodAddWord` computes modular addition on `zmodEncZMod`-encoded residues. -/
private theorem zmodAddWord_encode (q : ℕ+) (g h : ZMod q.val) :
    zmodAddWord (q, zmodEncZMod q g, zmodEncZMod q h) = zmodEncZMod q (g + h) := by
  simp only [zmodAddWord, zmodEncZMod, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    ZMod.val_add]

/-- `zmodNegWord` computes modular negation on `zmodEncZMod`-encoded residues. -/
private theorem zmodNegWord_encode (q : ℕ+) (g : ZMod q.val) :
    zmodNegWord (q, zmodEncZMod q g) = zmodEncZMod q (-g) := by
  have : NeZero q.val := ⟨q.ne_zero⟩
  simp only [zmodNegWord, zmodEncZMod, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
  congr 1
  rw [← ZMod.val_natCast q.val, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val]

/-- `zmodSampleGroup n q` is within statistical distance `1 / 2 ^ n` of uniform on `ZMod q.val`. -/
private theorem closeTo_zmodSampleGroup (n : ℕ) (q : ℕ+) :
    CloseTo (ProbComp.eval (zmodSampleGroup n q)) (PMF.uniformOfFintype (ZMod q.val))
      (1 / 2 ^ n : ℝ≥0) := by
  have hord_le : (q.val : ℝ) ≤ 2 ^ (encNat q.val).length := by
    exact_mod_cast (by simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
      (Nat.lt_size_self q.val).le)
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist]
  have hdist : dist (ProbComp.eval (zmodSampleGroup n q)) (PMF.uniformOfFintype (ZMod q.val)) ≤
      1 / 2 ^ n := by
    rw [zmodSampleGroup, ProbComp.eval_map]
    refine (ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans ?_
    rw [Nat.add_comm n, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hord_le) (by positivity)
  refine (PMF.dist_map_le _ _ _).trans (hdist.trans_eq ?_)
  push_cast
  rfl

/-- `zmodSampleGroup` is uniform strict PPT on `(1ⁿ, q)`. -/
private theorem isPPTOn_zmodSampleGroup :
    IsPPTOn (encProd encUnary zmodEncPNat) encBits fun p : ℕ × ℕ+ =>
      zmodEncZMod p.2 <$> zmodSampleGroup p.1 p.2 := by
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ+ => (encNat p.2.val).length)
      (encProd encUnary zmodEncPNat) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp (by realize_ppt)
  have hsample : IsPPTOn (encProd encUnary zmodEncPNat) encNat
      (fun p : ℕ × ℕ+ => ProbComp.sampleModNat (p.1 + (encNat p.2.val).length) p.2.val) :=
    isPPTOn_sampleModNat (by realize_ppt) (by realize_ppt)
  suffices hmod : IsPPTOn (encProd encUnary zmodEncPNat) encBits
      (fun p : ℕ × ℕ+ => (fun s => (s % p.2.val).bits) <$>
        ProbComp.sampleModNat (p.1 + (encNat p.2.val).length) p.2.val) by
    refine hmod.congr fun p => ?_
    simp only [zmodSampleGroup, zmodEncZMod, Function.Embedding.coeFn_mk, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, encNat_apply, ZMod.val_natCast]
  realize_ppt

/-- The trivial additive translation `GroupActionFamily` on `ZMod q` (`q : ℕ+`), where
`act g x = g + x` and `base = 0`. Every hard problem (`Vectorization`, `GACDH`, `GADDH`) is broken
in polynomial time on this family, serving as a checked concrete negative witness. -/
@[expose] noncomputable def zmodTranslationFamily : GroupActionFamily where
  Desc := ℕ+
  encDesc := ⟨fun q => encNat q.val, encNat.injective.comp PNat.coe_injective⟩
  Group q := ZMod q.val
  Elem q := ZMod q.val
  space q := zmodTranslationSpace q
  encGroup q := ⟨fun x => encNat x.val, encNat.injective.comp (ZMod.val_injective q.val)⟩
  encElem q := ⟨fun x => encNat x.val, encNat.injective.comp (ZMod.val_injective q.val)⟩
  zeroWord _ := (0 : ℕ).bits
  zeroWord_eq q := by simp [ZMod.val_zero]
  baseWord _ := (0 : ℕ).bits
  baseWord_eq q := by simp [zmodTranslationSpace, ZMod.val_zero]
  addWord
    | (q, g, h) => ((ofBits g + ofBits h) % q.val).bits
  addWord_encode := by exact zmodAddWord_encode
  negWord
    | (q, g) => ((q.val - ofBits g % q.val) % q.val).bits
  negWord_encode := by exact zmodNegWord_encode
  evalActWord
    | (q, g, h) => ((ofBits g + ofBits h) % q.val).bits
  evalActWord_encode := by exact zmodAddWord_encode
  computableInPolyTime_zeroWord := by exact ComputableInPolyTime.const _
  computableInPolyTime_baseWord := by exact ComputableInPolyTime.const _
  computableInPolyTime_addWord := by realize_ppt
  computableInPolyTime_negWord := by realize_ppt
  computableInPolyTime_evalActWord := by realize_ppt
  sampleGroup n q :=
    (Nat.cast : ℕ → ZMod q.val) <$> ProbComp.sampleModNat (n + (encNat q.val).length) q.val
  sampleErr n := (1 / 2 ^ n : ℝ≥0)
  negligible_sampleErr := by simpa only [one_div] using negligible_inv_two_pow
  closeTo_sampleGroup := by exact closeTo_zmodSampleGroup
  isPPTOn_sampleGroup := by exact isPPTOn_zmodSampleGroup

/-! ### Explicit PPT attacks on `zmodTranslationFamily` -/

/-- Explicit PPT vectorization attacker on `zmodTranslationFamily`: returns `x` directly, since
`x ★ 0 = x`. -/
def zmodVecAttacker : zmodTranslationFamily.VecAdversary :=
  fun _ _ x => pure x

/-- `zmodVecAttacker` is uniform strict PPT. -/
theorem isPPT_zmodVecAttacker : zmodVecAttacker.IsPPT := by
  change IsPPTOn zmodTranslationFamily.encVecInput encBits fun x =>
    pure (zmodTranslationFamily.encElem x.params x.target)
  exact (GroupActionFamily.encVecInput_target_polyTime zmodTranslationFamily
    ComputableInPolyTime.id').isPPTOn

/-- `zmodVecAttacker` wins `vecGame` on `zmodTranslationFamily` with exact probability `1` for
every setup law. -/
theorem succProbability_vecGame_zmodVecAttacker (setup : ℕ → PMF ℕ+) (n : ℕ) :
    Game.succProbability (zmodTranslationFamily.vecGame setup zmodVecAttacker n) = 1 := by
  have heq : zmodTranslationFamily.vecGame setup zmodVecAttacker n = PMF.pure true := by
    simp only [GroupActionFamily.vecGame, Game.withSetup, HardHomogeneousSpace.vecExperiment,
      zmodVecAttacker, zmodTranslationFamily, zmodTranslationSpace, pmf_norm, add_zero,
      decide_true, PMF.bind_const]
  simp [heq, Game.succProbability]

/-- **`Vectorization` fails on `zmodTranslationFamily` for every setup law.** -/
theorem not_vectorization_zmodTranslationFamily (setup : ℕ → PMF ℕ+) :
    ¬ zmodTranslationFamily.Vectorization setup := by
  intro h
  have hneg := h zmodVecAttacker isPPT_zmodVecAttacker
  simp only [succProbability_vecGame_zmodVecAttacker] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Explicit PPT parallelization attacker on `zmodTranslationFamily`: returns `u ★ v = u + v`. -/
noncomputable def zmodGACDHAttacker : zmodTranslationFamily.GACDHAdversary :=
  fun _ q u v => pure (zmodTranslationFamily.act q u v)

open scoped GroupActionFamily in
/-- `zmodGACDHAttacker` is uniform strict PPT. -/
theorem isPPT_zmodGACDHAttacker : zmodGACDHAttacker.IsPPT := by
  have hleft : ComputableInPolyTime
      (fun x : zmodTranslationFamily.GACDHInput =>
        zmodTranslationFamily.encGroup x.params x.leftElem)
      zmodTranslationFamily.encGACDHInput encBits :=
    GroupActionFamily.encGACDHInput_leftElem_polyTime zmodTranslationFamily ComputableInPolyTime.id'
  change IsPPTOn zmodTranslationFamily.encGACDHInput encBits fun x =>
    pure (zmodTranslationFamily.encElem x.params
      (zmodTranslationFamily.act x.params x.leftElem x.rightElem))
  realize_ppt

/-- `zmodGACDHAttacker` wins `gaCDHGame` on `zmodTranslationFamily` with exact probability `1` for
every setup law. -/
theorem succProbability_gaCDHGame_zmodGACDHAttacker
    (setup : ℕ → PMF zmodTranslationFamily.Desc) (n : ℕ) :
    Game.succProbability (zmodTranslationFamily.gaCDHGame setup zmodGACDHAttacker n) = 1 := by
  have hinner (q : zmodTranslationFamily.Desc) :
      ProbComp.eval ((zmodTranslationFamily.space q).gaCDHExperiment (zmodGACDHAttacker n q)) =
        PMF.pure true := by
    have hdec (a b : zmodTranslationFamily.Group q) :
        decide (zmodTranslationFamily.act q (zmodTranslationFamily.act q a
            (zmodTranslationFamily.base q)) (zmodTranslationFamily.act q b
            (zmodTranslationFamily.base q)) =
          zmodTranslationFamily.act q (a + b) (zmodTranslationFamily.base q)) = true :=
      decide_eq_true (by change (a + 0) + (b + 0) = (a + b) + 0; simp)
    simp only [HardHomogeneousSpace.gaCDHExperiment, zmodGACDHAttacker, pmf_norm, hdec,
      PMF.bind_const]
  have heq : zmodTranslationFamily.gaCDHGame setup zmodGACDHAttacker n = PMF.pure true := by
    simp only [GroupActionFamily.gaCDHGame, Game.withSetup, hinner, PMF.bind_const]
  simp [heq, Game.succProbability]

/-- **`GACDH` fails on `zmodTranslationFamily` for every setup law.** -/
theorem not_gaCDH_zmodTranslationFamily (setup : ℕ → PMF zmodTranslationFamily.Desc) :
    ¬ zmodTranslationFamily.GACDH setup := by
  intro h
  have hneg := h zmodGACDHAttacker isPPT_zmodGACDHAttacker
  simp only [succProbability_gaCDHGame_zmodGACDHAttacker] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Explicit PPT GA-DDH distinguisher on `zmodTranslationFamily`: checks whether `w = u ★ v`. -/
@[expose] noncomputable def zmodGADDHAttacker : zmodTranslationFamily.GADDHDistinguisher :=
  fun _ q u v w => pure (decide (w = zmodTranslationFamily.act q u v))

open scoped GroupActionFamily in
/-- `zmodGADDHAttacker` is uniform strict PPT. -/
theorem isPPT_zmodGADDHAttacker : zmodGADDHAttacker.IsPPT := by
  have hleft : ComputableInPolyTime
      (fun x : zmodTranslationFamily.GADDHInput =>
        zmodTranslationFamily.encGroup x.params x.leftElem)
      zmodTranslationFamily.encGADDHInput encBits :=
    GroupActionFamily.encGADDHInput_leftElem_polyTime zmodTranslationFamily ComputableInPolyTime.id'
  suffices h : ComputableInPolyTime
      (fun x : zmodTranslationFamily.GADDHInput =>
        decide (zmodTranslationFamily.encElem x.params x.candidate =
          zmodTranslationFamily.encElem x.params
            (zmodTranslationFamily.act x.params x.leftElem x.rightElem)))
      zmodTranslationFamily.encGADDHInput encBool by
    refine h.isPPTOn.congr fun x => ?_
    simp [zmodGADDHAttacker, (zmodTranslationFamily.encElem x.params).injective.eq_iff]
  realize_ppt

/-- In the real GA-DDH game on `zmodTranslationFamily`, `zmodGADDHAttacker` always accepts. -/
theorem gaDDHRealGame_zmodGADDHAttacker (setup : ℕ → PMF zmodTranslationFamily.Desc) (n : ℕ) :
    zmodTranslationFamily.gaDDHRealGame setup zmodGADDHAttacker n = PMF.pure true := by
  have hinner (q : zmodTranslationFamily.Desc) :
      ProbComp.eval ((zmodTranslationFamily.space q).gaDDHRealExperiment
        (zmodGADDHAttacker n q)) = PMF.pure true := by
    have hdec (a b : zmodTranslationFamily.Group q) :
        decide (zmodTranslationFamily.act q (a + b) (zmodTranslationFamily.base q) =
          zmodTranslationFamily.act q (zmodTranslationFamily.act q a
            (zmodTranslationFamily.base q)) (zmodTranslationFamily.act q b
            (zmodTranslationFamily.base q))) = true :=
      decide_eq_true (by change (a + b) + 0 = (a + 0) + (b + 0); simp)
    simp only [HardHomogeneousSpace.gaDDHRealExperiment, zmodGADDHAttacker, pmf_norm, hdec,
      PMF.bind_const]
  simp only [GroupActionFamily.gaDDHRealGame, Game.withSetup, hinner, PMF.bind_const]

/-- In the fixed-parameter random GA-DDH experiment on `zmodTranslationFamily`, `zmodGADDHAttacker`
accepts with exact probability `1 / q`. -/
theorem succProbability_gaDDHRandom_zmodGADDHAttacker (q : zmodTranslationFamily.Desc) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval ((zmodTranslationFamily.space q).gaDDHRandomExperiment
        (zmodGADDHAttacker n q))) = (PNat.val q : ℝ≥0)⁻¹ := by
  have : NeZero (PNat.val q) := ⟨q.ne_zero⟩
  rw [(zmodTranslationFamily.space q).eval_gaDDHRandomExperiment]
  have hcard : Fintype.card (zmodTranslationFamily.Group q) = PNat.val q := ZMod.card _
  have hinner (a b : zmodTranslationFamily.Group q) :
      ((PMF.uniformOfFintype (zmodTranslationFamily.Group q)).bind fun c =>
        PMF.pure (decide (zmodTranslationFamily.act q c (zmodTranslationFamily.base q) =
          zmodTranslationFamily.act q (zmodTranslationFamily.act q a (zmodTranslationFamily.base q))
            (zmodTranslationFamily.act q b (zmodTranslationFamily.base q))))) true =
      (PNat.val q : ℝ≥0∞)⁻¹ := by
    have hact : ∀ c : zmodTranslationFamily.Group q,
        (zmodTranslationFamily.act q c (zmodTranslationFamily.base q) =
          zmodTranslationFamily.act q (zmodTranslationFamily.act q a (zmodTranslationFamily.base q))
            (zmodTranslationFamily.act q b (zmodTranslationFamily.base q))) ↔ c = a + b := by
      intro c
      change c + 0 = (a + 0) + (b + 0) ↔ c = a + b
      simp only [add_zero]
    simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hact,
      mul_ite, mul_one, mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, hcard]
  have hmid (a : zmodTranslationFamily.Group q) :
      ((PMF.uniformOfFintype (zmodTranslationFamily.Group q)).bind fun b =>
        (PMF.uniformOfFintype (zmodTranslationFamily.Group q)).bind fun c =>
          PMF.pure (decide (zmodTranslationFamily.act q c (zmodTranslationFamily.base q) =
            zmodTranslationFamily.act q
              (zmodTranslationFamily.act q a (zmodTranslationFamily.base q))
              (zmodTranslationFamily.act q b (zmodTranslationFamily.base q))))) true =
      (PNat.val q : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [zmodGADDHAttacker, ProbComp.eval_pure, Game.succProbability]
  rw [PMF.bind_apply]
  simp_rw [hmid]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- On any fixed `q`, `zmodGADDHAttacker` achieves exact GA-DDH advantage `1 - 1 / q`. -/
theorem advantage_gaDDH_zmodGADDHAttacker_const (q : zmodTranslationFamily.Desc) (n : ℕ) :
    Game.advantage (zmodTranslationFamily.gaDDHRealGame (fun _ => PMF.pure q) zmodGADDHAttacker n)
      (zmodTranslationFamily.gaDDHRandomGame (fun _ => PMF.pure q) zmodGADDHAttacker n) =
      1 - (PNat.val q : ℝ≥0)⁻¹ := by
  have hle : (PNat.val q : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast q.pos)
  rw [gaDDHRealGame_zmodGADDHAttacker]
  have hrand : Game.succProbability
      (zmodTranslationFamily.gaDDHRandomGame (fun _ => PMF.pure q) zmodGADDHAttacker n) =
      (PNat.val q : ℝ≥0)⁻¹ := by
    simpa only [GroupActionFamily.gaDDHRandomGame, Game.withSetup, PMF.pure_bind] using
      succProbability_gaDDHRandom_zmodGADDHAttacker q n
  have htrue : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  simp only [Game.advantage, htrue, hrand, NNReal.nnDist_eq, max_eq_left_iff,
    tsub_eq_zero_of_le hle, zero_le]

/-- Whenever every supported modulus at parameter `n` satisfies `2 ≤ q`, `zmodGADDHAttacker`
achieves GA-DDH advantage at least `1 / 2`. -/
theorem half_le_advantage_gaDDH_zmodGADDHAttacker
    {setup : ℕ → PMF zmodTranslationFamily.Desc} {n : ℕ}
    (hq : ∀ q ∈ (setup n).support, 2 ≤ PNat.val q) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (zmodTranslationFamily.gaDDHRealGame setup zmodGADDHAttacker n)
        (zmodTranslationFamily.gaDDHRandomGame setup zmodGADDHAttacker n) := by
  have hrand : Game.succProbability
      (zmodTranslationFamily.gaDDHRandomGame setup zmodGADDHAttacker n) ≤ 1 / 2 :=
    Game.succProbability_withSetup_le _ _ fun q hqmem => by
      rw [Experiment.succProbability, succProbability_gaDDHRandom_zmodGADDHAttacker]
      simpa only [one_div] using inv_anti₀ (by norm_num) (by exact_mod_cast hq q hqmem)
  rw [show (1 / 2 : ℝ≥0) = 1 - 1 / 2 from (tsub_eq_of_eq_add (by norm_num)).symm]
  exact Game.tsub_le_advantage_of_le
    (by simp [gaDDHRealGame_zmodGADDHAttacker, Game.succProbability]) hrand

/-- **`GADDH` fails on `zmodTranslationFamily`** whenever every supported modulus satisfies
`2 ≤ q`: `zmodGADDHAttacker` has advantage at least `1 / 2` at every parameter `n`. -/
theorem not_gaDDH_zmodTranslationFamily {setup : ℕ → PMF zmodTranslationFamily.Desc}
    (hq : ∀ n, ∀ q ∈ (setup n).support, 2 ≤ PNat.val q) :
    ¬ zmodTranslationFamily.GADDH setup := fun h =>
  not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le (h zmodGADDHAttacker isPPT_zmodGADDHAttacker) fun n =>
      half_le_advantage_gaDDH_zmodGADDHAttacker (hq n))

end Cslib.Crypto
