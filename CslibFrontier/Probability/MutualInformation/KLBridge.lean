/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Independence
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Mutual Information, KL Divergence in Bits, and TVD Bridges

General discrete information-theoretic and statistical-distance lemmas for finite probability mass
functions (`PMF`), bridging `Cslib.Probability.MutualInformation`, `Cslib.Probability.Entropy`,
and total variation distance (`dist`):

## Main definitions

* `Cslib.Probability.MutualInformation.klDivBits`: `ℝ≥0∞`-valued Kullback–Leibler divergence
  in bits (`log₂`) via `InformationTheory.klDiv`.
* `Cslib.Probability.MutualInformation.condLaw`: conditional law of an observable given
  a conditioning observable under a joint `PMF`.
* `Cslib.Probability.MutualInformation.CondIndep`: conditional independence characterized
  by vanishing conditional mutual information.
* `Cslib.Probability.MutualInformation.tuplePrefix`,
  `Cslib.Probability.MutualInformation.maskedPrefix`: prefixes and option-masked prefixes
  of finite tuples.

## Main results

* `Cslib.Probability.MutualInformation.pinsker_bits`: Pinsker's inequality in bits.
* `Cslib.Probability.MutualInformation.condMutualInfo_eq_expected_klDivBits`: identity
  expressing conditional mutual information as expected conditional KL divergence in bits.
* `Cslib.Probability.MutualInformation.expected_tvd_le_sqrt_condMutualInfo`: combined
  Jensen, Pinsker, and KL-to-mutual-information bound on expected conditional total variation
  distance.
* `Cslib.Probability.MutualInformation.condMutualInfo_le_of_condIndep_left` and
  `Cslib.Probability.MutualInformation.condMutualInfo_le_of_condIndep_right`:
  monotonicity of conditional mutual information under conditional independence.
* `Cslib.Probability.MutualInformation.tvd_chain_rule_pair`,
  `Cslib.Probability.MutualInformation.tvd_chain_rule`,
  `Cslib.Probability.MutualInformation.tvd_le_expected_cond_tvd`: two-step and `n`-tuple
  chain rules and conditioning bounds for total variation distance.
* `Cslib.Probability.MutualInformation.condMutualInfo_uniform_prefix_le` and
  `Cslib.Probability.MutualInformation.condMutualInfo_uniform_indep_copies_le`:
  chain-rule symmetry bounds for uniformly sampled prefixes and independent copies.
-/

public section

namespace Cslib.Probability.MutualInformation

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {Ω α β γ δ : Type*}

/-! ### Conditional laws and KL divergence in bits -/

/-- The conditional distribution of observable `A` given `C = c` under `ν : PMF Ω`, defaulting
to the marginal of `A` when `(ν.map C) c = 0`. -/
noncomputable def condLaw (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (c : γ) : PMF α :=
  conditionalSnd (ν.map fun ω ↦ (C ω, A ω)) c

/-- Kullback–Leibler divergence in bits (`log₂`) for probability mass functions, defined via
Mathlib's `InformationTheory.klDiv` divided by `Real.log 2`. Equals `⊤` whenever `p.support` is
not contained in `q.support`. -/
noncomputable def klDivBits (p q : PMF α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  InformationTheory.klDiv p.toMeasure q.toMeasure / ENNReal.ofReal (Real.log 2)

/-- Conditional independence `A ⊥ B | C` under `ν : PMF Ω`, expressed as vanishing conditional
mutual information `I(A; B | C) = 0`. -/
def CondIndep [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) : Prop :=
  condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) = 0

/-- Conditional independence `A ⊥ B | C` holds iff `I(A; B | C) = 0`. -/
theorem condIndep_iff [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    CondIndep ν A B C ↔ condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) = 0 :=
  Iff.rfl

/-- `klDivBits p q` is finite iff `p.support ⊆ q.support`. -/
theorem klDivBits_ne_top_iff [Finite α] {p q : PMF α} :
    klDivBits p q ≠ ⊤ ↔ p.support ⊆ q.support := by
  let : MeasurableSpace α := ⊤
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ne0 : ENNReal.ofReal (Real.log 2) ≠ 0 := by
    simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hlog_pos
  constructor
  · intro hne
    refine PMF.klDiv_toMeasure_ne_top_iff.mp fun htop ↦ hne ?_
    rw [klDivBits, htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  · intro h
    exact ENNReal.div_ne_top (PMF.klDiv_toMeasure_ne_top_iff.mpr h) hlog_ne0

/-- `klDivBits p q = ⊤` when `p.support` is not contained in `q.support`. -/
theorem klDivBits_eq_top_of_not_support_subset [Finite α] {p q : PMF α}
    (h : ¬ p.support ⊆ q.support) : klDivBits p q = ⊤ :=
  not_ne_iff.mp fun hne ↦ h (klDivBits_ne_top_iff.mp hne)

/-- The KL divergence in bits of a PMF from itself is zero. -/
theorem klDivBits_self (p : PMF α) : klDivBits p p = 0 := by
  let : MeasurableSpace α := ⊤
  simp [klDivBits, InformationTheory.klDiv_self]

/-- Finite-sum formula for `(klDivBits p q).toReal` in bits (`Real.logb 2`). -/
theorem toReal_klDivBits_eq_sum [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    (klDivBits p q).toReal =
      ∑ a : α, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal) := by
  let : MeasurableSpace α := ⊤
  rw [klDivBits, ENNReal.toReal_div, PMF.toReal_klDiv_toMeasure h,
    ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
  simp only [Real.logb, mul_div_assoc, Finset.sum_div]

/-- Unconditional `ℝ≥0∞`-valued Pinsker inequality in bits:
`ENNReal.ofReal (2 * dist p q ^ 2) ≤ klDivBits p q`. -/
theorem ofReal_two_mul_dist_sq_le_klDivBits [Fintype α] (p q : PMF α) :
    ENNReal.ofReal (2 * dist p q ^ 2) ≤ klDivBits p q := by
  let : MeasurableSpace α := ⊤
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog_ne0 : ENNReal.ofReal (Real.log 2) ≠ 0 := by
    simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hlog_pos
  rw [klDivBits, ENNReal.le_div_iff_mul_le (Or.inl hlog_ne0) (Or.inl ENNReal.ofReal_ne_top)]
  calc ENNReal.ofReal (2 * dist p q ^ 2) * ENNReal.ofReal (Real.log 2)
      ≤ ENNReal.ofReal (2 * dist p q ^ 2) * 1 := by
        gcongr
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlog_le
    _ = ENNReal.ofReal (2 * dist p q ^ 2) := mul_one _
    _ ≤ InformationTheory.klDiv p.toMeasure q.toMeasure := PMF.ofReal_two_mul_dist_sq_le_klDiv p q

/-- Pinsker's inequality in bits: `dist p q ≤ √((klDivBits p q).toReal / 2)`. -/
theorem pinsker_bits [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt ((klDivBits p q).toReal / 2) := by
  have hle := ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (klDivBits_ne_top_iff.mpr h)
    |>.mpr (ofReal_two_mul_dist_sq_le_klDivBits p q)
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  exact Real.le_sqrt_of_sq_le (by linarith)

/-! ### Conditional law helpers -/

/-- Unfolding of `condLaw` in terms of `conditionalSnd`. -/
theorem condLaw_eq_conditionalSnd (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (c : γ) :
    condLaw ν C A c = conditionalSnd (ν.map fun ω ↦ (C ω, A ω)) c := by rfl

/-- On a supported conditioning value `c`, `condLaw ν C A c a` is the normalized joint mass. -/
theorem condLaw_apply (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) {c : γ}
    (hc : c ∈ (ν.map C).support) (a : α) :
    condLaw ν C A c a = (ν.map fun ω ↦ (C ω, A ω)) (c, a) / (ν.map C) c := by
  have hfst : (ν.map fun ω ↦ (C ω, A ω)).map Prod.fst = ν.map C := by
    rw [PMF.map_comp]; rfl
  have hc' : c ∈ ((ν.map fun ω ↦ (C ω, A ω)).map Prod.fst).support := by rwa [hfst]
  rw [condLaw, conditionalSnd_apply _ _ hc', hfst]

/-- Multiplying the marginal of `C` by `condLaw ν C A` recovers the joint mass of `(C, A)`. -/
theorem marginal_mul_condLaw (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (c : γ) (a : α) :
    (ν.map C) c * condLaw ν C A c a = (ν.map fun ω ↦ (C ω, A ω)) (c, a) := by
  have hfst : (ν.map fun ω ↦ (C ω, A ω)).map Prod.fst = ν.map C := by
    rw [PMF.map_comp]; rfl
  unfold condLaw
  simpa only [hfst] using marginal_mul_conditionalSnd (ν.map fun ω ↦ (C ω, A ω)) c a

/-- Conditioning on an additional observable `(C, B)` can only shrink the support of `condLaw`. -/
theorem support_condLaw_subset (ν : PMF Ω) (C : Ω → γ) (B : Ω → β) (A : Ω → α)
    {c : γ} {b : β} (hcb : (c, b) ∈ (ν.map fun ω ↦ (C ω, B ω)).support) :
    (condLaw ν (fun ω ↦ (C ω, B ω)) A (c, b)).support ⊆ (condLaw ν C A c).support := by
  intro a ha
  have hcb_ne : (ν.map fun ω ↦ (C ω, B ω)) (c, b) ≠ 0 := (PMF.mem_support_iff _ _).mp hcb
  have ha_ne : condLaw ν (fun ω ↦ (C ω, B ω)) A (c, b) a ≠ 0 := (PMF.mem_support_iff _ _).mp ha
  have hjoint : (ν.map fun ω ↦ ((C ω, B ω), A ω)) ((c, b), a) ≠ 0 := by
    rw [← marginal_mul_condLaw]
    exact mul_ne_zero hcb_ne ha_ne
  obtain ⟨ω, hω, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hjoint)
  have hc_eq : C ω = c := congrArg (Prod.fst ∘ Prod.fst) heq
  have ha_eq : A ω = a := congrArg Prod.snd heq
  have hca_ne : (ν.map fun ω ↦ (C ω, A ω)) (c, a) ≠ 0 :=
    (PMF.mem_support_iff _ _).mp <| (PMF.mem_support_map_iff _ _ _).mpr
      ⟨ω, hω, Prod.ext hc_eq ha_eq⟩
  have hmul : (ν.map C) c * condLaw ν C A c a ≠ 0 := by
    rwa [marginal_mul_condLaw]
  exact (PMF.mem_support_iff _ _).mpr (mul_ne_zero_iff.mp hmul).2

/-- On a supported conditioning value `c`, `condLaw ν C A c` is the pushforward of the posterior
distribution on `Ω`. -/
theorem condLaw_eq_map_conditionalSnd (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) {c : γ}
    (hc : c ∈ (ν.map C).support) :
    condLaw ν C A c = (conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map A := by
  classical
  have hfst : (ν.map fun ω ↦ (C ω, ω)).map Prod.fst = ν.map C := by rw [PMF.map_comp]; rfl
  have hc' : c ∈ ((ν.map fun ω ↦ (C ω, ω)).map Prod.fst).support := by rwa [hfst]
  ext a
  rw [condLaw_apply ν C A hc]
  have hterm (ω : Ω) :
      (if a = A ω then conditionalSnd (ν.map fun ω' ↦ (C ω', ω')) c ω else 0) =
        (if (c, a) = (C ω, A ω) then ν ω else 0) / (ν.map C) c := by
    by_cases hA : a = A ω
    · rw [ite_eq_left hA, conditionalSnd_apply _ _ hc', hfst]
      rw [PMF.map_apply, tsum_eq_single ω (fun ω' hω' ↦ by simp [Ne.symm hω'])]
      by_cases hC : c = C ω
      · simp [hC, hA]
      · have hne1 : (c, ω) ≠ (C ω, ω) := fun h ↦ hC (congrArg Prod.fst h)
        have hne2 : (c, a) ≠ (C ω, A ω) := fun h ↦ hC (congrArg Prod.fst h)
        rw [ite_eq_right hne1, ite_eq_right hne2]
    · have hpair : ¬ ((c, a) = (C ω, A ω)) := fun h ↦ hA (congrArg Prod.snd h)
      rw [ite_eq_right hA, ite_eq_right hpair, ENNReal.zero_div]
  conv_lhs => rw [PMF.map_apply]
  conv_rhs => rw [PMF.map_apply, tsum_congr hterm]
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  congr 1
  exact tsum_congr fun _ ↦ by split_ifs <;> rfl

/-- Conditioning a pairing bind on a supported first coordinate recovers its kernel. -/
theorem condLaw_bind_pair (p : PMF γ) (K : γ → PMF α) {c : γ} (hc : c ∈ p.support) :
    condLaw (p.bind fun x ↦ (K x).map (x, ·)) Prod.fst Prod.snd c = K c := by
  have hid : (p.bind fun x ↦ (K x).map (x, ·)).map (fun ω ↦ (ω.1, ω.2)) =
      p.bind fun x ↦ (K x).map (x, ·) := PMF.map_id _
  rw [condLaw, hid, conditionalSnd_bind_pair p K c hc]

/-! ### Entropy, Mutual Information, and KL Divergence Identities -/

/-- Conditional mutual information is bounded above by the entropy of the second variable. -/
theorem condMutualInfo_le_entropy_snd_obs [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) ≤ entropy (ν.map B) := by
  have h1 := condMutualInfo_le_conditionalEntropy_snd (ν.map fun ω ↦ (C ω, A ω, B ω))
  have h2 := conditionalEntropy_le_entropy_map_snd
    ((ν.map fun ω ↦ (C ω, A ω, B ω)).map (Prod.map id Prod.snd))
  have hB : (((ν.map fun ω ↦ (C ω, A ω, B ω)).map (Prod.map id Prod.snd)).map Prod.snd) =
      ν.map B := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hB] at h2
  exact h1.trans h2

/-- Conditioning on a conditionally independent variable `D` (`A ⊥ D | C`) cannot decrease
mutual information: `I(A; B | C) ≤ I(A; B | C, D)`. -/
theorem condMutualInfo_le_of_condIndep_left [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ)
    (hind : CondIndep ν A D C) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) := by
  have h1 := condMutualInfo_map_prodMk_right_eq_add ν C A D B
  have h2 := condMutualInfo_map_prodMk_right_eq_add ν C A B D
  have hswap : condMutualInfo (ν.map fun ω ↦ (C ω, A ω, (D ω, B ω))) =
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, (B ω, D ω))) :=
    condMutualInfo_map_congr ν C A Prod.swap_injective (fun _ _ ↦ rfl)
  have hnn := condMutualInfo_nonneg (ν.map fun ω ↦ ((C ω, B ω), A ω, D ω))
  rw [CondIndep] at hind
  linarith

/-- Conditioning on a variable `D` independent given `(B, C)` cannot increase mutual
information: `I(A; B | C, D) ≤ I(A; B | C)`. -/
theorem condMutualInfo_le_of_condIndep_right [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ)
    (hind : CondIndep ν A D (fun ω ↦ (C ω, B ω))) :
    condMutualInfo (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) := by
  have hswap : condMutualInfo (ν.map fun ω ↦ ((C ω, B ω), D ω, A ω)) = 0 := by
    rw [condMutualInfo_map_swap]
    exact hind
  exact condMutualInfo_map_pair_snd_le_of_eq_zero ν C D A B hswap

/-- Conditional independence from conditional-law invariance: if `condLaw ν (C, B) A (c, b)`
equals `condLaw ν C A c` on every supported `(c, b)`, then `A ⊥ B | C`. -/
theorem condIndep_of_condLaw_eq [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (h : ∀ c b, (c, b) ∈ (ν.map fun ω ↦ (C ω, B ω)).support →
      condLaw ν (fun ω ↦ (C ω, B ω)) A (c, b) = condLaw ν C A c) :
    CondIndep ν A B C := by
  rw [CondIndep]
  refine condMutualInfo_eq_zero_of_apply_eq_mul (ν.map fun ω ↦ (C ω, A ω, B ω))
    (fun c a ↦ condLaw ν C A c a) (fun c b ↦ (ν.map fun ω ↦ (C ω, B ω)) (c, b)) ?_
  intro c a b
  have hre : (ν.map fun ω ↦ (C ω, A ω, B ω)) (c, a, b) =
      (ν.map fun ω ↦ ((C ω, B ω), A ω)) ((c, b), a) := by
    classical
    simp only [PMF.map_apply, Prod.mk.injEq]
    exact tsum_congr fun ω ↦ by
      by_cases h1 : c = C ω <;> by_cases h2 : a = A ω <;> by_cases h3 : b = B ω <;>
        simp [h1, h2, h3]
  rw [hre, ← marginal_mul_condLaw ν (fun ω ↦ (C ω, B ω)) A (c, b) a, mul_comm]
  by_cases hcb : (ν.map fun ω ↦ (C ω, B ω)) (c, b) = 0
  · simp [hcb]
  · rw [h c b ((PMF.mem_support_iff _ _).mpr hcb)]

private theorem entropy_map_pair_indep {Ω' α' β' τ : Type*} [Finite β'] [Finite τ]
    (ν : PMF Ω') (X : Ω' → α') (D : Ω' → β') (f : α' → τ)
    (hind : ν.map (fun ω ↦ (X ω, D ω)) =
      (ν.map X).bind fun x ↦ (ν.map D).map (x, ·)) :
    entropy (ν.map fun ω ↦ (f (X ω), D ω)) =
      entropy (ν.map fun ω ↦ f (X ω)) + entropy (ν.map D) := by
  have hmap : (ν.map fun ω ↦ (f (X ω), D ω)) =
      (ν.map fun ω ↦ (X ω, D ω)).map (Prod.map f id) := by
    rw [PMF.map_comp]; rfl
  rw [hmap, hind, PMF.map_bind]
  have hstep : ((ν.map X).bind fun x ↦ ((ν.map D).map (x, ·)).map (Prod.map f id)) =
      (ν.map fun ω ↦ f (X ω)).bind fun y ↦ (ν.map D).map (y, ·) := by
    have hcomp : ν.map (fun ω ↦ f (X ω)) = (ν.map X).map f := by rw [PMF.map_comp]; rfl
    conv_rhs => rw [hcomp, PMF.bind_map]
    refine congrArg _ (funext fun x ↦ ?_)
    rw [PMF.map_comp]; rfl
  rw [hstep, entropy_prod]

/-- Conditioning on an independent variable does not change conditional mutual information. -/
theorem condMutualInfo_map_indep_cond [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (A : Ω → α) (B : Ω → β)
    (hind : ν.map (fun ω ↦ ((C ω, A ω, B ω), D ω)) =
      (ν.map fun ω ↦ (C ω, A ω, B ω)).bind fun x ↦ (ν.map D).map (x, ·)) :
    condMutualInfo (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) =
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map]
  have e1 : entropy (ν.map fun ω ↦ ((C ω, D ω), A ω)) =
      entropy (ν.map fun ω ↦ ((C ω, A ω), D ω)) :=
    entropy_map_eq_of_comp ν (e := fun p : (γ × α) × δ ↦ ((p.1.1, p.2), p.1.2))
      (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl) (fun _ _ ↦ rfl)
  have e2 : entropy (ν.map fun ω ↦ ((C ω, D ω), B ω)) =
      entropy (ν.map fun ω ↦ ((C ω, B ω), D ω)) :=
    entropy_map_eq_of_comp ν (e := fun p : (γ × β) × δ ↦ ((p.1.1, p.2), p.1.2))
      (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl) (fun _ _ ↦ rfl)
  have e3 : entropy (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) =
      entropy (ν.map fun ω ↦ ((C ω, A ω, B ω), D ω)) :=
    entropy_map_eq_of_comp ν (e := fun p : (γ × α × β) × δ ↦ ((p.1.1, p.2), p.1.2))
      (fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h ↦ by cases h; rfl) (fun _ _ ↦ rfl)
  have h1 : entropy (ν.map fun ω ↦ ((C ω, A ω), D ω)) =
      entropy (ν.map fun ω ↦ (C ω, A ω)) + entropy (ν.map D) :=
    entropy_map_pair_indep ν (fun ω ↦ (C ω, A ω, B ω)) D (fun x ↦ (x.1, x.2.1)) hind
  have h2 : entropy (ν.map fun ω ↦ ((C ω, B ω), D ω)) =
      entropy (ν.map fun ω ↦ (C ω, B ω)) + entropy (ν.map D) :=
    entropy_map_pair_indep ν (fun ω ↦ (C ω, A ω, B ω)) D (fun x ↦ (x.1, x.2.2)) hind
  have h3 : entropy (ν.map fun ω ↦ ((C ω, A ω, B ω), D ω)) =
      entropy (ν.map fun ω ↦ (C ω, A ω, B ω)) + entropy (ν.map D) :=
    entropy_map_pair_indep ν (fun ω ↦ (C ω, A ω, B ω)) D id hind
  have h4 : entropy (ν.map fun ω ↦ (C ω, D ω)) =
      entropy (ν.map C) + entropy (ν.map D) :=
    entropy_map_pair_indep ν (fun ω ↦ (C ω, A ω, B ω)) D Prod.fst hind
  rw [e1, e2, e3, h1, h2, h3, h4]
  ring

/-- Conditional mutual information splits over an additional conditioning variable `D`:
`I(A; B | (C, D)) = ∑ d, Pr[D = d] · I(A; B | C, D = d)`. -/
theorem condMutualInfo_eq_sum_condMutualInfo [Fintype δ] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (D : Ω → δ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ ((D ω, C ω), A ω, B ω)) =
      ∑ d : δ, ((ν.map D) d).toReal *
        condMutualInfo
          ((conditionalSnd (ν.map fun ω ↦ (D ω, ω)) d).map fun ω ↦ (C ω, A ω, B ω)) := by
  have hC := entropy_map_prodMk_eq_add_sum ν D C
  have hCA := entropy_map_prodMk_eq_add_sum ν D (fun ω ↦ (C ω, A ω))
  have hCB := entropy_map_prodMk_eq_add_sum ν D (fun ω ↦ (C ω, B ω))
  have hCAB := entropy_map_prodMk_eq_add_sum ν D (fun ω ↦ (C ω, A ω, B ω))
  have eCA : entropy (ν.map fun ω ↦ ((D ω, C ω), A ω)) =
      entropy (ν.map fun ω ↦ (D ω, (C ω, A ω))) :=
    entropy_map_eq_of_comp ν (e := (Equiv.prodAssoc δ γ α).symm)
      (Equiv.prodAssoc δ γ α).symm.injective (fun _ _ ↦ rfl)
  have eCB : entropy (ν.map fun ω ↦ ((D ω, C ω), B ω)) =
      entropy (ν.map fun ω ↦ (D ω, (C ω, B ω))) :=
    entropy_map_eq_of_comp ν (e := (Equiv.prodAssoc δ γ β).symm)
      (Equiv.prodAssoc δ γ β).symm.injective (fun _ _ ↦ rfl)
  have eCAB : entropy (ν.map fun ω ↦ ((D ω, C ω), A ω, B ω)) =
      entropy (ν.map fun ω ↦ (D ω, (C ω, A ω, B ω))) :=
    entropy_map_eq_of_comp ν (e := (Equiv.prodAssoc δ γ (α × β)).symm)
      (Equiv.prodAssoc δ γ (α × β)).symm.injective (fun _ _ ↦ rfl)
  rw [condMutualInfo_map, eCA, eCB, eCAB, hC, hCA, hCB, hCAB]
  simp only [condMutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Conditional mutual information equals expected conditional KL divergence in bits:
`I(A; B | C) = E_{(C, B)} [ D_2(dist(A | C, B) ‖ dist(A | C)) ]`. -/
theorem condMutualInfo_eq_expected_klDivBits [Fintype γ] [Fintype β] [Finite α]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ cb : γ × β, ((ν.map fun ω ↦ (C ω, B ω)) cb).toReal *
        (klDivBits (condLaw ν (fun ω ↦ (C ω, B ω)) A cb) (condLaw ν C A cb.1)).toReal := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : MeasurableSpace α := ⊤
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [condMutualInfo_eq_sum_mutualInfo ν C A B, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : (ν.map C) c = 0
  · have hcb0 : ∀ b : β, (ν.map fun ω ↦ (C ω, B ω)) (c, b) = 0 := fun b ↦ by
      rw [← marginal_mul_condLaw, hc, zero_mul]
    simp [hc, hcb0]
  have hc_supp : c ∈ (ν.map C).support := (PMF.mem_support_iff _ _).mpr hc
  let νc : PMF Ω := conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c
  let μ : PMF β := condLaw ν C B c
  let P : β → PMF α := fun b ↦ condLaw ν (fun ω ↦ (C ω, B ω)) A (c, b)
  let Q : PMF α := condLaw ν C A c
  have hdisint : μ.bind (fun b ↦ (P b).map (·, b)) = νc.map (fun ω ↦ (A ω, B ω)) := by
    ext ⟨a, b⟩
    have hbind : (μ.bind fun b' ↦ (P b').map (·, b')) (a, b) = μ b * P b a := by
      rw [PMF.bind_apply, tsum_eq_single b]
      · rw [PMF.map_apply, tsum_eq_single a]
        · simp
        · intro a' ha'; simp [ha'.symm]
      · intro b' hb'
        have h0 : ((P b').map (·, b')) (a, b) = 0 := by
          simp [PMF.map_apply, hb'.symm]
        simp [h0]
    have hmul : (ν.map C) c * (μ.bind (fun b' ↦ (P b').map (·, b'))) (a, b) =
        (ν.map C) c * (νc.map (fun ω ↦ (A ω, B ω))) (a, b) := by
      rw [hbind, ← mul_assoc, marginal_mul_condLaw, marginal_mul_condLaw,
        ← condLaw_eq_map_conditionalSnd ν C (fun ω ↦ (A ω, B ω)) hc_supp, marginal_mul_condLaw]
      simp only [PMF.map_apply, Prod.mk.injEq]
      exact tsum_congr fun ω ↦ by
        by_cases h1 : c = C ω <;> by_cases h2 : a = A ω <;> by_cases h3 : b = B ω <;>
          simp [h1, h2, h3]
    exact ((ENNReal.mul_right_inj hc (PMF.apply_ne_top _ _)).mp hmul)
  have hmix : μ.bind P = Q := by
    have h1 := congrArg (·.map Prod.fst) hdisint
    rw [map_fst_bind_prodMk, PMF.map_comp] at h1
    exact h1.trans (condLaw_eq_map_conditionalSnd ν C A hc_supp).symm
  have hQ : ∀ b ∈ μ.support, (P b).support ⊆ Q.support := fun b hb ↦ by
    have hcb_ne : (ν.map fun ω ↦ (C ω, B ω)) (c, b) ≠ 0 := by
      rw [← marginal_mul_condLaw]
      exact mul_ne_zero hc ((PMF.mem_support_iff _ _).mp hb)
    exact support_condLaw_subset ν C B A ((PMF.mem_support_iff _ _).mpr hcb_ne)
  have hmi := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub μ P (Q := Q) hQ
  rw [hdisint, hmix, InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero] at hmi
  have hmi_eq : mutualInfo (νc.map fun ω ↦ (A ω, B ω)) =
      ∑ b : β, (μ b).toReal * (klDivBits (P b) Q).toReal := by
    apply mul_right_cancel₀ hlog.ne'
    rw [hmi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [klDivBits, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog.le,
      mul_div_assoc', div_mul_cancel₀ _ hlog.ne']
  rw [hmi_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_condLaw]

/-- **Jensen + Pinsker + KL-MI Bridge**: the expected statistical distance between
`dist(A | C, B)` and `dist(A | C)` is at most `√(I(A; B | C) / 2)`. -/
theorem expected_tvd_le_sqrt_condMutualInfo [Fintype γ] [Fintype β] [Fintype α]
    (ν : PMF Ω) (C : Ω → γ) (B : Ω → β) (A : Ω → α) :
    ∑ cb : γ × β, ((ν.map fun ω ↦ (C ω, B ω)) cb).toReal *
        dist (condLaw ν (fun ω ↦ (C ω, B ω)) A cb) (condLaw ν C A cb.1) ≤
      Real.sqrt (condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) / 2) := by
  let pCB := ν.map fun ω ↦ (C ω, B ω)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (γ × β))
    (r := fun cb ↦ (pCB cb).toReal *
      dist (condLaw ν (fun ω ↦ (C ω, B ω)) A cb) (condLaw ν C A cb.1))
    (f := fun cb ↦ (pCB cb).toReal)
    (g := fun cb ↦ (pCB cb).toReal * ((klDivBits (condLaw ν (fun ω ↦ (C ω, B ω)) A cb)
      (condLaw ν C A cb.1)).toReal / 2))
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg zero_le_two))
    (fun cb _ ↦ by
      by_cases hcb : pCB cb = 0
      · simp [hcb]
      · have hsup := support_condLaw_subset ν C B A ((PMF.mem_support_iff _ _).mpr hcb)
        have hp := pinsker_bits hsup
        have hsq : dist (condLaw ν (fun ω ↦ (C ω, B ω)) A cb) (condLaw ν C A cb.1) ^ 2 ≤
            (klDivBits (condLaw ν (fun ω ↦ (C ω, B ω)) A cb) (condLaw ν C A cb.1)).toReal / 2 := by
          have hnn : 0 ≤ (klDivBits (condLaw ν (fun ω ↦ (C ω, B ω)) A cb)
              (condLaw ν C A cb.1)).toReal / 2 := by positivity
          have := Real.sq_sqrt hnn
          nlinarith [dist_nonneg (x := condLaw ν (fun ω ↦ (C ω, B ω)) A cb)
            (y := condLaw ν C A cb.1)]
        have hp_nn : 0 ≤ (pCB cb).toReal := ENNReal.toReal_nonneg
        nlinarith [sq_nonneg (pCB cb).toReal])
  rw [sum_toReal, one_mul] at hcs
  have hkl : ∑ cb : γ × β, (pCB cb).toReal *
      ((klDivBits (condLaw ν (fun ω ↦ (C ω, B ω)) A cb) (condLaw ν C A cb.1)).toReal / 2) =
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) / 2 := by
    rw [condMutualInfo_eq_expected_klDivBits ν C A B, Finset.sum_div]
    refine Finset.sum_congr rfl fun cb _ ↦ by ring
  rw [hkl] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-! ### Total Variation Distance Inequalities and Chain Rules -/

/-- Two-step weak chain rule for total variation distance on pairs `(X, Y)`:
`‖P - Q‖_tvd ≤ ‖P_X - Q_X‖_tvd + E_{x ~ P_X} ‖P_{Y|X=x} - Q_{Y|X=x}‖_tvd`. -/
theorem tvd_chain_rule_pair [Fintype α] [Fintype β] (P Q : PMF (α × β)) :
    dist P Q ≤ dist (P.map Prod.fst) (Q.map Prod.fst) +
      ∑ a : α, ((P.map Prod.fst) a).toReal * dist (conditionalSnd P a) (conditionalSnd Q a) := by
  let M : PMF (α × β) := (P.map Prod.fst).bind fun a ↦ (conditionalSnd Q a).map (a, ·)
  have hPM : dist P M =
      ∑ a : α, ((P.map Prod.fst) a).toReal * dist (conditionalSnd P a) (conditionalSnd Q a) := by
    conv_lhs => rw [← bind_conditionalSnd P]
    exact dist_bind_pair (P.map Prod.fst) (conditionalSnd P) (conditionalSnd Q)
  have hMQ : dist M Q ≤ dist (P.map Prod.fst) (Q.map Prod.fst) := by
    conv_lhs => rw [← bind_conditionalSnd Q]
    exact dist_bind_le (P.map Prod.fst) (Q.map Prod.fst) fun a ↦ (conditionalSnd Q a).map (a, ·)
  linarith [dist_triangle P M Q]

/-- Prefix projection of an `n`-tuple up to index `i : Fin n`. -/
@[expose] def tuplePrefix {n : ℕ} {X : Fin n → Type*} (i : Fin n) (x : (j : Fin n) → X j) :
    (j : Fin i.val) → X (Fin.castLE i.isLt.le j) :=
  fun j ↦ x (Fin.castLE i.isLt.le j)

/-- Chain rule for total variation distance on finite `n`-tuples. -/
theorem tvd_chain_rule :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)]
      (μ ν : PMF ((i : Fin n) → X i)),
      dist μ ν ≤ ∑ i : Fin n,
        ∑ p : ((j : Fin i.val) → X (Fin.castLE i.isLt.le j)),
          ((μ.map (tuplePrefix i)) p).toReal *
            dist (condLaw μ (tuplePrefix i) (fun x ↦ x i) p)
                 (condLaw ν (tuplePrefix i) (fun x ↦ x i) p)
  | 0, X, _, μ, ν => by
    have : Subsingleton ((i : Fin 0) → X i) := ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    have hμν : μ = ν := by
      ext x
      have h1 := μ.tsum_coe
      have h2 := ν.tsum_coe
      rw [tsum_fintype, Fintype.sum_subsingleton _ x] at h1 h2
      exact h1.trans h2.symm
    simp [hμν]
  | n + 1, X, _, μ, ν => by
    let splitEquiv : ((i : Fin (n + 1)) → X i) ≃
        (((j : Fin n) → X (Fin.castSucc j)) × X (Fin.last n)) :=
      { toFun := fun x ↦ (fun j ↦ x j.castSucc, x (Fin.last n))
        invFun := fun p i ↦ Fin.lastCases p.2 (fun j ↦ p.1 j) i
        left_inv := fun x ↦ funext fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨p, y⟩ ↦ by
          ext j
          · simp
          · simp }
    have hdist : dist μ ν = dist (μ.map splitEquiv) (ν.map splitEquiv) :=
      (dist_map_of_injective μ ν splitEquiv.injective).symm
    have hpair := tvd_chain_rule_pair (μ.map splitEquiv) (ν.map splitEquiv)
    have hfst_eq (ρ : PMF ((i : Fin (n + 1)) → X i)) :
        (ρ.map splitEquiv).map Prod.fst = ρ.map (fun x (j : Fin n) ↦ x j.castSucc) := by
      rw [PMF.map_comp]; rfl
    have hih := tvd_chain_rule (μ.map fun x (j : Fin n) ↦ x j.castSucc)
      (ν.map fun x (j : Fin n) ↦ x j.castSucc)
    rw [hdist]
    refine hpair.trans ?_
    rw [hfst_eq μ, hfst_eq ν, Fin.sum_univ_castSucc]
    refine add_le_add (hih.trans_eq ?_) ?_
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hm1 : (μ.map fun x (j : Fin n) ↦ x j.castSucc).map (tuplePrefix i) =
          μ.map (tuplePrefix i.castSucc) := by rw [PMF.map_comp]; rfl
      have hcl (ρ : PMF ((k : Fin (n + 1)) → X k)) :
          condLaw (ρ.map fun x (j : Fin n) ↦ x j.castSucc) (tuplePrefix i) (fun x ↦ x i) p =
            condLaw ρ (tuplePrefix i.castSucc) (fun x ↦ x i.castSucc) p := by
        simp only [condLaw, PMF.map_comp]; rfl
      rw [hm1, hcl μ, hcl ν]
    · have hlast_pref : (fun x : (k : Fin (n + 1)) → X k ↦ fun j : Fin n ↦ x j.castSucc) =
          tuplePrefix (Fin.last n) := rfl
      rw [hlast_pref]
      refine le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      have hcond (ρ : PMF ((k : Fin (n + 1)) → X k)) :
          conditionalSnd (ρ.map splitEquiv) p =
            condLaw ρ (tuplePrefix (Fin.last n)) (fun x ↦ x (Fin.last n)) p := rfl
      rw [hcond μ, hcond ν]

/-- If two joint distributions share the same first marginal, the statistical distance between
their second marginals is at most the expected conditional statistical distance. -/
theorem tvd_le_expected_cond_tvd [Fintype α] [Fintype γ] (P Q : PMF (γ × α))
    (hZ : P.map Prod.fst = Q.map Prod.fst) :
    dist (P.map Prod.snd) (Q.map Prod.snd) ≤
      ∑ z : γ, ((P.map Prod.fst) z).toReal * dist (conditionalSnd P z) (conditionalSnd Q z) := by
  calc
    dist (P.map Prod.snd) (Q.map Prod.snd) ≤ dist P Q := dist_map_le P Q Prod.snd
    _ = ∑ z : γ, ((P.map Prod.fst) z).toReal * dist (conditionalSnd P z) (conditionalSnd Q z) := by
      conv_lhs => rw [← bind_conditionalSnd P, ← bind_conditionalSnd Q, ← hZ]
      exact dist_bind_pair (P.map Prod.fst) (conditionalSnd P) (conditionalSnd Q)

/-- Distance of two staged distributions sharing the same first stage `seed` and same final kernel
`tail` reduces to the expected distance of the middle stage. -/
theorem dist_bind_middle_eq [Fintype α] [Fintype β] [Fintype γ]
    (seed : PMF α) (mid₁ mid₂ : α → PMF β) (tail : α → β → PMF γ) :
    dist (seed.bind fun a ↦ (mid₁ a).bind fun b ↦ (tail a b).map fun c ↦ (a, b, c))
         (seed.bind fun a ↦ (mid₂ a).bind fun b ↦ (tail a b).map fun c ↦ (a, b, c)) =
      ∑ a : α, (seed a).toReal * dist (mid₁ a) (mid₂ a) := by
  let L (mid : α → PMF β) : PMF (α × β) := seed.bind fun a ↦ (mid a).map (a, ·)
  let K : α × β → PMF (α × β × γ) := fun p ↦ (tail p.1 p.2).map fun c ↦ (p.1, p.2, c)
  have hrew (mid : α → PMF β) :
      (seed.bind fun a ↦ (mid a).bind fun b ↦ (tail a b).map fun c ↦ (a, b, c)) =
        (L mid).bind K := by
    simp only [L, K, PMF.bind_bind, PMF.bind_map]
    rfl
  have hle : dist ((L mid₁).bind K) ((L mid₂).bind K) ≤ dist (L mid₁) (L mid₂) :=
    dist_bind_le (L mid₁) (L mid₂) K
  have hproj (mid : α → PMF β) :
      ((L mid).bind K).map (fun t ↦ (t.1, t.2.1)) = L mid := by
    simp only [K, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg (L mid).bind (funext fun a ↦ PMF.map_const (tail a.1 a.2) a)).trans
      (PMF.bind_pure (L mid))
  have hge : dist (L mid₁) (L mid₂) ≤ dist ((L mid₁).bind K) ((L mid₂).bind K) := by
    simpa only [hproj] using dist_map_le ((L mid₁).bind K) ((L mid₂).bind K) (fun t ↦ (t.1, t.2.1))
  rw [hrew mid₁, hrew mid₂, le_antisymm hle hge]
  exact dist_bind_pair seed mid₁ mid₂

/-! ### General Symmetry Information Bounds -/

/-- Option-masked prefix of a tuple `x : Fin m → α` strictly before index `k : Fin m`. -/
@[expose] def maskedPrefix {m : ℕ} (x : Fin m → α) (k : Fin m) : Fin m → Option α :=
  fun j ↦ if j < k then some (x j) else none

/-- Chain rule for conditional mutual information over a finite tuple `X : Fin m → α`:
`∑ k : Fin m, I(X_k; B | (W, X_{< k})) = I(X; B | W)`. -/
theorem sum_condMutualInfo_maskedPrefix [Finite γ] [Finite α] [Finite β] :
    ∀ {m : ℕ} (ν : PMF Ω) (W : Ω → γ) (X : Ω → Fin m → α) (B : Ω → β),
      (∑ k : Fin m,
        condMutualInfo (ν.map fun ω ↦ ((W ω, maskedPrefix (X ω) k), X ω k, B ω))) =
      condMutualInfo (ν.map fun ω ↦ (W ω, X ω, B ω))
  | 0, ν, W, X, B => by
    have : Subsingleton (Fin 0 → α) := ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    have hdet : ∀ ω ∈ ν.support, X ω = (fun i ↦ Fin.elim0 i) := fun _ _ ↦ Subsingleton.elim _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [condMutualInfo_map_swap,
      condMutualInfo_map_eq_zero_of_determined ν W B X (fun _ ↦ fun i ↦ Fin.elim0 i) hdet]
  | m + 1, ν, W, X, B => by
    let Xinit : Ω → Fin m → α := fun ω j ↦ X ω j.castSucc
    let Xlast : Ω → α := fun ω ↦ X ω (Fin.last m)
    have hlast_cond :
        condMutualInfo (ν.map fun ω ↦ ((W ω, maskedPrefix (X ω) (Fin.last m)), Xlast ω, B ω)) =
          condMutualInfo (ν.map fun ω ↦ ((W ω, Xinit ω), Xlast ω, B ω)) := by
      refine condMutualInfo_map_congr_cond ν _ _ (e := Prod.map id
          (fun (f : Fin m → α) (j : Fin (m + 1)) ↦
            Fin.lastCases none (fun j' ↦ some (f j')) j)) ?_ ?_
      · refine Function.injective_id.prodMap fun f₁ f₂ hf ↦ funext fun j ↦ ?_
        have := congrFun hf j.castSucc
        simpa using this
      · intro ω _
        refine Prod.ext rfl (funext fun j ↦ ?_)
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [maskedPrefix]
        · simp [maskedPrefix, Xinit, Fin.castSucc_lt_last]
    have hinit_sum (k : Fin m) :
        condMutualInfo (ν.map fun ω ↦ ((W ω, maskedPrefix (X ω) k.castSucc), X ω k.castSucc, B ω)) =
          condMutualInfo (ν.map fun ω ↦ ((W ω, maskedPrefix (Xinit ω) k), Xinit ω k, B ω)) := by
      refine condMutualInfo_map_congr_cond ν _ _ (e := Prod.map id
          (fun (f : Fin m → Option α) (j : Fin (m + 1)) ↦ Fin.lastCases none f j)) ?_ ?_
      · refine Function.injective_id.prodMap fun f₁ f₂ hf ↦ funext fun j ↦ ?_
        have := congrFun hf j.castSucc
        simpa using this
      · intro ω _
        refine Prod.ext rfl (funext fun j ↦ ?_)
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have hnot : ¬ (Fin.last m < k.castSucc) := not_lt.mpr (Fin.le_last _)
          simp [maskedPrefix, hnot]
        · simp [maskedPrefix, Xinit]
    have hsplit : condMutualInfo (ν.map fun ω ↦ (W ω, X ω, B ω)) =
        condMutualInfo (ν.map fun ω ↦ (W ω, (Xinit ω, Xlast ω), B ω)) := by
      let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
        { toFun := fun p i ↦ Fin.lastCases p.2 p.1 i
          invFun := fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last m))
          left_inv := fun ⟨_, _⟩ ↦ by ext j <;> simp
          right_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
      rw [condMutualInfo_map_swap ν W X B,
        condMutualInfo_map_swap ν W (fun ω ↦ (Xinit ω, Xlast ω)) B]
      exact condMutualInfo_map_congr ν W B e.injective fun ω _ ↦
        funext fun i ↦ Fin.lastCases (by simp [e, Xlast]) (fun _ ↦ by simp [e, Xinit]) i
    rw [Fin.sum_univ_castSucc, hlast_cond, hsplit, condMutualInfo_map_prodMk_left_eq_add]
    congr 1
    rw [← sum_condMutualInfo_maskedPrefix ν W Xinit B]
    exact Finset.sum_congr rfl fun k _ ↦ hinit_sum k

private theorem indepUniform_swap_pair {Ω' α' β' : Type*} [Fintype β'] [Nonempty β']
    (ν : PMF Ω') (A : Ω' → α') (B : Ω' → β') (hB : IndepUniform ν A B) :
    ν.map (fun ω ↦ (B ω, A ω)) =
      (PMF.uniformOfFintype β').bind fun b ↦ (ν.map A).map (b, ·) := by
  have h := congrArg (·.map Prod.swap) hB.map_pair_eq
  simp only [PMF.map_comp, Function.comp_def, Prod.swap_prod_mk, PMF.map_bind] at h
  simpa only [PMF.map, Function.comp_def] using
    h.trans (PMF.bind_comm (ν.map A) (PMF.uniformOfFintype β') fun a b ↦ PMF.pure (b, a))

private theorem condMutualInfo_indepUniform_cond {ι ζ : Type*}
    [Fintype ι] [Nonempty ι] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → ζ) (K : Ω → ι) (hK : IndepUniform ν Z K)
    (C : ι → ζ → γ) (A : ι → ζ → α) (B : ι → ζ → β) :
    condMutualInfo (ν.map fun ω ↦ ((K ω, C (K ω) (Z ω)), A (K ω) (Z ω), B (K ω) (Z ω))) =
      (∑ k : ι, condMutualInfo (ν.map fun ω ↦ (C k (Z ω), A k (Z ω), B k (Z ω)))) /
        (Fintype.card ι : ℝ) := by
  rw [condMutualInfo_eq_sum_condMutualInfo ν K
    (fun ω ↦ C (K ω) (Z ω)) (fun ω ↦ A (K ω) (Z ω)) (fun ω ↦ B (K ω) (Z ω))]
  have hK_unif : ν.map K = PMF.uniformOfFintype ι := hK.map_snd
  have hterm (k : ι) :
      condMutualInfo ((conditionalSnd (ν.map fun ω ↦ (K ω, ω)) k).map fun ω ↦
          (C (K ω) (Z ω), A (K ω) (Z ω), B (K ω) (Z ω))) =
        condMutualInfo (ν.map fun ω ↦ (C k (Z ω), A k (Z ω), B k (Z ω))) := by
    have hk_supp : k ∈ (ν.map K).support := by rw [hK_unif]; exact mem_support_uniformOfFintype k
    have hcond_law : (conditionalSnd (ν.map fun ω ↦ (K ω, ω)) k).map Z = ν.map Z := by
      rw [← condLaw_eq_map_conditionalSnd ν K Z hk_supp, condLaw, indepUniform_swap_pair ν Z K hK,
        conditionalSnd_bind_pair _ _ k (mem_support_uniformOfFintype k)]
    have hK_eq : ∀ ω ∈ (conditionalSnd (ν.map fun ω ↦ (K ω, ω)) k).support, K ω = k :=
      fun ω hω ↦ eq_of_mem_support_conditionalSnd_map ν K hk_supp hω
    have hmap_eq : (conditionalSnd (ν.map fun ω ↦ (K ω, ω)) k).map (fun ω ↦
          (C (K ω) (Z ω), A (K ω) (Z ω), B (K ω) (Z ω))) =
        ((conditionalSnd (ν.map fun ω ↦ (K ω, ω)) k).map Z).map
          (fun z ↦ (C k z, A k z, B k z)) := by
      rw [PMF.map_comp]
      exact map_congr_on_support _ _ _ fun ω hω ↦ by simp [hK_eq ω hω]
    rw [hmap_eq, hcond_law, PMF.map_comp]
    rfl
  simp_rw [hterm, hK_unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← div_eq_inv_mul]

/-- **Prefix-Chain-Rule Symmetry Bound**: if `K : Ω → Fin (m + 1)` is uniform and independent
of `(M, B, W)` under `ν`, then
`I(M_K; B | K, W, M_{< K}) ≤ H(B) / (m + 1)`. -/
theorem condMutualInfo_uniform_prefix_le [Finite γ] [Finite α] [Finite β] {m : ℕ}
    (ν : PMF Ω) (W : Ω → γ) (M : Ω → Fin (m + 1) → α) (B : Ω → β) (K : Ω → Fin (m + 1))
    (hK : IndepUniform ν (fun ω ↦ (W ω, M ω, B ω)) K) :
    condMutualInfo (ν.map fun ω ↦ ((K ω, W ω, maskedPrefix (M ω) (K ω)), M ω (K ω), B ω)) ≤
      entropy (ν.map B) / (m + 1 : ℝ) := by
  have havg := condMutualInfo_indepUniform_cond ν (fun ω ↦ (W ω, M ω, B ω)) K hK
    (fun k t ↦ (t.1, maskedPrefix t.2.1 k)) (fun k t ↦ t.2.1 k) (fun _ t ↦ t.2.2)
  change condMutualInfo (ν.map fun ω ↦
      ((K ω, (W ω, maskedPrefix (M ω) (K ω))), M ω (K ω), B ω)) ≤ _
  rw [havg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, sum_condMutualInfo_maskedPrefix]
  exact div_le_div_of_nonneg_right (condMutualInfo_le_entropy_snd_obs ν M B W) (by positivity)

/-- **Independent-Copies Symmetry Bound**: if `K : Ω → Fin (m + 1)` is uniform and independent
of `(X, M, W)` under `ν`, and each coordinate `X_k` is conditionally independent of `X_{< k}`
given `W`, then `I(M; X_K | K, W) ≤ H(M) / (m + 1)`. -/
theorem condMutualInfo_uniform_indep_copies_le [Finite γ] [Finite α] [Finite β] {m : ℕ}
    (ν : PMF Ω) (W : Ω → γ) (X : Ω → Fin (m + 1) → α) (M : Ω → β) (K : Ω → Fin (m + 1))
    (hK : IndepUniform ν (fun ω ↦ (W ω, X ω, M ω)) K)
    (hind : ∀ k : Fin (m + 1), CondIndep ν (fun ω ↦ X ω k) (fun ω ↦ maskedPrefix (X ω) k) W) :
    condMutualInfo (ν.map fun ω ↦ ((K ω, W ω), M ω, X ω (K ω))) ≤
      entropy (ν.map M) / (m + 1 : ℝ) := by
  have havg := condMutualInfo_indepUniform_cond ν (fun ω ↦ (W ω, X ω, M ω)) K hK
    (fun _ t ↦ t.1) (fun _ t ↦ t.2.2) (fun k t ↦ t.2.1 k)
  rw [havg, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ k : Fin (m + 1), condMutualInfo (ν.map fun ω ↦ (W ω, M ω, X ω k))
      = ∑ k : Fin (m + 1), condMutualInfo (ν.map fun ω ↦ (W ω, X ω k, M ω)) :=
        Finset.sum_congr rfl fun k _ ↦ condMutualInfo_map_swap ν W M (fun ω ↦ X ω k)
    _ ≤ ∑ k : Fin (m + 1),
          condMutualInfo (ν.map fun ω ↦ ((W ω, maskedPrefix (X ω) k), X ω k, M ω)) :=
        Finset.sum_le_sum fun k _ ↦
          condMutualInfo_le_of_condIndep_left ν (fun ω ↦ X ω k) M W
            (fun ω ↦ maskedPrefix (X ω) k) (hind k)
    _ = condMutualInfo (ν.map fun ω ↦ (W ω, X ω, M ω)) :=
        sum_condMutualInfo_maskedPrefix ν W X M
    _ ≤ entropy (ν.map M) := condMutualInfo_le_entropy_snd_obs ν X M W

end Cslib.Probability.MutualInformation
