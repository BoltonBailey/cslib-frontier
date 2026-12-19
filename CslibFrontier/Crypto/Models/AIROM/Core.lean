/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Crypto.Game.MultiplicativeConcrete
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Auxiliary-Input Random Oracle Model (`AI-ROM`) and Bit-Fixing Presampling Engine

This module formalizes the Auxiliary-Input Random Oracle Model (`AI-ROM`) and proves the
Coretti–Dodis–Guo–Steinberger bit-fixing presampling reduction from `(S, T)`-preprocessing
adversaries to `(P, T)`-bit-fixing adversaries (`BF-ROM`). Concrete preimage and OWF inversion
applications live in `CslibFrontier.Crypto.Models.AIROM`.

Historically, [Unruh2007] introduced the `AI-ROM` and its original `O(√(ST / P))` presampling
reduction (locator not verified), whereas [CorettiDodisGuoSteinberger2018] introduced the
`(P, δ)`-dense decomposition and sharpened presampling to the multiplicative-factor and linear
`O((S + slack) * T_exp / P)` bounds formalized here (locator not verified).

## Model

* An `(S, T)`-AI-ROM adversary `AIROMAdversary D R S γ α` consists of a deterministic offline
  preprocessing map `preprocess : (D → R) → BitString S` compressing a uniform random oracle
  `H ← uniformOracle D R` into `S` advice bits (deterministic offline preprocessing is without loss
  of generality for maximizing success probability or distinguishing advantage by averaging over
  offline randomness), paired with an online randomized oracle algorithm
  `online : BitString S → γ → ProbOracleComp (fun _ : D => R) α` making at most `T` oracle queries
  on every path (`AIROMAdversary.IsQueryBounded`).
* `airomGame exp A` models single-stage online oracle experiments `exp` run against the shared
  random oracle `H` with the preprocessed online algorithm `A.online (A.preprocess H)`.
* A `(P, T)`-bit-fixing oracle `BitFixingOracle D R P` fixes at most `P` domain coordinates
  `fixed : Finset D` (`fixed.card ≤ P`) to arbitrary values `vals : D → R` and samples all remaining
  coordinates independently and uniformly from `R` (`BitFixingOracle.toPMF`).
* An oracle distribution `μ : PMF (D → R)` is `(I, vals, δ)`-dense (`IsDenseOn`) when it agrees
  with `vals` on `I` and every subset `J` disjoint from `I` satisfies
  `Pr[μ, {H | ∀ x ∈ J, H x = z x}] ≤ 2 ^ (|J| * δ) / |R| ^ |J|`.

## Main definitions

* `Cslib.Crypto.AIROM.uniformOracle`: uniform distribution on finite functions `D → R`.
* `Cslib.Crypto.AIROM.AIROMAdversary`: `(S, T)`-preprocessing adversary with `S`-bit advice.
* `Cslib.Crypto.AIROM.evalAgainstOracle`, `Cslib.Crypto.AIROM.airomGame`: running a single-stage
  online experiment against an oracle distribution or in the `AI-ROM`.
* `Cslib.Crypto.AIROM.BitFixingOracle`, `Cslib.Crypto.AIROM.BitFixingOracle.toPMF`,
  `Cslib.Crypto.AIROM.bfromGame`, `Cslib.Crypto.AIROM.bfromMaxSucc`,
  `Cslib.Crypto.AIROM.bfromMaxAdvantage`: the bit-fixing random oracle model (`BF-ROM`).
* `Cslib.Crypto.AIROM.IsDenseOn`, `Cslib.Crypto.AIROM.IsDense`,
  `Cslib.Crypto.AIROM.DenseComponent`: `(P, δ)`-dense oracle distributions and decomposition pieces.
* `Cslib.Crypto.AIROM.cylinderAcc`: acceptance mass of a Boolean oracle program restricted to a
  cylinder `{H | ∀ x ∈ J, H x = z x}`.

## Main results

* `Cslib.Crypto.AIROM.dense_to_bitFixing_search`,
  `Cslib.Crypto.AIROM.dense_to_bitFixing_distinguish`: every `T`-query experiment on a
  `(P, δ)`-dense oracle satisfies `Pr[A^Y] ≤ exp(log 2 * T * δ) * Pr[A^U]` and
  `Adv(A^Y, A^U) ≤ 1 - exp(-(log 2 * T * δ))` ([CorettiDodisGuoSteinberger2018], locator not
  verified).
* `Cslib.Crypto.AIROM.exists_dense_decomposition_of_mass_le`,
  `Cslib.Crypto.AIROM.exists_dense_decomposition_of_minEntropy`: greedy maximal-violating-subset
  decomposition of any high min-entropy oracle distribution into `(P, δ)`-dense components plus a
  bounded residual tail ([CorettiDodisGuoSteinberger2018], locator not verified).
* `Cslib.Crypto.AIROM.airom_to_bfrom_search`, `Cslib.Crypto.AIROM.airom_to_bfrom_search_two`,
  `Cslib.Crypto.AIROM.airom_to_bfrom_distinguish`: bit-fixing presampling theorems lifting `BF-ROM`
  search and distinguishing bounds to the `AI-ROM` ([CorettiDodisGuoSteinberger2018], sharpening
  [Unruh2007]; locators not verified).

## References

* [D. Unruh, *Random Oracles and Auxiliary Input*][Unruh2007] (locator not verified)
* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (locator not verified)
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Uniform and Auxiliary-Input Random Oracle Models -/

/-- The uniform random oracle distribution on finite functions `D → R`. -/
@[expose] noncomputable def uniformOracle (D R : Type) [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] : PMF (D → R) :=
  PMF.uniformOfFintype (D → R)

/-- An `(S, T)`-AI-ROM adversary against oracles `D → R`: an arbitrary offline preprocessing
function producing `S` advice bits in `Cslib.BitString S`, paired with an online randomized oracle
algorithm receiving the advice and a challenge input `γ`. -/
structure AIROMAdversary (D R : Type) (S : ℕ) (γ α : Type) where
  /-- Offline preprocessing map compressing the oracle `D → R` into `S` bits of advice. -/
  preprocess : (D → R) → BitString S
  /-- Online randomized oracle algorithm given the `S`-bit advice and challenge input. -/
  online : BitString S → γ → ProbOracleComp (fun _ : D => R) α

/-- An `AIROMAdversary` is `T`-query bounded when its online stage makes at most `T` oracle queries
on every path, for every advice string and challenge input. -/
def AIROMAdversary.IsQueryBounded {D R γ α : Type} {S : ℕ}
    (A : AIROMAdversary D R S γ α) (T : ℕ) : Prop :=
  ∀ (σ : BitString S) (c : γ), (A.online σ c).IsQueryBounded T

/-- Unpack `AIROMAdversary.IsQueryBounded` at a specific advice string and challenge input. -/
theorem AIROMAdversary.IsQueryBounded.online_bounded {D R γ α : Type} {S T : ℕ}
    {A : AIROMAdversary D R S γ α} (h : A.IsQueryBounded T) (σ : BitString S) (c : γ) :
    (A.online σ c).IsQueryBounded T :=
  h σ c

/-- Construct `AIROMAdversary.IsQueryBounded` from pointwise online query bounds. -/
theorem AIROMAdversary.isQueryBounded_of_forall {D R γ α : Type} {S T : ℕ}
    {A : AIROMAdversary D R S γ α}
    (h : ∀ (σ : BitString S) (c : γ), (A.online σ c).IsQueryBounded T) :
    A.IsQueryBounded T :=
  h

/-- Monotonicity of `AIROMAdversary.IsQueryBounded` in the query budget. -/
theorem AIROMAdversary.IsQueryBounded.mono {D R γ α : Type} {S T₁ T₂ : ℕ}
    {A : AIROMAdversary D R S γ α} (h : A.IsQueryBounded T₁) (hle : T₁ ≤ T₂) :
    A.IsQueryBounded T₂ :=
  fun σ c => (h σ c).mono hle

/-- Run a Boolean oracle program `prog` against an oracle sampled from `μ : PMF (D → R)`. -/
@[expose] noncomputable def evalAgainstOracle {D R : Type} (μ : PMF (D → R))
    (prog : ProbOracleComp (fun _ : D => R) Bool) : Game :=
  μ.bind fun H => ProbComp.eval (prog.run fun x => pure (H x))

/-- Evaluating a constant `pure b` program against any oracle distribution yields `PMF.pure b`. -/
@[simp, scoped grind =]
theorem evalAgainstOracle_pure {D R : Type} (μ : PMF (D → R)) (b : Bool) :
    evalAgainstOracle μ (pure b) = PMF.pure b := by
  simp [evalAgainstOracle, PMF.bind_const]

/-- Run an oracle experiment `exp` with an `AIROMAdversary` in the `AI-ROM`: sample a uniform
random oracle `H`, compute `σ := A.preprocess H`, and execute `exp (A.online σ)` against `H`. -/
@[expose] noncomputable def airomGame {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) : Game :=
  (uniformOracle D R).bind fun H =>
    ProbComp.eval ((exp (A.online (A.preprocess H))).run fun x => pure (H x))

/-! ### Bit-Fixing Random Oracle Model (`BF-ROM`) -/

/-- A `P`-bit-fixing random oracle specification on `D → R`: fixes at most `P` coordinates
`fixed : Finset D` to prescribed values `vals : D → R`, while all remaining coordinates are drawn
independently and uniformly from `R`. -/
structure BitFixingOracle (D R : Type) (P : ℕ) where
  /-- The set of coordinates fixed by the bit-fixing oracle. -/
  fixed : Finset D
  /-- At most `P` coordinates are fixed. -/
  card_le : fixed.card ≤ P
  /-- Prescribed oracle outputs on `fixed` (values outside `fixed` are ignored). -/
  vals : D → R

scoped grind_pattern BitFixingOracle.card_le => self.fixed.card

namespace BitFixingOracle

section AgreeSet

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

private def agreeSet (I : Finset D) (vals : D → R) : Finset (D → R) :=
  Finset.univ.filter fun H => ∀ x ∈ I, H x = vals x

private theorem mem_agreeSet_iff (I : Finset D) (vals H : D → R) :
    H ∈ agreeSet I vals ↔ ∀ x ∈ I, H x = vals x := by
  simp [agreeSet]

private theorem agreeSet_nonempty (I : Finset D) (vals : D → R) : (agreeSet I vals).Nonempty :=
  ⟨vals, (mem_agreeSet_iff I vals vals).mpr fun _ _ => rfl⟩

private theorem card_agreeSet (I : Finset D) (vals : D → R) :
    (agreeSet I vals).card = Fintype.card R ^ (Fintype.card D - I.card) := by
  let e : {H : D → R // H ∈ agreeSet I vals} ≃ ({x : D // x ∉ I} → R) :=
    { toFun := fun H x => H.val x.val
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ I then vals x else g ⟨x, hx⟩, by
          rw [mem_agreeSet_iff]
          intro x hx
          simp [hx]⟩
      left_inv := fun ⟨H, hH⟩ => by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ I
        · simp [hx, (mem_agreeSet_iff I vals H).mp hH x hx]
        · simp [hx]
      right_inv := fun g => by
        funext ⟨x, hx⟩
        simp [hx] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

omit [Fintype D] [Fintype R] [DecidableEq R] in
private theorem forall_mem_union_iff {I J : Finset D} (hJI : Disjoint J I) (vals z H : D → R) :
    ((∀ x ∈ I, H x = vals x) ∧ (∀ x ∈ J, H x = z x)) ↔
      ∀ x ∈ I ∪ J, H x = if x ∈ I then vals x else z x := by
  refine ⟨fun ⟨hI, hJ⟩ x hx => ?_, fun h => ⟨fun x hxI => ?_, fun x hxJ => ?_⟩⟩
  · rcases Finset.mem_union.mp hx with hxI | hxJ
    · simp [hxI, hI x hxI]
    · simp [Finset.disjoint_left.mp hJI hxJ, hJ x hxJ]
  · simpa [hxI] using h x (Finset.mem_union_left J hxI)
  · simpa [Finset.disjoint_left.mp hJI hxJ] using h x (Finset.mem_union_right I hxJ)

omit [Fintype D] [Fintype R] [DecidableEq R] in
private theorem cylinder_inter_eq_union {I J : Finset D} (hJI : Disjoint J I) (vals z : D → R) :
    {H : D → R | ∀ x ∈ I, H x = vals x} ∩ {H : D → R | ∀ x ∈ J, H x = z x} =
      {H : D → R | ∀ x ∈ I ∪ J, H x = if x ∈ I then vals x else z x} :=
  Set.ext fun H => forall_mem_union_iff hJI vals z H

/-- The distribution on `D → R` induced by a `BitFixingOracle`: uniform over all functions
agreeing with `O.vals` on `O.fixed`. -/
noncomputable def toPMF {P : ℕ} (O : BitFixingOracle D R P) : PMF (D → R) :=
  Probability.PMF.uniformOfFinset (agreeSet O.fixed O.vals) (agreeSet_nonempty O.fixed O.vals)

/-- Support characterization for `O.toPMF`. -/
@[scoped grind =]
theorem mem_support_toPMF_iff {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    H ∈ O.toPMF.support ↔ ∀ x ∈ O.fixed, H x = O.vals x := by
  rw [toPMF, Probability.PMF.mem_support_uniformOfFinset_iff, mem_agreeSet_iff]

/-- Exact marginal probability of any cylinder event `{H | ∀ x ∈ J, H x = z x}` disjoint from
`O.fixed` under `O.toPMF`: equals `1 / |R| ^ |J|`. -/
theorem toPMF_cylinder_toReal [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) {J : Finset D}
    (hJI : Disjoint J O.fixed) (z : D → R) :
    Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] = 1 / (Fintype.card R : ℝ) ^ J.card := by
  classical
  let combined : D → R := fun x => if x ∈ O.fixed then O.vals x else z x
  have hfilter : (agreeSet O.fixed O.vals).filter (fun H => ∀ x ∈ J, H x = z x) =
      agreeSet (O.fixed ∪ J) combined := by
    ext H
    simpa only [Finset.mem_filter, mem_agreeSet_iff] using
      forall_mem_union_iff hJI O.vals z H
  have hsum :
      Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] =
        ((agreeSet (O.fixed ∪ J) combined).card : ℝ) / ((agreeSet O.fixed O.vals).card : ℝ) := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, ← hfilter]
    calc _ = ∑ H : D → R, if H ∈ (agreeSet O.fixed O.vals).filter (fun H => ∀ x ∈ J, H x = z x)
            then ((agreeSet O.fixed O.vals).card : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun H _ => ?_
          by_cases hJ : ∀ x ∈ J, H x = z x
          · have hm : H ∈ {H | ∀ x ∈ J, H x = z x} := hJ
            rw [ite_eq_left hm]
            simp only [Finset.mem_filter, toPMF, Probability.PMF.uniformOfFinset_apply]
            by_cases hO : H ∈ agreeSet O.fixed O.vals
            · rw [ite_eq_left hO, ite_eq_left ⟨hO, hJ⟩, ENNReal.toReal_inv, ENNReal.toReal_natCast]
            · rw [ite_eq_right hO, ite_eq_right (fun h => hO h.1), ENNReal.toReal_zero]
          · have hm : H ∉ {H | ∀ x ∈ J, H x = z x} := hJ
            rw [ite_eq_right hm, ite_eq_right (fun h => hJ (Finset.mem_filter.mp h).2)]
      _ = (((agreeSet O.fixed O.vals).filter (fun H => ∀ x ∈ J, H x = z x)).card : ℝ) /
            ((agreeSet O.fixed O.vals).card : ℝ) := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            div_eq_mul_inv]
  rw [hsum, card_agreeSet, card_agreeSet]
  have hunion : (O.fixed ∪ J).card = O.fixed.card + J.card :=
    Finset.card_union_of_disjoint hJI.symm
  have hle : O.fixed.card + J.card ≤ Fintype.card D := hunion ▸ Finset.card_le_univ _
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hsub : Fintype.card D - O.fixed.card = (Fintype.card D - (O.fixed ∪ J).card) + J.card := by
    omega
  rw [hsub, pow_add]
  push_cast
  field_simp [hR_pos.ne']

private theorem toPMF_eq_pi [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) :
    O.toPMF = Probability.PMF.pi fun d =>
      if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype R := by
  ext H
  rw [toPMF, Probability.PMF.uniformOfFinset_apply, Probability.PMF.pi_apply]
  by_cases hH : H ∈ agreeSet O.fixed O.vals
  · rw [ite_eq_left hH, card_agreeSet,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ O.fixed)]
    have hmem := (mem_agreeSet_iff O.fixed O.vals H).mp hH
    have h1 : ∏ d ∈ Finset.univ.filter (· ∈ O.fixed),
        (if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype R) (H d) = 1 :=
      Finset.prod_eq_one fun d hd => by
        simp [(Finset.mem_filter.mp hd).2, hmem d (Finset.mem_filter.mp hd).2]
    have h2 : ∏ d ∈ Finset.univ.filter (· ∉ O.fixed),
        (if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype R) (H d) =
        ((Fintype.card R : ℝ≥0∞) ^ (Fintype.card D - O.fixed.card))⁻¹ := by
      calc _ = ∏ _d ∈ Finset.univ.filter (· ∉ O.fixed), (Fintype.card R : ℝ≥0∞)⁻¹ :=
            Finset.prod_congr rfl fun d hd => by
              simp [(Finset.mem_filter.mp hd).2, PMF.uniformOfFintype_apply]
        _ = ((Fintype.card R : ℝ≥0∞) ^ (Fintype.card D - O.fixed.card))⁻¹ := by
            rw [Finset.prod_const, ← ENNReal.inv_pow, Finset.filter_notMem_eq_sdiff,
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [h1, one_mul, h2, Nat.cast_pow]
  · rw [ite_eq_right hH]
    simp only [mem_agreeSet_iff, not_forall] at hH
    obtain ⟨d, hd, hne⟩ := hH
    exact (Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd, hne])).symm

/-- Updating an unfixed coordinate `x ∉ O.fixed` with an independent uniform draw from `R`
preserves the distribution `O.toPMF`. -/
theorem toPMF_bind_update_uniform [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) {x : D}
    (hx : x ∉ O.fixed) :
    (O.toPMF.bind fun H => (PMF.uniformOfFintype R).map fun y => Function.update H x y) =
      O.toPMF := by
  let p : D → PMF R := fun d => if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype R
  rw [O.toPMF_eq_pi]
  refine (Probability.PMF.pi_bind_update_coord p x fun _ => PMF.uniformOfFintype R).trans ?_
  congr 1
  exact Function.update_eq_self_iff.mpr (by simp [p, hx, PMF.bind_const])

end AgreeSet

end BitFixingOracle

section BFROM

variable {D R γ α : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

/-- Run an experiment `exp` with an online adversary `B` against a `BitFixingOracle` `O`. -/
@[expose] noncomputable def bfromGame {P : ℕ} (O : BitFixingOracle D R P)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α) : Game :=
  evalAgainstOracle O.toPMF (exp B)

/-- Unfold `bfromGame` into `evalAgainstOracle O.toPMF (exp B)`. -/
@[scoped grind =]
theorem bfromGame_eq {P : ℕ} (O : BitFixingOracle D R P)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α) :
    bfromGame O exp B = evalAgainstOracle O.toPMF (exp B) := rfl

/-- Maximum success probability of any `T`-query online adversary against any `P`-bit-fixing
oracle for experiment `exp`. -/
noncomputable def bfromMaxSucc (D R : Type) [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (P T : ℕ) {γ α : Type}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool) : ℝ≥0 :=
  sSup { p : ℝ≥0 | ∃ (O : BitFixingOracle D R P) (B : γ → ProbOracleComp (fun _ : D => R) α),
    (∀ c, (B c).IsQueryBounded T) ∧ p = Game.succProbability (bfromGame O exp B) }

/-- Maximum distinguishing advantage between `exp₀` and `exp₁` of any `T`-query online adversary
against any `P`-bit-fixing oracle. -/
noncomputable def bfromMaxAdvantage (D R : Type) [Fintype D] [DecidableEq D] [Fintype R]
    [DecidableEq R] (P T : ℕ) {γ α : Type}
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) →
      ProbOracleComp (fun _ : D => R) Bool) : ℝ≥0 :=
  sSup { a : ℝ≥0 | ∃ (O : BitFixingOracle D R P) (B : γ → ProbOracleComp (fun _ : D => R) α),
    (∀ c, (B c).IsQueryBounded T) ∧
      a = Game.advantage (bfromGame O exp₀ B) (bfromGame O exp₁ B) }

private theorem bfromSuccSet_bddAbove (P T : ℕ)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool) :
    BddAbove { p : ℝ≥0 | ∃ (O : BitFixingOracle D R P)
      (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) ∧ p = Game.succProbability (bfromGame O exp B) } :=
  ⟨1, by rintro p ⟨O, B, _, rfl⟩; exact Game.succProbability_le_one _⟩

private theorem bfromAdvSet_bddAbove (P T : ℕ)
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) →
      ProbOracleComp (fun _ : D => R) Bool) :
    BddAbove { a : ℝ≥0 | ∃ (O : BitFixingOracle D R P)
      (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) ∧
        a = Game.advantage (bfromGame O exp₀ B) (bfromGame O exp₁ B) } :=
  ⟨1, by rintro a ⟨O, B, _, rfl⟩; exact Game.advantage_le_one _ _⟩

/-- Every `(P, T)`-`BF-ROM` execution succeeds with probability at most `bfromMaxSucc`. -/
theorem le_bfromMaxSucc {P T : ℕ} (O : BitFixingOracle D R P)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α) (hB : ∀ c, (B c).IsQueryBounded T) :
    Game.succProbability (bfromGame O exp B) ≤ bfromMaxSucc D R P T exp :=
  le_csSup (bfromSuccSet_bddAbove P T exp) ⟨O, B, hB, rfl⟩

/-- Upper bound `bfromMaxSucc` from a uniform bound over all `P`-bit-fixing oracles and `T`-query
online algorithms. -/
theorem bfromMaxSucc_le {P T : ℕ}
    {exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool}
    {ε : ℝ≥0}
    (h : ∀ (O : BitFixingOracle D R P) (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) → Game.succProbability (bfromGame O exp B) ≤ ε) :
    bfromMaxSucc D R P T exp ≤ ε :=
  csSup_le' fun _ ⟨O, B, hB, hp⟩ => hp ▸ h O B hB

/-- `bfromMaxSucc` is at most `1`. -/
theorem bfromMaxSucc_le_one (P T : ℕ)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool) :
    bfromMaxSucc D R P T exp ≤ 1 :=
  bfromMaxSucc_le fun O B _ => Game.succProbability_le_one (bfromGame O exp B)

/-- Every `(P, T)`-`BF-ROM` distinguisher has advantage at most `bfromMaxAdvantage`. -/
theorem le_bfromMaxAdvantage {P T : ℕ} (O : BitFixingOracle D R P)
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α) (hB : ∀ c, (B c).IsQueryBounded T) :
    Game.advantage (bfromGame O exp₀ B) (bfromGame O exp₁ B) ≤
      bfromMaxAdvantage D R P T exp₀ exp₁ :=
  le_csSup (bfromAdvSet_bddAbove P T exp₀ exp₁) ⟨O, B, hB, rfl⟩

/-- Upper bound `bfromMaxAdvantage` from a uniform bound over all `P`-bit-fixing oracles and
`T`-query online algorithms. -/
theorem bfromMaxAdvantage_le {P T : ℕ}
    {exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool}
    {ε : ℝ≥0}
    (h : ∀ (O : BitFixingOracle D R P) (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) →
        Game.advantage (bfromGame O exp₀ B) (bfromGame O exp₁ B) ≤ ε) :
    bfromMaxAdvantage D R P T exp₀ exp₁ ≤ ε :=
  csSup_le' fun _ ⟨O, B, hB, ha⟩ => ha ▸ h O B hB

/-- `bfromMaxAdvantage` is at most `1`. -/
theorem bfromMaxAdvantage_le_one (P T : ℕ)
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool) :
    bfromMaxAdvantage D R P T exp₀ exp₁ ≤ 1 :=
  bfromMaxAdvantage_le fun _ _ _ => Game.advantage_le_one _ _

end BFROM

scoped grind_pattern bfromMaxSucc_le_one => bfromMaxSucc D R P T exp
scoped grind_pattern bfromMaxAdvantage_le_one => bfromMaxAdvantage D R P T exp₀ exp₁

/-! ### `(P, δ)`-Dense Distributions and Dense-to-Bit-Fixing Reduction -/

/-- A distribution `μ : PMF (D → R)` is `(I, vals, δ)`-dense when it is fixed to `vals` on `I` and
every subset `J` disjoint from `I` has every marginal cylinder probability bounded by
`2 ^ (|J| * δ) / |R| ^ |J|`. -/
structure IsDenseOn {D R : Type} [Fintype R] (I : Finset D) (vals : D → R) (δ : ℝ)
    (μ : PMF (D → R)) : Prop where
  /-- Every oracle in the support of `μ` agrees with `vals` on `I`. -/
  fixed_on : ∀ H ∈ μ.support, ∀ x ∈ I, H x = vals x
  /-- Every marginal off `I` is within `2 ^ (|J| * δ)` of uniform. -/
  dense_off : ∀ J : Finset D, Disjoint J I → ∀ z : D → R,
    Pr[μ, {H | ∀ x ∈ J, H x = z x}] ≤
      (2 : ℝ) ^ ((J.card : ℝ) * δ) / (Fintype.card R : ℝ) ^ J.card

/-- A distribution `μ : PMF (D → R)` is `(P, δ)`-dense when it is `(O.fixed, O.vals, δ)`-dense for
some `P`-bit-fixing oracle `O`. -/
@[expose] def IsDense {D R : Type} [Fintype R] (P : ℕ) (δ : ℝ) (μ : PMF (D → R)) : Prop :=
  ∃ O : BitFixingOracle D R P, IsDenseOn O.fixed O.vals δ μ

/-- Every `BitFixingOracle` distribution is `(O.fixed, O.vals, 0)`-dense. -/
theorem bitFixingOracle_isDenseOn_zero {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] [DecidableEq R] {P : ℕ} (O : BitFixingOracle D R P) :
    IsDenseOn O.fixed O.vals 0 O.toPMF where
  fixed_on H hH := (O.mem_support_toPMF_iff H).mp hH
  dense_off J hJI z := by
    rw [O.toPMF_cylinder_toReal hJI z]
    simp

/-- Every `P`-bit-fixing oracle distribution is `(P, 0)`-dense. -/
theorem bitFixingOracle_isDense_zero {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] [DecidableEq R] {P : ℕ} (O : BitFixingOracle D R P) :
    IsDense P 0 O.toPMF :=
  ⟨O, bitFixingOracle_isDenseOn_zero O⟩

/-- Acceptance probability of a coin-flip query `Sum.inl m` against a fixed oracle `H`. -/
theorem prob_run_query_inl {D R : Type} (m : ℕ)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inl m) → ProbOracleComp (fun _ : D => R) Bool)
    (H : D → R) :
    Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) fun x => pure (H x)] =
      ((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ a : Fin (m + 1), Pr[ProbOracleComp.run (cont a) fun x => pure (H x)] := by
  have hr : ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) (fun x => pure (H x)) =
      ProbComp.unifFin m >>= fun a => ProbOracleComp.run (cont a) fun x => pure (H x) := by
    rw [run_bind]
    rfl
  rw [hr, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

/-- Acceptance probability of an oracle query `Sum.inr q` against a fixed oracle `H`. -/
theorem prob_run_query_inr {D R : Type} (q : D)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inr q) → ProbOracleComp (fun _ : D => R) Bool)
    (H : D → R) :
    Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) fun x => pure (H x)] =
      Pr[ProbOracleComp.run (cont (H q)) fun x => pure (H x)] := by
  have hr : ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) (fun x => pure (H x)) =
      (pure (H q) : ProbComp R) >>= fun r => ProbOracleComp.run (cont r) fun x => pure (H x) := by
    rw [run_bind]
    rfl
  rw [hr, pure_bind]

section CylinderHelpers

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

/-- Acceptance mass of `prog` restricted to the cylinder `{H | ∀ x ∈ J, H x = z x}`. -/
@[expose] noncomputable def cylinderAcc (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) : ℝ :=
  ∑ H : D → R, if ∀ x ∈ J, H x = z x then
    (μ H).toReal * Pr[ProbOracleComp.run prog fun x => pure (H x)]
  else 0

/-- Restricting `cylinderAcc` to the empty cylinder recovers `Pr[evalAgainstOracle μ prog]`. -/
@[simp, scoped grind =]
theorem cylinderAcc_empty (μ : PMF (D → R)) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ ∅ z prog = Pr[evalAgainstOracle μ prog] := by
  simp only [cylinderAcc, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
    evalAgainstOracle, Probability.PMF.bind_apply_toReal]

/-- `cylinderAcc` is always nonnegative. -/
theorem cylinderAcc_nonneg (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    0 ≤ cylinderAcc μ J z prog :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- `cylinderAcc` of `pure true` equals the cylinder event probability. -/
@[simp]
theorem cylinderAcc_pure_true (μ : PMF (D → R)) (J : Finset D) (z : D → R) :
    cylinderAcc μ J z (pure true) = Pr[μ, {H | ∀ x ∈ J, H x = z x}] := by
  classical
  rw [Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases h : ∀ x ∈ J, H x = z x
  · have hm : H ∈ {H | ∀ x ∈ J, H x = z x} := h
    rw [ite_eq_left h, ite_eq_left hm]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
      mul_one]
  · have hm : H ∉ {H | ∀ x ∈ J, H x = z x} := h
    rw [ite_eq_right h, ite_eq_right hm]

/-- `cylinderAcc` of `pure false` is `0`. -/
@[simp, scoped grind =]
theorem cylinderAcc_pure_false (μ : PMF (D → R)) (J : Finset D) (z : D → R) :
    cylinderAcc μ J z (pure false) = 0 := by
  refine Finset.sum_eq_zero fun H _ => ?_
  simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toReal_zero, mul_zero, ite_self]

/-- Unfolding a coin-flip query `Sum.inl m` inside `cylinderAcc`. -/
theorem cylinderAcc_query_inl (μ : PMF (D → R)) (J : Finset D) (z : D → R) (m : ℕ)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inl m) → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (OracleComp.query (Sum.inl m) >>= cont) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), cylinderAcc μ J z (cont a) := by
  unfold cylinderAcc
  rw [Finset.mul_sum]
  trans ∑ H : D → R, ∑ a : Fin (m + 1),
      ((m + 1 : ℕ) : ℝ)⁻¹ * if ∀ x ∈ J, H x = z x then
        (μ H).toReal * Pr[ProbOracleComp.run (cont a) fun x => pure (H x)]
      else 0
  · refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hJ : ∀ x ∈ J, H x = z x
    · rw [ite_eq_left hJ, prob_run_query_inl, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_eq_left hJ]
      ring
    · rw [ite_eq_right hJ]
      exact (Finset.sum_eq_zero fun a _ => by rw [ite_eq_right hJ, mul_zero]).symm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-- Querying a coordinate fixed by `μ`'s support deterministically substitutes `vals q`. -/
theorem cylinderAcc_query_inr_fixed (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    {I : Finset D} {vals : D → R} (hfix : ∀ H ∈ μ.support, ∀ x ∈ I, H x = vals x)
    {q : D} (hqI : q ∈ I)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inr q) → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (OracleComp.query (Sum.inr q) >>= cont) =
      cylinderAcc μ J z (cont (vals q)) := by
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ, prob_run_query_inr]
    by_cases hH : H ∈ μ.support
    · rw [hfix H hH q hqI]
    · rw [(μ.apply_eq_zero_iff H).mpr hH, ENNReal.toReal_zero, zero_mul, zero_mul]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

/-- Querying a coordinate already constrained by the cylinder `J` substitutes `z q`. -/
theorem cylinderAcc_query_inr_mem (μ : PMF (D → R)) {J : Finset D} (z : D → R)
    {q : D} (hqJ : q ∈ J)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inr q) → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (OracleComp.query (Sum.inr q) >>= cont) =
      cylinderAcc μ J z (cont (z q)) := by
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ, prob_run_query_inr, hJ q hqJ]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

/-- Querying a fresh coordinate `q ∉ J` splits `cylinderAcc` across all responses `r : R`. -/
theorem cylinderAcc_split_coord (μ : PMF (D → R)) {J : Finset D} (z : D → R)
    {q : D} (hq : q ∉ J)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inr q) → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (OracleComp.query (Sum.inr q) >>= cont) =
      ∑ r : R, cylinderAcc μ (insert q J) (Function.update z q r) (cont r) := by
  unfold cylinderAcc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, prob_run_query_inr, Finset.sum_eq_single (H q)]
    · have hins : ∀ x ∈ insert q J, H x = Function.update z q (H q) x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · simp
        · simp [show x ≠ q from fun h => hq (h ▸ hxJ), hJ x hxJ]
      rw [ite_eq_left hins]
    · intro r _ hr
      have hnot : ¬ ∀ x ∈ insert q J, H x = Function.update z q r x := fun h =>
        hr (by simpa using (h q (Finset.mem_insert_self q J)).symm)
      rw [ite_eq_right hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hJ]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot : ¬ ∀ x ∈ insert q J, H x = Function.update z q r x := fun h =>
      hJ fun x hxJ => by
        simpa [show x ≠ q from fun hx => hq (hx ▸ hxJ)] using h x (Finset.mem_insert_of_mem hxJ)
    rw [ite_eq_right hnot]

/-- `cylinderAcc` is bounded above by the cylinder event probability itself. -/
theorem cylinderAcc_le_cylinder (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z prog ≤ Pr[μ, {H | ∀ x ∈ J, H x = z x}] := by
  rw [← cylinderAcc_pure_true]
  refine Finset.sum_le_sum fun H _ => ?_
  split_ifs
  · simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
      mul_one]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)
  · exact le_rfl

/-- Core inductive inequality for the dense-to-bit-fixing theorem on cylinders. -/
private theorem cylinderAcc_dense_le [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) {δ : ℝ}
    (hδ : 0 ≤ δ) {μ : PMF (D → R)} (hdense : IsDenseOn O.fixed O.vals δ μ)
    {prog : ProbOracleComp (fun _ : D => R) Bool} {k : ℕ} (hprog : prog.IsQueryBounded k) :
    ∀ (J : Finset D), Disjoint J O.fixed → ∀ (z : D → R),
      cylinderAcc μ J z prog ≤
        (2 : ℝ) ^ (((J.card + k : ℕ) : ℝ) * δ) * cylinderAcc O.toPMF J z prog := by
  induction hprog with
  | pure b n =>
    intro J hJI z
    cases b with
    | false => simp [cylinderAcc_pure_false]
    | true =>
      rw [cylinderAcc_pure_true, cylinderAcc_pure_true, O.toPMF_cylinder_toReal hJI z]
      have hmono : (2 : ℝ) ^ ((J.card : ℝ) * δ) ≤ (2 : ℝ) ^ (((J.card + n : ℕ) : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_nlinarith)
      refine (hdense.dense_off J hJI z).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hmono (by positivity)
  | liftBind q cont n _ ih =>
    intro J hJI z
    cases q with
    | inl m =>
      rw [cylinderAcc_query_inl, cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      calc ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), cylinderAcc μ J z (cont a)
          ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
              (2 : ℝ) ^ (((J.card + n : ℕ) : ℝ) * δ) * cylinderAcc O.toPMF J z (cont a) := by
            gcongr with a
            exact ih a J hJI z
        _ = (2 : ℝ) ^ (((J.card + n : ℕ) : ℝ) * δ) *
              (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), cylinderAcc O.toPMF J z (cont a)) := by
            rw [← Finset.mul_sum]
            ring
    | inr q =>
      simp only [Sum.elim_inr]
      have hmono : (2 : ℝ) ^ (((J.card + n : ℕ) : ℝ) * δ) ≤
          (2 : ℝ) ^ (((J.card + (n + 1) : ℕ) : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_nlinarith)
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed μ J z hdense.fixed_on hqI,
          cylinderAcc_query_inr_fixed O.toPMF J z
            (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z).trans
          (mul_le_mul_of_nonneg_right hmono (cylinderAcc_nonneg _ _ _ _))
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem μ z hqJ, cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih (z q) J hJI z).trans
            (mul_le_mul_of_nonneg_right hmono (cylinderAcc_nonneg _ _ _ _))
        · rw [cylinderAcc_split_coord μ z hqJ cont, cylinderAcc_split_coord O.toPMF z hqJ cont,
            Finset.mul_sum]
          have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
          have hcard' : (insert q J).card + n = J.card + (n + 1) := by
            rw [Finset.card_insert_of_notMem hqJ]
            omega
          refine Finset.sum_le_sum fun r _ => ?_
          simpa only [hcard'] using ih r (insert q J) hJI' (Function.update z q r)

end CylinderHelpers

section DenseToBF

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]

/-- **Dense-to-Bit-Fixing Search Bound.** For any `(O.fixed, O.vals, δ)`-dense distribution `μ`
(`δ ≥ 0`) and any `T`-query Boolean oracle program `prog`, the acceptance probability against `μ`
exceeds that against `O.toPMF` by at most a multiplicative factor
`exp(log 2 * T * δ) = 2 ^ (T * δ)` ([CorettiDodisGuoSteinberger2018], locator not verified). -/
theorem dense_to_bitFixing_search {P T : ℕ} (O : BitFixingOracle D R P) {δ : ℝ} (hδ : 0 ≤ δ)
    {μ : PMF (D → R)} (hdense : IsDenseOn O.fixed O.vals δ μ)
    {prog : ProbOracleComp (fun _ : D => R) Bool} (hprog : prog.IsQueryBounded T) :
    Pr[evalAgainstOracle μ prog] ≤
      Real.exp (Real.log 2 * (T : ℝ) * δ) * Pr[evalAgainstOracle O.toPMF prog] := by
  have hexp : (2 : ℝ) ^ ((T : ℝ) * δ) = Real.exp (Real.log 2 * (T : ℝ) * δ) := by
    rw [Real.rpow_def_of_pos two_pos]
    ring_nf
  rw [← hexp]
  simpa only [cylinderAcc_empty, Finset.card_empty, zero_add] using
    cylinderAcc_dense_le O hδ hdense hprog ∅ (Finset.disjoint_empty_left _) O.vals

/-- **Sharp Dense-to-Bit-Fixing Distinguishing Bound.** Applying `dense_to_bitFixing_search` to
both `prog` and `Bool.not <$> prog` and invoking `Game.advantage_le_div_of_output_comparisons` gives
`Adv(A^μ, A^U) ≤ 1 - exp(-(log 2 * T * δ))` unconditionally for all `δ ≥ 0` and `T`
([CorettiDodisGuoSteinberger2018], locator not verified). -/
theorem dense_to_bitFixing_distinguish {P T : ℕ} (O : BitFixingOracle D R P) {δ : ℝ} (hδ : 0 ≤ δ)
    {μ : PMF (D → R)} (hdense : IsDenseOn O.fixed O.vals δ μ)
    {prog : ProbOracleComp (fun _ : D => R) Bool} (hprog : prog.IsQueryBounded T) :
    (Game.advantage (evalAgainstOracle μ prog) (evalAgainstOracle O.toPMF prog) : ℝ) ≤
      1 - Real.exp (-(Real.log 2 * (T : ℝ) * δ)) := by
  set x : ℝ := Real.log 2 * (T : ℝ) * δ
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)) hδ
  have hYes : ((evalAgainstOracle μ prog).succProbability : ℝ) ≤
      Real.exp x * ((evalAgainstOracle O.toPMF prog).succProbability : ℝ) + 0 := by
    simpa [Game.coe_succProbability] using dense_to_bitFixing_search O hδ hdense hprog
  have hnot_eq (ν : PMF (D → R)) :
      evalAgainstOracle ν (prog >>= fun b => pure (!b)) =
        (evalAgainstOracle ν prog).map Bool.not := by
    simp only [evalAgainstOracle, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind]
    rfl
  have hnot_q : (prog >>= fun b => pure (!b)).IsQueryBounded T :=
    (hprog.bind fun b => .pure (!b) 0).mono (by omega)
  have hNo : ((evalAgainstOracle μ prog).failProbability : ℝ) ≤
      Real.exp x * ((evalAgainstOracle O.toPMF prog).failProbability : ℝ) + 0 := by
    have h := dense_to_bitFixing_search O hδ hdense hnot_q
    rw [hnot_eq μ, hnot_eq O.toPMF] at h
    simpa [Game.coe_succProbability, Game.succProbability_not] using h
  have hadv := Game.advantage_le_div_of_output_comparisons
    (evalAgainstOracle μ prog) (evalAgainstOracle O.toPMF prog) (Real.one_le_exp hx) hYes hNo
  refine hadv.trans_eq ?_
  rw [add_zero, sub_div, div_self (Real.exp_pos x).ne', one_div, ← Real.exp_neg]

end DenseToBF

/-! ### Greedy Min-Entropy Decomposition into `(P, δ)`-Dense Distributions -/

/-- One weighted `(P, δ)`-dense component in the greedy decomposition of an oracle distribution. -/
structure DenseComponent (D R : Type) [Fintype R] (P : ℕ) (δ : ℝ) where
  /-- Strictly positive mixture weight of this component. -/
  weight : ℝ
  /-- Positivity of `weight`. -/
  weight_pos : 0 < weight
  /-- The `P`-bit-fixing oracle specifying the fixed coordinates and values. -/
  oracle : BitFixingOracle D R P
  /-- The component distribution on `D → R`. -/
  dist : PMF (D → R)
  /-- Proof that `dist` is `(oracle.fixed, oracle.vals, δ)`-dense. -/
  dense : IsDenseOn oracle.fixed oracle.vals δ dist

/-- Each `DenseComponent` distribution is `(P, δ)`-dense. -/
theorem DenseComponent.isDense {D R : Type} [Fintype R] {P : ℕ} {δ : ℝ}
    (c : DenseComponent D R P δ) : IsDense P δ c.dist :=
  ⟨c.oracle, c.dense⟩

section GreedyDecomp

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]

/-- Construct a `PMF` from a nonnegative weight function on a finite type with positive total
mass. -/
private noncomputable def pmfOfWeights {α : Type} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a, w a) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a / ∑ b, w b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (hnonneg a) hpos.le,
      ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])

private theorem pmfOfWeights_toReal {α : Type} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a, w a) (a : α) :
    (pmfOfWeights w hnonneg hpos a).toReal = w a / ∑ b, w b := by
  rw [pmfOfWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hnonneg a) hpos.le)]

omit [Nonempty R] in
private theorem pmfOfWeights_cylinder_toReal [DecidableEq R] (w : (D → R) → ℝ)
    (hnonneg : ∀ H, 0 ≤ w H) (hpos : 0 < ∑ H, w H) (I : Finset D) (vals : D → R) :
    Pr[pmfOfWeights w hnonneg hpos, {H | ∀ x ∈ I, H x = vals x}] =
      (∑ H ∈ BitFixingOracle.agreeSet I vals, w H) / ∑ H, w H := by
  classical
  rw [Probability.PMF.toOuterMeasure_apply_toReal, BitFixingOracle.agreeSet, Finset.sum_filter,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hH : ∀ x ∈ I, H x = vals x
  · rw [Set.mem_ofPred_eq, ite_eq_left hH, ite_eq_left hH, pmfOfWeights_toReal]
  · rw [Set.mem_ofPred_eq, ite_eq_right hH, ite_eq_right hH, zero_div]

omit [Fintype D] [DecidableEq D] in
private theorem isDenseOn_filter_of_max_violating {I : Finset D} {vals : D → R}
    {δ : ℝ} {p : PMF (D → R)} (hs : ∃ H ∈ {H | ∀ x ∈ I, H x = vals x}, H ∈ p.support)
    (hviol : (2 : ℝ) ^ ((I.card : ℝ) * δ) / (Fintype.card R : ℝ) ^ I.card <
      Pr[p, {H | ∀ x ∈ I, H x = vals x}])
    (hmax : ∀ I' : Finset D, I.card < I'.card → ∀ vals' : D → R,
      Pr[p, {H | ∀ x ∈ I', H x = vals' x}] ≤
        (2 : ℝ) ^ ((I'.card : ℝ) * δ) / (Fintype.card R : ℝ) ^ I'.card) :
    IsDenseOn I vals δ (p.filter {H | ∀ x ∈ I, H x = vals x} hs) := by
  classical
  let s : Set (D → R) := {H | ∀ x ∈ I, H x = vals x}
  refine ⟨fun H hH => by_contra fun hnot => ?_, fun J hJI z => ?_⟩
  · rw [PMF.mem_support_iff, PMF.filter_apply] at hH
    exact hH (by simp [hnot])
  · by_cases hJ : J = ∅
    · subst hJ
      simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty,
        Nat.cast_zero, zero_mul, Real.rpow_zero, pow_zero, div_one] using
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.toOuterMeasure_le_one _ _)
    · have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
      have hcard_eq : (I ∪ J).card = I.card + J.card := Finset.card_union_of_disjoint hJI.symm
      have hm := congrArg ENNReal.toReal
        (Probability.PMF.toOuterMeasure_filter_mul_eq_inter p s {H | ∀ x ∈ J, H x = z x} hs)
      rw [ENNReal.toReal_mul, BitFixingOracle.cylinder_inter_eq_union hJI vals z] at hm
      refine (mul_le_mul_iff_left₀ (lt_trans (by positivity) hviol)).mp (hm.trans_le ?_)
      refine (hmax (I ∪ J) (hcard_eq ▸ Nat.lt_add_of_pos_right
        (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hJ))) _).trans ?_
      rw [hcard_eq, Nat.cast_add, add_mul, Real.rpow_add two_pos, pow_add, mul_div_mul_comm,
        mul_comm]
      exact mul_le_mul_of_nonneg_left hviol.le (by positivity)

private theorem card_lt_of_violating [DecidableEq R] {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    {P : ℕ} {w : (D → R) → ℝ}
    (hwM : ∀ H, w H ≤ K / (Fintype.card R : ℝ) ^ Fintype.card D)
    (hW_gt : K * (2 : ℝ) ^ (-((P : ℝ) * δ)) < ∑ H, w H)
    {I : Finset D} {vals : D → R}
    (hviol : (2 : ℝ) ^ ((I.card : ℝ) * δ) / (Fintype.card R : ℝ) ^ I.card <
      (∑ H ∈ BitFixingOracle.agreeSet I vals, w H) / ∑ H, w H) :
    I.card < P := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hW_pos : 0 < ∑ H, w H := lt_trans (by positivity) hW_gt
  have hc_ub : ∑ H ∈ BitFixingOracle.agreeSet I vals, w H ≤ K / (Fintype.card R : ℝ) ^ I.card :=
    (Finset.sum_le_sum fun H _ => hwM H).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, BitFixingOracle.card_agreeSet, ← mul_div_assoc,
        div_eq_div_iff (by positivity) (by positivity), mul_right_comm, ← Nat.cast_pow,
        ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ I), Nat.cast_pow,
        mul_comm]
  have hlt := (mul_lt_mul_of_pos_left hW_gt (by positivity)).trans
    (((lt_div_iff₀ hW_pos).mp hviol).trans_le hc_ub)
  have hpow : (2 : ℝ) ^ (((I.card : ℝ) - (P : ℝ)) * δ) < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_zero (2 : ℝ) ▸
      (mul_lt_iff_lt_one_right (show 0 < K / (Fintype.card R : ℝ) ^ I.card by positivity)).mp <|
        (by
          rw [sub_mul, ← neg_add_eq_sub, Real.rpow_add two_pos]
          ring : _ = _).trans_lt hlt
  have h1 : (I.card : ℝ) < P := by
    nlinarith [(Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow]
  exact_mod_cast h1

private theorem exists_dense_decomposition_of_weights {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (P : ℕ)
    (w : (D → R) → ℝ) (hw0 : ∀ H, 0 ≤ w H)
    (hwM : ∀ H, w H ≤ K / (Fintype.card R : ℝ) ^ Fintype.card D) :
    ∃ (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ),
      (∀ H, 0 ≤ rem H) ∧
      (∑ H, rem H ≤ K * (2 : ℝ) ^ (-((P : ℝ) * δ))) ∧
      (∀ H, w H = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) := by
  classical
  generalize hm : (Finset.univ.filter fun H => 0 < w H).card = m
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    set W : ℝ := ∑ H, w H
    by_cases hW : W ≤ K * (2 : ℝ) ^ (-((P : ℝ) * δ))
    · exact ⟨[], w, hw0, hW, fun H => by simp⟩
    · have hW_gt : K * (2 : ℝ) ^ (-((P : ℝ) * δ)) < W := not_le.mp hW
      have hW_pos : 0 < W := lt_trans (by positivity) hW_gt
      let p : PMF (D → R) := pmfOfWeights w hw0 hW_pos
      let V : Finset (Finset D) := Finset.univ.filter fun I =>
        ∃ vals : D → R, (2 : ℝ) ^ ((I.card : ℝ) * δ) / (Fintype.card R : ℝ) ^ I.card <
          Pr[p, {H | ∀ x ∈ I, H x = vals x}]
      by_cases hV : V.Nonempty
      · obtain ⟨I, hIV, hImax⟩ := Finset.exists_max_image V Finset.card hV
        obtain ⟨vals, hviol⟩ := (Finset.mem_filter.mp hIV).2
        let s : Set (D → R) := {H | ∀ x ∈ I, H x = vals x}
        set c : ℝ := ∑ H ∈ BitFixingOracle.agreeSet I vals, w H
        have hpS : Pr[p, s] = c / W := pmfOfWeights_cylinder_toReal w hw0 hW_pos I vals
        have hpS_pos : 0 < Pr[p, s] := lt_trans (by positivity) hviol
        have hc_pos : 0 < c := by nlinarith [div_mul_cancel₀ c hW_pos.ne']
        have hIcard_lt : I.card < P := card_lt_of_violating hK hδ hwM hW_gt (hpS ▸ hviol)
        obtain ⟨H₀, hH₀supp, hH₀s⟩ := Set.not_disjoint_iff.mp
          (mt (PMF.toOuterMeasure_apply_eq_zero_iff p s).mpr fun h0 => by simp [h0] at hpS_pos)
        have hH₀pos : 0 < w H₀ := (div_pos_iff_of_pos_right hW_pos).mp
          (pmfOfWeights_toReal w hw0 hW_pos H₀ ▸ ENNReal.toReal_pos hH₀supp (PMF.apply_ne_top _ _))
        have hs : ∃ H ∈ s, H ∈ p.support := ⟨H₀, hH₀s, hH₀supp⟩
        let Y : PMF (D → R) := p.filter s hs
        let w' : (D → R) → ℝ := fun H => if H ∈ s then 0 else w H
        have hsub : (Finset.univ.filter fun H => 0 < w' H) ⊂
            (Finset.univ.filter fun H => 0 < w H) :=
          (Finset.ssubset_iff_of_subset fun H hH => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hH ⊢
            split_ifs at hH <;> [exact absurd hH (lt_irrefl 0); exact hH]).mpr
          ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀pos⟩, by simp [w', hH₀s]⟩
        obtain ⟨pieces, rem, hrem0, hremSum, hdecomp⟩ :=
          ih _ (hm ▸ Finset.card_lt_card hsub) w'
            (fun H => by by_cases hH : H ∈ s <;> simp [w', hH, hw0 H])
            (fun H => by by_cases hH : H ∈ s <;> simp [w', hH, hwM H, div_nonneg hK.le]) rfl
        refine ⟨⟨c, hc_pos, ⟨I, hIcard_lt.le, vals⟩, Y, isDenseOn_filter_of_max_violating hs hviol
            fun I' hgt vals' => by_contra fun h => not_lt_of_ge
              (hImax I' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, vals', not_le.mp h⟩)) hgt⟩ ::
          pieces, rem, hrem0, hremSum, fun H => ?_⟩
        simp only [List.map_cons, List.sum_cons, add_assoc, ← hdecomp H, Y, PMF.filter_apply,
          ← PMF.toOuterMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
        by_cases hHs : H ∈ s
        · rw [Set.indicator_of_mem hHs, pmfOfWeights_toReal, hpS, show (∑ b, w b) = W from rfl]
          simp only [w', ite_eq_left hHs, add_zero]
          field_simp [hc_pos.ne', hW_pos.ne']
        · simp [w', hHs]
      · refine ⟨[⟨W, hW_pos, ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩, p,
            ⟨fun _ _ x hx => absurd hx (Finset.notMem_empty x), fun J _ z => by_contra fun hgt =>
              hV ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, not_le.mp hgt⟩⟩⟩⟩],
          fun _ => 0, fun _ => le_rfl,
          by simp only [Finset.sum_const_zero]; positivity, fun H => ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, p,
          pmfOfWeights_toReal, show (∑ b, w b) = W from rfl, mul_div_cancel₀ _ hW_pos.ne']

/-- **CDGS Dense Decomposition Lemma (mass-bound form).** Every oracle distribution
`X : PMF (D → R)` satisfying `(X H).toReal ≤ K / |R| ^ |D|` (`0 < K`) decomposes into a finite
mixture of `(P, δ)`-dense distributions plus a nonnegative residual of total mass at most
`K * 2 ^ (-(P * δ))` for every `P : ℕ` and `0 < δ` ([CorettiDodisGuoSteinberger2018], locator not
verified). -/
theorem exists_dense_decomposition_of_mass_le (X : PMF (D → R)) {K δ : ℝ} (hK : 0 < K)
    (hδ : 0 < δ) (P : ℕ)
    (hX : ∀ H, (X H).toReal ≤ K / (Fintype.card R : ℝ) ^ Fintype.card D) :
    ∃ (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ),
      (∀ H, 0 ≤ rem H) ∧
      (∑ H, rem H ≤ K * (2 : ℝ) ^ (-((P : ℝ) * δ))) ∧
      (∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) :=
  exists_dense_decomposition_of_weights hK hδ P (fun H => (X H).toReal)
    (fun _ => ENNReal.toReal_nonneg) hX

/-- **CDGS Dense Decomposition Lemma (min-entropy deficiency form).** Any oracle distribution
`X : PMF (D → R)` with min-entropy at least `|D| * log₂ |R| - d` decomposes into `(P, δ)`-dense
components plus a residual tail of mass at most `2 ^ (d - P * δ)`
([CorettiDodisGuoSteinberger2018], locator not verified). -/
theorem exists_dense_decomposition_of_minEntropy (X : PMF (D → R)) {d δ : ℝ} (hδ : 0 < δ) (P : ℕ)
    (hH : (Fintype.card D : ℝ) * Real.logb 2 (Fintype.card R) - d ≤
      Probability.PMF.minEntropy X) :
    ∃ (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ),
      (∀ H, 0 ≤ rem H) ∧
      (∑ H, rem H ≤ (2 : ℝ) ^ (d - (P : ℝ) * δ)) ∧
      (∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hmass : ∀ H, (X H).toReal ≤ (2 : ℝ) ^ d / (Fintype.card R : ℝ) ^ Fintype.card D := by
    intro H
    refine ((Probability.PMF.le_minEntropy_iff X).mp hH H).trans_eq ?_
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
      ← div_eq_mul_inv, mul_comm (Fintype.card D : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_logb two_pos (by norm_num) hR_pos, Real.rpow_natCast]
  obtain ⟨pieces, rem, hrem0, hremSum, hdecomp⟩ :=
    exists_dense_decomposition_of_mass_le X (K := (2 : ℝ) ^ d) (by positivity) hδ P hmass
  refine ⟨pieces, rem, hrem0, hremSum.trans_eq ?_, hdecomp⟩
  rw [← Real.rpow_add two_pos, ← sub_eq_add_neg]

end GreedyDecomp

private theorem sum_weights_le_one {D R : Type} [Finite D] [Fintype R] {P : ℕ} {δ : ℝ}
    (X : PMF (D → R)) (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ)
    (hrem0 : ∀ H, 0 ≤ rem H)
    (hdecomp : ∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) :
    (pieces.map (·.weight)).sum ≤ 1 := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have hsum : (∑ H : D → R, (X H).toReal) =
      (pieces.map (·.weight)).sum + ∑ H : D → R, rem H := by
    calc ∑ H : D → R, (X H).toReal
        = (∑ H : D → R, (pieces.map fun c => c.weight * (c.dist H).toReal).sum) +
            ∑ H : D → R, rem H := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun H _ => hdecomp H
      _ = (pieces.map (·.weight)).sum + ∑ H : D → R, rem H := by
          congr 1
          clear hdecomp
          induction pieces with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Probability.PMF.sum_toReal c.dist,
              mul_one, ih]
  rw [Probability.PMF.sum_toReal X] at hsum
  have hrem_nn : 0 ≤ ∑ H : D → R, rem H := Finset.sum_nonneg fun H _ => hrem0 H
  linarith

private theorem evalAgainstOracle_of_decomp {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    {P : ℕ} {δ : ℝ} (X : PMF (D → R)) (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ)
    (hdecomp : ∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    Pr[evalAgainstOracle X prog] =
      (pieces.map fun c => c.weight * Pr[evalAgainstOracle c.dist prog]).sum +
        ∑ H : D → R, rem H * Pr[prog.run fun x => pure (H x)] := by
  simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  calc ∑ H : D → R, (X H).toReal * Pr[prog.run fun x => pure (H x)]
      = (∑ H : D → R, (pieces.map fun c => c.weight * (c.dist H).toReal).sum *
          Pr[prog.run fun x => pure (H x)]) +
        ∑ H : D → R, rem H * Pr[prog.run fun x => pure (H x)] := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun H _ => by rw [hdecomp H, add_mul]
    _ = (pieces.map fun c => c.weight * ∑ H : D → R,
          (c.dist H).toReal * Pr[prog.run fun x => pure (H x)]).sum +
        ∑ H : D → R, rem H * Pr[prog.run fun x => pure (H x)] := by
        congr 1
        clear hdecomp
        induction pieces with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          rw [Finset.sum_add_distrib, ih, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun H _ => by ring

/-! ### Main `AI-ROM` to `BF-ROM` Presampling Theorems -/

section Presampling

private theorem prob_run_eq_of_isQueryBounded_zero {D R : Type}
    {prog : ProbOracleComp (fun _ : D => R) Bool} (hprog : prog.IsQueryBounded 0)
    (H₁ H₂ : D → R) :
    Pr[ProbOracleComp.run prog fun x => pure (H₁ x)] =
      Pr[ProbOracleComp.run prog fun x => pure (H₂ x)] := by
  generalize hk : (0 : ℕ) = k at hprog
  induction hprog with
  | pure b n => rfl
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      rw [prob_run_query_inl, prob_run_query_inl]
      congr 1
      simp only [Sum.elim_inl, add_zero] at hk
      exact Finset.sum_congr rfl fun a _ => ih a hk
    | inr _ =>
      simp at hk

private theorem abs_sum_mul_sub_le {ι : Type*} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |(∑ i, w i * f i) - (∑ i, w i * g i)| ≤ ∑ i, w i * |f i - g i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]

private theorem card_bitString_rpow (S : ℕ) :
    (Fintype.card (BitString S) : ℝ) = (2 : ℝ) ^ (S : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

private theorem list_sum_weighted_le {ι : Type*} (l : List ι) (w f : ι → ℝ) {B : ℝ}
    (h : ∀ x ∈ l, f x ≤ w x * B) :
    (l.map f).sum ≤ (l.map w).sum * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_abs_sum_weighted_sub_le {ι : Type*} (l : List ι) (w f g : ι → ℝ)
    (hw : ∀ x ∈ l, 0 ≤ w x) :
    |(l.map fun x => w x * f x).sum - (l.map fun x => w x * g x).sum| ≤
      (l.map fun x => w x * |f x - g x|).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun y hy => hw y (List.mem_cons_of_mem x hy)))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw x List.mem_cons_self)]

private theorem airomGame_toReal_eq_sum_cond {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) :
    let joint := (uniformOracle D R).map fun H => (A.preprocess H, H)
    Pr[airomGame exp A] =
      ∑ σ : BitString S, ((joint.map Prod.fst) σ).toReal *
        Pr[evalAgainstOracle (Probability.PMF.conditionalSnd joint σ) (exp (A.online σ))] := by
  intro joint
  have h1 := Probability.PMF.sum_conditionalSnd_map (uniformOracle D R) A.preprocess
    (fun σ H => Pr[(exp (A.online σ)).run fun x => pure (H x)])
  have h2 : Pr[airomGame exp A] =
      ∑ H : D → R, ((uniformOracle D R) H).toReal *
        Pr[(exp (A.online (A.preprocess H))).run fun x => pure (H x)] := by
    simp only [airomGame, Probability.PMF.bind_apply_toReal]
  rw [h2, ← h1]
  have hmap := (Probability.PMF.sum_map_mul (uniformOracle D R) A.preprocess (fun σ =>
    ∑ H' : D → R, (Probability.PMF.conditionalSnd joint σ H').toReal *
      Pr[(exp (A.online σ)).run fun x => pure (H' x)])).symm
  have hfst : joint.map Prod.fst = (uniformOracle D R).map A.preprocess := by
    simp only [joint, PMF.map_comp, Function.comp_def]
  rw [hmap, hfst]
  exact Finset.sum_congr rfl fun σ _ => by
    simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal]

private theorem conditionalSnd_uniformOracle_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (preprocess : (D → R) → BitString S) (σ : BitString S)
    (hσ : 0 < ((((uniformOracle D R).map fun H => (preprocess H, H)).map Prod.fst) σ).toReal)
    (H : D → R) :
    (Probability.PMF.conditionalSnd
        ((uniformOracle D R).map fun H => (preprocess H, H)) σ H).toReal ≤
      ((((uniformOracle D R).map fun H => (preprocess H, H)).map Prod.fst) σ).toReal⁻¹ /
        (Fintype.card R : ℝ) ^ Fintype.card D := by
  let joint := (uniformOracle D R).map fun H => (preprocess H, H)
  have hmulR : ((joint.map Prod.fst) σ).toReal *
      (Probability.PMF.conditionalSnd joint σ H).toReal = (joint (σ, H)).toReal := by
    rw [← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
  have hjoint_le : (joint (σ, H)).toReal ≤ 1 / (Fintype.card R : ℝ) ^ Fintype.card D := by
    have hcard : (Fintype.card (D → R) : ℝ) = (Fintype.card R : ℝ) ^ Fintype.card D := by
      simp
    have hle : joint (σ, H) ≤ (Fintype.card (D → R) : ℝ≥0∞)⁻¹ := by
      simp only [joint, PMF.map_apply, uniformOracle, PMF.uniformOfFintype_apply]
      rw [tsum_fintype, Finset.sum_eq_single H]
      · split_ifs <;> simp
      · intro H' _ hne
        have : (σ, H) ≠ (preprocess H', H') := fun h => hne (Prod.mk.inj h).2.symm
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simpa [hcard, one_div] using ENNReal.toReal_mono (by simp) hle
  refine ((le_div_iff₀ hσ).mpr (by linarith)).trans_eq ?_
  ring

private theorem sum_advice_bound {S : ℕ} (μ : PMF (BitString S)) (f : BitString S → ℝ) {B slack : ℝ}
    (hstep : ∀ σ : BitString S, (μ σ).toReal * f σ ≤
      (μ σ).toReal * B + (2 : ℝ) ^ (-((S : ℝ) + slack))) :
    ∑ σ : BitString S, (μ σ).toReal * f σ ≤ B + (2 : ℝ) ^ (-slack) := by
  calc ∑ σ : BitString S, (μ σ).toReal * f σ
      ≤ ∑ σ : BitString S, ((μ σ).toReal * B + (2 : ℝ) ^ (-((S : ℝ) + slack))) :=
        Finset.sum_le_sum fun σ _ => hstep σ
    _ = (∑ σ : BitString S, (μ σ).toReal) * B +
        (Fintype.card (BitString S) : ℝ) * (2 : ℝ) ^ (-((S : ℝ) + slack)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = B + (2 : ℝ) ^ (-slack) := by
        rw [Probability.PMF.sum_toReal μ, one_mul, card_bitString_rpow, ← Real.rpow_add two_pos]
        congr 2
        ring

private theorem exp_log_two_mul_div_le_two {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) :
    Real.exp (Real.log 2 * a / b) ≤ 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc Real.exp (Real.log 2 * a / b)
      ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hb).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

private theorem sum_advice_fiber_bound {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] {S P : ℕ} (hP : 1 ≤ P) {slack B : ℝ} (hslack : 0 < slack)
    (preprocess : (D → R) → BitString S) (f : BitString S → PMF (D → R) → ℝ)
    (hf : ∀ (σ : BitString S),
      let joint := (uniformOracle D R).map fun H => (preprocess H, H)
      let X := Probability.PMF.conditionalSnd joint σ
      0 < ((joint.map Prod.fst) σ).toReal →
      ∀ (pieces : List (DenseComponent D R P (((S : ℝ) + slack) / (P : ℝ)))) (rem : (D → R) → ℝ),
        (∀ H, 0 ≤ rem H) →
        (∑ H, rem H ≤ ((joint.map Prod.fst) σ).toReal⁻¹ * (2 : ℝ) ^ (-((S : ℝ) + slack))) →
        (∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) →
        f σ X ≤ B + ((joint.map Prod.fst) σ).toReal⁻¹ * (2 : ℝ) ^ (-((S : ℝ) + slack))) :
    let joint := (uniformOracle D R).map fun H => (preprocess H, H)
    ∑ σ : BitString S, ((joint.map Prod.fst) σ).toReal *
      f σ (Probability.PMF.conditionalSnd joint σ) ≤ B + (2 : ℝ) ^ (-slack) := by
  intro joint
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hδ_pos : 0 < ((S : ℝ) + slack) / (P : ℝ) := div_pos (by positivity) hP_pos
  have hPδ : (P : ℝ) * (((S : ℝ) + slack) / (P : ℝ)) = (S : ℝ) + slack :=
    mul_div_cancel₀ _ hP_pos.ne'
  refine sum_advice_bound (joint.map Prod.fst)
    (fun σ => f σ (Probability.PMF.conditionalSnd joint σ)) fun σ => ?_
  by_cases hp : ((joint.map Prod.fst) σ).toReal = 0
  · rw [hp, zero_mul, zero_mul, zero_add]
    positivity
  · have hp_pos : 0 < ((joint.map Prod.fst) σ).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    let X := Probability.PMF.conditionalSnd joint σ
    obtain ⟨pieces, rem, hrem0, hremSum, hdecomp⟩ :=
      exists_dense_decomposition_of_mass_le X (K := ((joint.map Prod.fst) σ).toReal⁻¹)
        (inv_pos.mpr hp_pos) hδ_pos P (conditionalSnd_uniformOracle_le preprocess σ hp_pos)
    rw [hPδ] at hremSum
    have hmul := mul_le_mul_of_nonneg_left
      (hf σ hp_pos pieces rem hrem0 hremSum hdecomp) hp_pos.le
    rw [mul_add, mul_inv_cancel_left₀ hp_pos.ne'] at hmul
    exact hmul

variable {D R γ α : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]

/-- **CDGS Bit-Fixing Presampling Theorem (search, universal `BF-ROM` bound form).**
For every `(S, T)`-`AI-ROM` adversary `A` (deterministic offline preprocessing, WLOG maximal by
averaging), every single-stage online experiment `exp` mapping `T`-query algorithms to
`T_exp`-query Boolean programs, every `P ≥ 1`, and every failure slack `slack > 0`: if every
`P`-bit-fixing oracle yields success probability at most `ε` for `A.online σ`, then
`Pr[airomGame exp A] ≤ exp(log 2 * (S + slack) * T_exp / P) * ε + 2 ^ (-slack)`
([CorettiDodisGuoSteinberger2018], sharpening [Unruh2007]; locators not verified). -/
theorem airom_to_bfrom_search_of_le {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      Pr[bfromGame O exp (A.online σ)] ≤ ε) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * ε +
        (2 : ℝ) ^ (-slack) := by
  have hε : 0 ≤ ε :=
    le_trans ENNReal.toReal_nonneg
      (hbf ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩ (fun _ => false))
  set δ : ℝ := ((S : ℝ) + slack) / (P : ℝ)
  set B : ℝ := Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * ε
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hδ_pos : 0 < δ := div_pos (by positivity) hP_pos
  rw [Game.coe_succProbability, airomGame_toReal_eq_sum_cond]
  refine sum_advice_fiber_bound hP hslack A.preprocess
    (fun σ X => Pr[evalAgainstOracle X (exp (A.online σ))])
    fun σ _ pieces rem hrem0 hremSum hdecomp => ?_
  have hterm1 : (pieces.map fun c =>
      c.weight * Pr[evalAgainstOracle c.dist (exp (A.online σ))]).sum ≤ B := by
    refine (list_sum_weighted_le pieces (·.weight) _ fun c _ => ?_).trans
      (mul_le_of_le_one_left (by positivity) (sum_weights_le_one _ pieces rem hrem0 hdecomp))
    refine mul_le_mul_of_nonneg_left ?_ c.weight_pos.le
    have hd := dense_to_bitFixing_search c.oracle hδ_pos.le c.dense (hexp (A.online σ) (hA σ))
    have harg : Real.log 2 * (T_exp : ℝ) * δ =
        Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) := by
      dsimp only [δ]
      ring
    rw [harg] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (hbf c.oracle σ) (Real.exp_pos _).le)
  have hterm2 : ∑ H : D → R, rem H * Pr[(exp (A.online σ)).run fun x => pure (H x)] ≤
      ((((uniformOracle D R).map fun H => (A.preprocess H, H)).map Prod.fst) σ).toReal⁻¹ *
        (2 : ℝ) ^ (-((S : ℝ) + slack)) := by
    calc ∑ H : D → R, rem H * Pr[(exp (A.online σ)).run fun x => pure (H x)]
        ≤ ∑ H : D → R, rem H * 1 := Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left (Probability.PMF.toReal_apply_le_one _ _) (hrem0 H)
      _ ≤ _ := by simpa using hremSum
  rw [evalAgainstOracle_of_decomp _ pieces rem hdecomp]
  linarith

/-- **CDGS Bit-Fixing Presampling Theorem (search, `bfromMaxSucc` form).**
Lifts any single-stage `BF-ROM` search bound to `(S, T)`-`AI-ROM` adversaries with deterministic
offline preprocessing ([CorettiDodisGuoSteinberger2018], sharpening [Unruh2007]; locators not
verified). -/
theorem airom_to_bfrom_search {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) *
          (bfromMaxSucc D R P T exp : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le exp hexp A hA hP hslack fun O σ => by
    exact_mod_cast le_bfromMaxSucc O exp (A.online σ) (hA σ)

/-- **CDGS Search Presampling Specialization (`(S + slack) * T_exp ≤ P`).**
When the presampling budget `P` dominates `(S + slack) * T_exp`, the multiplicative loss is at most
`2` ([CorettiDodisGuoSteinberger2018], locator not verified). Valid even at `T_exp = 0, P = 0`
since a zero-query experiment is oracle-independent. -/
theorem airom_to_bfrom_search_two {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤
      2 * (bfromMaxSucc D R P T exp : ℝ) + (2 : ℝ) ^ (-slack) := by
  by_cases hT : T_exp = 0
  · subst hT
    let O₀ : BitFixingOracle D R P := ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩
    rw [Game.coe_succProbability, airomGame_toReal_eq_sum_cond]
    have hconst (σ : BitString S) (μ ν : PMF (D → R)) :
        Pr[evalAgainstOracle μ (exp (A.online σ))] =
          Pr[evalAgainstOracle ν (exp (A.online σ))] := by
      have hq := hexp (A.online σ) (hA σ)
      simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
      have h1 : ∀ H : D → R, Pr[(exp (A.online σ)).run fun x => pure (H x)] =
          Pr[(exp (A.online σ)).run fun x => pure (O₀.vals x)] := fun H =>
        prob_run_eq_of_isQueryBounded_zero hq H O₀.vals
      simp_rw [h1, ← Finset.sum_mul, Probability.PMF.sum_toReal]
    have hle_bfrom : ∑ σ : BitString S,
        ((((uniformOracle D R).map fun H => (A.preprocess H, H)).map Prod.fst) σ).toReal *
          Pr[evalAgainstOracle
            (Probability.PMF.conditionalSnd
              ((uniformOracle D R).map fun H => (A.preprocess H, H)) σ) (exp (A.online σ))] ≤
        (bfromMaxSucc D R P T exp : ℝ) := by
      calc _ ≤ ∑ σ : BitString S,
              ((((uniformOracle D R).map fun H => (A.preprocess H, H)).map Prod.fst) σ).toReal *
                (bfromMaxSucc D R P T exp : ℝ) := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [hconst σ _ O₀.toPMF]
            exact_mod_cast le_bfromMaxSucc O₀ exp (A.online σ) (hA σ)
        _ = (bfromMaxSucc D R P T exp : ℝ) := by
            rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-slack) := by positivity
    linarith [NNReal.coe_nonneg (bfromMaxSucc D R P T exp)]
  · have hT_pos : (0 : ℝ) < T_exp := by exact_mod_cast Nat.pos_of_ne_zero hT
    have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le : Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
      simpa only [mul_assoc] using exp_log_two_mul_div_le_two hP_pos hregime
    exact (airom_to_bfrom_search exp hexp A hA hP hslack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (NNReal.coe_nonneg _)) le_rfl)

/-- **CDGS Bit-Fixing Presampling Theorem (distinguishing, sharp exponential form).**
For two single-stage online oracle experiments `exp₀, exp₁` sharing the random oracle `H` and
mapping `T`-query algorithms to `T_exp`-query Boolean programs, any `(S, T)`-`AI-ROM` adversary
(deterministic offline preprocessing, WLOG maximal by averaging) satisfies
`Adv(G₀, G₁) ≤ ε + 2 * (1 - exp(-(log 2 * (S + slack) * T_exp / P))) + 2 ^ (-slack)` whenever every
`P`-bit-fixing oracle has advantage at most `ε` ([CorettiDodisGuoSteinberger2018], sharpening
[Unruh2007]; locators not verified). Valid for all `P ≥ 1` and `slack > 0`. -/
theorem airom_to_bfrom_distinguish_exp_of_le {S T T_exp P : ℕ}
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp₀ : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp₀ B).IsQueryBounded T_exp)
    (hexp₁ : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.advantage (bfromGame O exp₀ (A.online σ)) (bfromGame O exp₁ (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤
      ε + 2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  have hε : 0 ≤ ε :=
    le_trans (NNReal.coe_nonneg _)
      (hbf ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩ (fun _ => false))
  let joint := (uniformOracle D R).map fun H => (A.preprocess H, H)
  set δ : ℝ := ((S : ℝ) + slack) / (P : ℝ)
  set η : ℝ := 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hδ_pos : 0 < δ := div_pos (by positivity) hP_pos
  have hη_nn : 0 ≤ η := sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
    div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
      (Nat.cast_nonneg _)) hP_pos.le
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    airomGame_toReal_eq_sum_cond exp₀ A, airomGame_toReal_eq_sum_cond exp₁ A]
  refine (abs_sum_mul_sub_le _ _ _ fun _ => ENNReal.toReal_nonneg).trans ?_
  refine sum_advice_fiber_bound hP hslack A.preprocess
    (fun σ X => |Pr[evalAgainstOracle X (exp₀ (A.online σ))] -
      Pr[evalAgainstOracle X (exp₁ (A.online σ))]|) fun σ _ pieces rem hrem0 hremSum hdecomp => ?_
  have hdiff_pieces :
      |(pieces.map fun c => c.weight * Pr[evalAgainstOracle c.dist (exp₀ (A.online σ))]).sum -
        (pieces.map fun c => c.weight * Pr[evalAgainstOracle c.dist (exp₁ (A.online σ))]).sum| ≤
        ε + 2 * η := by
    refine (list_abs_sum_weighted_sub_le pieces (·.weight) _ _ fun c _ => c.weight_pos.le).trans
      ((list_sum_weighted_le pieces (·.weight) _ fun c _ => ?_).trans
        (mul_le_of_le_one_left (by linarith) (sum_weights_le_one _ pieces rem hrem0 hdecomp)))
    refine mul_le_mul_of_nonneg_left ?_ c.weight_pos.le
    have harg : Real.log 2 * (T_exp : ℝ) * δ =
        Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) := by
      dsimp only [δ]
      ring
    have hd₀ := harg ▸ dense_to_bitFixing_distinguish c.oracle hδ_pos.le c.dense
      (hexp₀ (A.online σ) (hA σ))
    have hd₁ := harg ▸ dense_to_bitFixing_distinguish c.oracle hδ_pos.le c.dense
      (hexp₁ (A.online σ) (hA σ))
    have hbf_c : (Game.advantage (evalAgainstOracle c.oracle.toPMF (exp₀ (A.online σ)))
        (evalAgainstOracle c.oracle.toPMF (exp₁ (A.online σ))) : ℝ) ≤ ε := hbf c.oracle σ
    have htri : (Game.advantage (evalAgainstOracle c.dist (exp₀ (A.online σ)))
        (evalAgainstOracle c.dist (exp₁ (A.online σ))) : ℝ) ≤ η + (ε + η) := by
      game_trans using [hd₀, hbf_c, hd₁]
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at htri
    linarith
  have hdiff_rem :
      |(∑ H : D → R, rem H * Pr[(exp₀ (A.online σ)).run fun x => pure (H x)]) -
        (∑ H : D → R, rem H * Pr[(exp₁ (A.online σ)).run fun x => pure (H x)])| ≤
        ((joint.map Prod.fst) σ).toReal⁻¹ * (2 : ℝ) ^ (-((S : ℝ) + slack)) := by
    refine (abs_sum_mul_sub_le rem _ _ hrem0).trans ?_
    calc ∑ H : D → R, rem H * |Pr[(exp₀ (A.online σ)).run fun x => pure (H x)] -
            Pr[(exp₁ (A.online σ)).run fun x => pure (H x)]|
        ≤ ∑ H : D → R, rem H * 1 := Finset.sum_le_sum fun H _ =>
          mul_le_mul_of_nonneg_left (by
            simpa only [Game.coe_advantage, Game.coe_succProbability] using
              NNReal.coe_le_one.mpr (Game.advantage_le_one
                (ProbComp.eval ((exp₀ (A.online σ)).run fun x => pure (H x)))
                (ProbComp.eval ((exp₁ (A.online σ)).run fun x => pure (H x))))) (hrem0 H)
      _ ≤ _ := by simpa only [mul_one] using hremSum
  rw [evalAgainstOracle_of_decomp _ pieces rem hdecomp,
    evalAgainstOracle_of_decomp _ pieces rem hdecomp, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hdiff_pieces hdiff_rem)

/-- **CDGS Bit-Fixing Presampling Theorem (distinguishing, linear `O((S + slack) * T_exp / P)`
form).** Linearizes `1 - exp(-x) ≤ x` from `airom_to_bfrom_distinguish_exp_of_le`
([CorettiDodisGuoSteinberger2018], sharpening [Unruh2007]'s `O(√(ST / P))` bound; locators not
verified). Valid unconditionally for all `P ≥ 1` and `slack > 0`. -/
theorem airom_to_bfrom_distinguish_of_le {S T T_exp P : ℕ}
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp₀ : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp₀ B).IsQueryBounded T_exp)
    (hexp₁ : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.advantage (bfromGame O exp₀ (A.online σ)) (bfromGame O exp₁ (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤
      ε + 2 * Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h1 := airom_to_bfrom_distinguish_exp_of_le exp₀ exp₁ hexp₀ hexp₁ A hA hP hslack hbf
  have h2 := Real.add_one_le_exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))
  have h3 : 2 * (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) =
      2 * Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) := by ring
  linarith

/-- **CDGS Bit-Fixing Presampling Theorem (distinguishing, `bfromMaxAdvantage` form).**
Lifts any single-stage `BF-ROM` distinguishing bound to `(S, T)`-`AI-ROM` adversaries with
deterministic offline preprocessing ([CorettiDodisGuoSteinberger2018], sharpening [Unruh2007];
locators not verified). -/
theorem airom_to_bfrom_distinguish {S T T_exp P : ℕ}
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp₀ : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp₀ B).IsQueryBounded T_exp)
    (hexp₁ : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤
      (bfromMaxAdvantage D R P T exp₀ exp₁ : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le exp₀ exp₁ hexp₀ hexp₁ A hA hP hslack
    fun O σ => by exact_mod_cast le_bfromMaxAdvantage O exp₀ exp₁ (A.online σ) (hA σ)

end Presampling

end Cslib.Crypto.AIROM
