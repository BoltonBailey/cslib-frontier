/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.SumsetCorrelationBreaker
public import CslibFrontier.Probability.Extractor.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Positivity

/-!
# Alternating extraction and polynomial `𝔽₂`-linear correlation breakers

This module develops alternating extraction (`altExt`) and polynomial weak-seed correlation
breakers (`vanderCB`) toward #7793, building on `CslibFrontier.Probability.MinEntropy.ChainRule`
and `CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.SumsetCorrelationBreaker`:

1. **Strong extraction with imperfect seeds**:
   * `dist_strongExtractor_nearUniform_seed_le`: a strong `(k, ε)`-extractor evaluated on an
     independent `k`-source and a seed `η`-close to uniform yields output `(η + ε)`-close to
     uniform jointly with any side information determining the seed (no factor-of-2 loss).
   * `dist_strongExtractor_nearUniform_seed_add_le`: same bound with an arbitrary seed-side XOR
     shift, enabling linear extraction on sumset sources `A + B`.
   * `dist_strongExtractor_weakSeed_le`: weak-seed bootstrap bound `|Seed| * 2 ^ (-kSeed) * ε`
     when the seed only has min-entropy `kSeed`.

2. **Alternating extraction (`altExt`)**:
   * Defined abstractly over any pair of seeded extractors
     `ext1 : BitString nX → BitString d1 → BitString d2` and
     `ext2 : BitString nY → BitString d2 → BitString d1`.
   * **Per-round active-source linearity** (`altExtR_add_source`, `altExtS_add_source`): when
     `ext1` / `ext2` are `𝔽₂`-linear in their source argument (`IsLinearStrongExtractor`), each
     individual alternating-extraction step is `𝔽₂`-linear in its active source (while multi-round
     `altExt` is nonlinear in the seed and across ≥ 2 rounds).
   * **Exact look-ahead / conditional-independence theorem (`dist_altExt_lookAhead_le`)**: for
     independent `(X, X')` and `(Y, Y', S_0, S'_0)` with `r` tampered copies, the `k`-th output
     `R_k` is within `η₀ + (k + 1) * ε₁ + k * ε₂ + (2 * k + 2) * δ` of uniform jointly with
     `(Y, Y', S₀, S'₀, R_0..R_{k-1}, R'_0..R'_k)` (and hence jointly with the entire preceding
     transcript `(S_0..S_k, S'_0..S'_k, R_0..R_{k-1}, R'_0..R'_k)`).
   * **Sumset alternating extraction (`dist_altExt_sumset_lookAhead_le`)**: when `ext1` and `ext2`
     are `IsLinearStrongExtractor`, running `altExt` on a sumset `A + B` satisfies the same
     look-ahead theorem by absorbing passive-source evaluations as XOR shifts.

3. **Polynomial (`BinaryField`) linear weak-seed correlation breaker (`vanderCB`)**:
   * Directly satisfies `#8213`'s strictly-linear `IsLinearWeakSeedCB` interface over `Advice =
     BitString ℓ` (`2 ^ ℓ` advice strings) using only `(t + 1) * ℓ` source bits (an exponential
     advice-length compression over `blockDotCB`'s `2 ^ ℓ * ℓ` bits), via polynomial evaluation
     over `BinaryField ℓ` and Chor–Goldreich (`isLinearWeakSeedCB_vander`). Like `blockDotCB`,
     it still requires high source min-entropy `kSrc > t * ℓ`.

These theorems are **intermediate building blocks** toward #7793, not [Li2023] Theorem 7.13;
the Cohen–Chattopadhyay–Li flip-flop primitive (`flipFlop`) and logarithmic-entropy
sumset instantiation into `SumsetBridge` remain open in #7793.

## Main definitions

* `Cslib.AffineDisperser.Li.altExt`, `Cslib.AffineDisperser.Li.altExtR`,
  `Cslib.AffineDisperser.Li.altExtS`: alternating extraction protocol.
* `Cslib.AffineDisperser.Li.vanderCB`: Vandermonde / polynomial `𝔽₂`-linear weak-seed
  correlation breaker over `BinaryField ℓ`.

## Main results

* `Cslib.AffineDisperser.Li.dist_strongExtractor_nearUniform_seed_le`,
  `Cslib.AffineDisperser.Li.dist_strongExtractor_nearUniform_seed_add_le`,
  `Cslib.AffineDisperser.Li.dist_strongExtractor_weakSeed_le`: strong extraction with imperfect
  seeds.
* `Cslib.AffineDisperser.Li.altExtR_add_source`, `Cslib.AffineDisperser.Li.altExtS_add_source`:
  per-round `𝔽₂`-linearity in the active source.
* `Cslib.AffineDisperser.Li.dist_altExt_lookAhead_le`,
  `Cslib.AffineDisperser.Li.dist_altExt_sumset_lookAhead_le`: two-source and sumset alternating
  extraction look-ahead theorems.
* `Cslib.AffineDisperser.Li.isLinearWeakSeedCB_vander`: polynomial `IsLinearWeakSeedCB` instance.

## References

* [E. Chattopadhyay and D. Zuckerman, *Explicit Two-Source Extractors and Resilient
  Functions*][ChattopadhyayZuckerman2019] (locator not verified against primary PDF)
* [B. Chor and O. Goldreich, *Unbiased Bits from Sources of Weak Randomness and Probabilistic
  Communication Complexity*][ChorGoldreich1988]
* [Y. Dodis, R. Ostrovsky, L. Reyzin, A. Smith, *Fuzzy Extractors: How to Generate Strong Keys from
  Biometrics and Other Noisy Data*][DodisOstrovskyReyzinSmith2008], arXiv:cs/0602007v4, §2.4,
  Lemma 2.2 (pp. 9-10 / PDF pp. 10-11; proof in Appendix A, pp. 38-39 / PDF pp. 39-40)
* [X. Li, *Two Source Extractors for Asymptotically Optimal Entropy, and (Many) More*][Li2023],
  ECCC TR23-023 revision 1 (alternating extraction and sumset correlation breakers; locator not
  verified against primary PDF beyond Definition 1.1 and Theorem 7.13)
-/

public section

namespace Cslib.AffineDisperser.Li

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset

/-! ### 1. Strong extraction with imperfect seeds -/

section ImperfectSeed

/-- **Strong extraction with a near-uniform seed (exact, no factor-of-2 loss)**:
if `ext` is a strong `(k, ε)`-extractor and `k ≤ minEntropy PX`, then evaluating `ext` on `PX`
and a seed `seed Y` driven by an independent distribution `PY` yields output within
`dist (PY.map seed) U_Seed + ε` of uniform jointly with `Y`. -/
theorem dist_strongExtractor_nearUniform_seed_le
    {Input Seed Output β : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [Fintype β]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsStrongExtractor ext k ε)
    {PX : PMF Input} (hPX : k ≤ minEntropy PX)
    (PY : PMF β) (seed : β → Seed) :
    dist
      (PY.bind fun y => PX.map fun x => (y, ext x (seed y)))
      (PY.bind fun y => (PMF.uniformOfFintype Output).map fun u => (y, u)) ≤
      dist (PY.map seed) (PMF.uniformOfFintype Seed) + ε := by
  have hmapL (y : β) :
      (PX.map fun x => (y, ext x (seed y))) = (PX.map fun x => ext x (seed y)).map (y, ·) :=
    (PMF.map_comp _ _ _).symm
  simp only [hmapL]
  rw [dist_bind_pair, ← sum_map_mul PY seed
    (fun s => dist (PX.map fun x => ext x s) (PMF.uniformOfFintype Output))]
  set p := PY.map seed
  set q := PMF.uniformOfFintype Seed
  let f : Seed → ℝ := fun s => dist (PX.map fun x => ext x s) (PMF.uniformOfFintype Output)
  have hf_sum : ∑ s : Seed, (q s).toReal * f s ≤ ε := by
    rw [sum_uniform_dist_strongExtractor]
    exact hext PX hPX
  have hdiff : ∑ s : Seed, (p s).toReal * f s - ∑ s : Seed, (q s).toReal * f s ≤ dist p q := by
    rw [← Finset.sum_sub_distrib, dist_eq_sum_filter_lt, Finset.sum_filter]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← sub_mul]
    split_ifs with hlt
    · exact mul_le_of_le_one_right (sub_pos.mpr hlt).le (dist_le_one _ _)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hlt)) dist_nonneg
  linarith

/-- **Shifted strong extraction with a near-uniform seed**: adding a `Y`-determined XOR mask
`shift y` to the output preserves `dist_strongExtractor_nearUniform_seed_le`. -/
theorem dist_strongExtractor_nearUniform_seed_add_le
    {Input Seed β : Type*} {m : ℕ} [Fintype Seed] [Nonempty Seed] [Fintype β]
    {ext : Input → Seed → BitString m} {k ε : ℝ}
    (hext : IsStrongExtractor ext k ε)
    {PX : PMF Input} (hPX : k ≤ minEntropy PX)
    (PY : PMF β) (seed : β → Seed) (shift : β → BitString m) :
    dist
      (PY.bind fun y => PX.map fun x => (y, ext x (seed y) + shift y))
      (PY.bind fun y => (PMF.uniformOfFintype (BitString m)).map fun u => (y, u)) ≤
      dist (PY.map seed) (PMF.uniformOfFintype Seed) + ε := by
  let e : β × BitString m ≃ β × BitString m :=
    { toFun := fun ⟨y, z⟩ => (y, z + shift y)
      invFun := fun ⟨y, z⟩ => (y, z + shift y)
      left_inv := fun ⟨y, z⟩ => Prod.ext rfl (by simp [add_assoc, BitString.add_self])
      right_inv := fun ⟨y, z⟩ => Prod.ext rfl (by simp [add_assoc, BitString.add_self]) }
  have hL :
      (PY.bind fun y => PX.map fun x => (y, ext x (seed y) + shift y)) =
      (PY.bind fun y => PX.map fun x => (y, ext x (seed y))).map e := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]
  have hR :
      (PY.bind fun y => (PMF.uniformOfFintype (BitString m)).map fun u => (y, u)) =
      (PY.bind fun y => (PMF.uniformOfFintype (BitString m)).map fun u => (y, u)).map e := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]
    refine congrArg (PY.bind ·) (funext fun y => ?_)
    relabel_uniform (fun u => u + shift y)
  rw [hL, hR]
  exact (dist_map_le _ _ e).trans
    (dist_strongExtractor_nearUniform_seed_le hext hPX PY seed)

/-- **Weak-seed bootstrap for strong extractors**: if `PY.map seed` has min-entropy at least
`kSeed`, then evaluating a strong `(k, ε)`-extractor on `PX` and `seed Y` yields output within
`|Seed| * 2 ^ (-kSeed) * ε` of uniform jointly with `Y`. -/
theorem dist_strongExtractor_weakSeed_le
    {Input Seed Output β : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [Fintype β]
    {ext : Input → Seed → Output} {k kSeed ε : ℝ}
    (hext : IsStrongExtractor ext k ε)
    {PX : PMF Input} (hPX : k ≤ minEntropy PX)
    (PY : PMF β) (seed : β → Seed)
    (hseed : kSeed ≤ minEntropy (PY.map seed)) :
    dist
      (PY.bind fun y => PX.map fun x => (y, ext x (seed y)))
      (PY.bind fun y => (PMF.uniformOfFintype Output).map fun u => (y, u)) ≤
      (Fintype.card Seed : ℝ) * (2 : ℝ) ^ (-kSeed) * ε := by
  have hmapL (y : β) :
      (PX.map fun x => (y, ext x (seed y))) = (PX.map fun x => ext x (seed y)).map (y, ·) :=
    (PMF.map_comp _ _ _).symm
  simp only [hmapL]
  rw [dist_bind_pair, ← sum_map_mul PY seed
    (fun s => dist (PX.map fun x => ext x s) (PMF.uniformOfFintype Output))]
  have hcard_pos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos
  calc ∑ s : Seed, ((PY.map seed) s).toReal *
        dist (PX.map fun x => ext x s) (PMF.uniformOfFintype Output)
      ≤ ∑ s : Seed, ((Fintype.card Seed : ℝ) * (2 : ℝ) ^ (-kSeed)) *
          (((PMF.uniformOfFintype Seed) s).toReal *
            dist (PX.map fun x => ext x s) (PMF.uniformOfFintype Output)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        rw [PMF.uniformOfFintype_apply_toReal, mul_right_comm, mul_inv_cancel₀ (by positivity),
          one_mul]
        exact (le_minEntropy_iff _).mp hseed s
    _ = ((Fintype.card Seed : ℝ) * (2 : ℝ) ^ (-kSeed)) *
          ∑ s : Seed, ((PMF.uniformOfFintype Seed) s).toReal *
            dist (PX.map fun x => ext x s) (PMF.uniformOfFintype Output) :=
        (Finset.mul_sum ..).symm
    _ ≤ (Fintype.card Seed : ℝ) * (2 : ℝ) ^ (-kSeed) * ε := by
        rw [sum_uniform_dist_strongExtractor]
        exact mul_le_mul_of_nonneg_left (hext PX hPX) (by positivity)

end ImperfectSeed

/-! ### 2. Conditional-independence engine (`CondState`) -/

section CondEngine

/-- A conditioned product state `(μ, PX, PY)` together with a high-probability good transcript set
`good` whose complement has probability at most `bad`. -/
private structure CondState (α β T : Type) where
  -- mono-type: fixed to Type to match PMF/Fintype universe
  μ : PMF T
  PX : T → PMF α
  PY : T → PMF β
  good : Set T
  bad : ℝ
  hbad : (μ.toOuterMeasure goodᶜ).toReal ≤ bad

namespace CondState

/-- Joint distribution `(τ, (x, y))` of a conditioned product state. -/
private noncomputable def joint {α β T : Type} (S : CondState α β T) : PMF (T × (α × β)) :=
  S.μ.bind fun τ => (S.PX τ).bind fun x => (S.PY τ).map fun y => (τ, (x, y))

private theorem support_of_mem_joint {α β T : Type} (S : CondState α β T)
    {τ : T} {x : α} {y : β} (hmem : (τ, (x, y)) ∈ S.joint.support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support := by
  dsimp only [joint] at hmem
  supp_cases hmem
  exact ⟨‹_›, ‹_›, ‹_›⟩

/-- Joint distribution `(obs x y, (x, y))` of independent `PX₀, PY₀`. -/
private noncomputable def realJoint {α β T : Type} (PX₀ : PMF α) (PY₀ : PMF β)
    (obs : α → β → T) : PMF (T × (α × β)) :=
  PX₀.bind fun x => PY₀.map fun y => (obs x y, (x, y))

open Classical in
/-- Average distance from uniform of a `Y`-measurable seed over good transcripts. -/
private noncomputable def seedErrY {α β T Seed : Type} [Fintype T] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (seed : T → β → Seed) : ℝ :=
  ∑ τ, if τ ∈ S.good then
    (S.μ τ).toReal * dist ((S.PY τ).map (seed τ)) (PMF.uniformOfFintype Seed)
  else 0

/-- Swap the roles of `X` and `Y`. -/
private noncomputable def swap {α β T : Type} (S : CondState α β T) : CondState β α T where
  μ := S.μ
  PX := S.PY
  PY := S.PX
  good := S.good
  bad := S.bad
  hbad := S.hbad

/-- Average distance from uniform of an `X`-measurable seed over good transcripts. -/
private noncomputable def seedErrX {α β T Seed : Type} [Fintype T] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (seed : T → α → Seed) : ℝ :=
  S.swap.seedErrY seed

private theorem swap_joint {α β T : Type} (S : CondState α β T) :
    S.swap.joint = S.joint.map fun ⟨τ, x, y⟩ => (τ, (y, x)) := by
  dsimp only [swap, joint]
  pmf_swap

/-- Initial unconditioned state on `Unit`. -/
private noncomputable def init {α β : Type} (PX₀ : PMF α) (PY₀ : PMF β) :
    CondState α β Unit where
  μ := PMF.pure ()
  PX _ := PX₀
  PY _ := PY₀
  good := Set.univ
  bad := 0
  hbad := by simp

private theorem init_joint {α β : Type} (PX₀ : PMF α) (PY₀ : PMF β) :
    (init PX₀ PY₀).joint = realJoint PX₀ PY₀ (fun _ _ => ()) := by
  simp only [init, joint, realJoint, PMF.pure_bind]

open Classical in
private theorem condY_hbad {α β T L : Type} [Finite T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    let μ' : PMF (T × L) :=
      S.μ.bind fun τ => (((S.PY τ).map fun y => (leak τ y, y)).map Prod.fst).map (τ, ·)
    let good' : Set (T × L) := {p | p.1 ∈ S.good ∧
      δ / Fintype.card L ≤ ((((S.PY p.1).map fun y => (leak p.1 y, y)).map Prod.fst) p.2).toReal}
    (μ'.toOuterMeasure good'ᶜ).toReal ≤ S.bad + δ := by
  let _ : Fintype T := Fintype.ofFinite T
  intro μ' good'
  let ν (τ : T) : PMF L := ((S.PY τ).map fun y => (leak τ y, y)).map Prod.fst
  rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  have hpt (τ : T) (ℓ : L) :
      (if (τ, ℓ) ∈ good'ᶜ then (μ' (τ, ℓ)).toReal else 0) ≤
      (S.μ τ).toReal * ((ν τ) ℓ).toReal * (if τ ∈ S.goodᶜ then (1 : ℝ) else 0) +
      (S.μ τ).toReal *
        (if ((ν τ) ℓ).toReal < δ / Fintype.card L then ((ν τ) ℓ).toReal else 0) := by
    rw [show (μ' (τ, ℓ)).toReal = (S.μ τ).toReal * ((ν τ) ℓ).toReal by
      simp only [μ', ν, bind_map_prodMk_apply, ENNReal.toReal_mul]]
    dsimp only [good', ν]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
    by_cases hG : τ ∈ S.good <;>
      by_cases hL : (((S.PY τ).map fun y => (leak τ y, y)).map Prod.fst ℓ).toReal <
        δ / Fintype.card L
    · simp only [hG, hL, not_true_eq_false, false_or, ↓reduceIte, mul_zero, zero_add, le_refl]
    · simp only [hG, hL, not_true_eq_false, or_self, ↓reduceIte, mul_zero, zero_add, le_refl]
    · simp only [hG, hL, not_false_eq_true, true_or, ↓reduceIte, mul_one]
      linarith [mul_nonneg (ENNReal.toReal_nonneg (a := S.μ τ))
        (ENNReal.toReal_nonneg (a := (ν τ) ℓ))]
    · simp only [hG, hL, not_false_eq_true, true_or, ↓reduceIte, mul_one, mul_zero, add_zero,
        le_refl]
  refine (Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun ℓ _ => by convert hpt τ ℓ).trans ?_
  have hsum1 (τ : T) :
      (∑ ℓ : L, ((S.μ τ).toReal * ((ν τ) ℓ).toReal * (if τ ∈ S.goodᶜ then (1 : ℝ) else 0) +
        (S.μ τ).toReal *
          (if ((ν τ) ℓ).toReal < δ / Fintype.card L then ((ν τ) ℓ).toReal else 0))) =
      (if τ ∈ S.goodᶜ then (S.μ τ).toReal else 0) +
      (S.μ τ).toReal *
        ((ν τ).toOuterMeasure {ℓ | ((ν τ) ℓ).toReal < δ / Fintype.card L}).toReal := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal, mul_one,
      ← Finset.mul_sum, toOuterMeasure_apply_toReal]
    congr 1
    by_cases h : τ ∈ S.goodᶜ <;> simp [h]
  simp_rw [hsum1, Finset.sum_add_distrib]
  refine add_le_add (le_trans ?_ S.hbad)
    (PMF.sum_toReal_mul_le_of_support S.μ fun τ _ => toOuterMeasure_badLeak_le (ν τ) hδ)
  rw [toOuterMeasure_apply_toReal]
  exact Finset.sum_le_sum fun _ _ => by convert le_rfl

open Classical in
/-- Condition the `Y`-side on a deterministic leakage `leak : T → β → L`. -/
private noncomputable def condY {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    CondState α β (T × L) where
  μ := S.μ.bind fun τ => (((S.PY τ).map fun y => (leak τ y, y)).map Prod.fst).map (τ, ·)
  PX p := S.PX p.1
  PY p := conditionalSnd ((S.PY p.1).map fun y => (leak p.1 y, y)) p.2
  good := {p | p.1 ∈ S.good ∧
    δ / Fintype.card L ≤ ((((S.PY p.1).map fun y => (leak p.1 y, y)).map Prod.fst) p.2).toReal}
  bad := S.bad + δ
  hbad := condY_hbad S leak hδ

private theorem condY_joint {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (S.condY leak hδ).joint = S.joint.map fun ⟨τ, x, y⟩ => ((τ, leak τ y), (x, y)) := by
  simp only [condY, joint, PMF.bind_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (S.μ.bind ·) (funext fun τ => ?_)
  let J := (S.PY τ).map fun y => (leak τ y, y)
  have hswap : ((J.map Prod.fst).bind fun ℓ =>
      (S.PX τ).bind fun x => (conditionalSnd J ℓ).map fun y => ((τ, ℓ), (x, y))) =
    (S.PX τ).bind fun x => ((J.map Prod.fst).bind fun ℓ => (conditionalSnd J ℓ).map (ℓ, ·)).map
      fun ⟨ℓ, y⟩ => ((τ, ℓ), (x, y)) := by
    pmf_swap
  calc _ = (J.map Prod.fst).bind fun ℓ =>
        (S.PX τ).bind fun x => (conditionalSnd J ℓ).map fun y => ((τ, ℓ), (x, y)) := by
        simp only [PMF.bind_map, Function.comp_def, J]
    _ = _ := by
        rw [hswap, bind_conditionalSnd J]
        dsimp only [J]
        pmf_swap

private theorem condY_support {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ)
    {τ : T} {ℓ : L} (hp : (τ, ℓ) ∈ (S.condY leak hδ).μ.support)
    {x : α} (hx : x ∈ ((S.condY leak hδ).PX (τ, ℓ)).support)
    {y : β} (hy : y ∈ ((S.condY leak hδ).PY (τ, ℓ)).support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support ∧ leak τ y = ℓ := by
  have hp' : τ ∈ S.μ.support ∧
      ℓ ∈ (((S.PY τ).map fun b => (leak τ b, b)).map Prod.fst).support := by
    have hnz : (S.condY leak hδ).μ (τ, ℓ) ≠ 0 := hp
    simp only [condY, bind_map_prodMk_apply, mul_ne_zero_iff] at hnz
    exact hnz
  exact ⟨hp'.1, hx, (mem_support_conditionalSnd_map_iff (S.PY τ) (leak τ)
    (by simpa only [map_fst_map_prodMk, PMF.mem_support_iff] using hp'.2) y).mp hy⟩

private theorem condY_fst_mem_support {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ)
    {p : T × L} (hp : p ∈ (S.condY leak hδ).μ.support) : p.1 ∈ S.μ.support := by
  rcases p with ⟨τ, ℓ⟩
  have hnz : (S.condY leak hδ).μ (τ, ℓ) ≠ 0 := hp
  simp only [condY, bind_map_prodMk_apply, mul_ne_zero_iff] at hnz
  exact hnz.1

private theorem condY_minEntropy_Y {α β T L γ : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ k : ℝ} (hδ : 0 < δ) (f : β → γ)
    (hY : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PY τ).map f))
    {p : T × L} (hpG : p ∈ (S.condY leak hδ.le).good)
    (hpS : p ∈ (S.condY leak hδ.le).μ.support) :
    k - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ ≤
      minEntropy (((S.condY leak hδ.le).PY p).map f) := by
  have h1 : p.1 ∈ S.μ.support := condY_fst_mem_support S leak hδ.le hpS
  have hJ_snd : (((S.PY p.1).map fun y => (leak p.1 y, y)).map Prod.snd).map f =
      (S.PY p.1).map f := by
    simp only [PMF.map_comp, Function.comp_def]
  exact minEntropy_map_conditionalSnd_ge_of_apply_ge
    ((S.PY p.1).map fun y => (leak p.1 y, y)) f hδ (hJ_snd.symm ▸ hY p.1 hpG.1 h1) hpG.2

private theorem condY_minEntropy_X {α β T L γ : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ k : ℝ} (hδ : 0 ≤ δ) (f : α → γ)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map f))
    {p : T × L} (hpG : p ∈ (S.condY leak hδ).good)
    (hpS : p ∈ (S.condY leak hδ).μ.support) :
    k ≤ minEntropy (((S.condY leak hδ).PX p).map f) :=
  hX p.1 hpG.1 (condY_fst_mem_support S leak hδ hpS)

/-- Condition the `X`-side on a deterministic leakage `leak : T → α → L`. -/
private noncomputable def condX {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    CondState α β (T × L) :=
  (S.swap.condY leak hδ).swap

private theorem condX_joint {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (S.condX leak hδ).joint = S.joint.map fun ⟨τ, x, y⟩ => ((τ, leak τ x), (x, y)) := by
  rw [condX, swap_joint, condY_joint, swap_joint, PMF.map_comp, PMF.map_comp]
  rfl

private theorem condX_support {α β T L : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ)
    {τ : T} {ℓ : L} (hp : (τ, ℓ) ∈ (S.condX leak hδ).μ.support)
    {x : α} (hx : x ∈ ((S.condX leak hδ).PX (τ, ℓ)).support)
    {y : β} (hy : y ∈ ((S.condX leak hδ).PY (τ, ℓ)).support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support ∧ leak τ x = ℓ := by
  obtain ⟨hτ, hy', hx', hle⟩ := condY_support S.swap leak hδ hp hy hx
  exact ⟨hτ, hx', hy', hle⟩

private theorem condX_minEntropy_X {α β T L γ : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ k : ℝ} (hδ : 0 < δ) (f : α → γ)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map f))
    {p : T × L} (hpG : p ∈ (S.condX leak hδ.le).good)
    (hpS : p ∈ (S.condX leak hδ.le).μ.support) :
    k - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ ≤
      minEntropy (((S.condX leak hδ.le).PX p).map f) :=
  condY_minEntropy_Y S.swap leak hδ f hX hpG hpS

private theorem condX_minEntropy_Y {α β T L γ : Type} [Fintype T] [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ k : ℝ} (hδ : 0 ≤ δ) (f : β → γ)
    (hY : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PY τ).map f))
    {p : T × L} (hpG : p ∈ (S.condX leak hδ).good)
    (hpS : p ∈ (S.condX leak hδ).μ.support) :
    k ≤ minEntropy (((S.condX leak hδ).PY p).map f) :=
  condY_minEntropy_X S.swap leak hδ f hY hpG hpS

private theorem ite_zero_le {P : Prop} {inst : Decidable P} {x : ℝ} (hx : 0 ≤ x) :
    (@ite _ P inst x 0) ≤ x := by
  by_cases h : P
  · simp only [h, ↓reduceIte, le_rfl]
  · simp only [h, ↓reduceIte, hx]

/-- Conditioning the `Y`-side preserves `seedErrX` for any `X`-measurable seed depending only on
the old transcript. -/
private theorem condY_seedErrX_le {α β T L Seed : Type}
    [Fintype T] [Fintype L] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) (seed : T → α → Seed) :
    (S.condY leak hδ).seedErrX (fun p => seed p.1) ≤ S.seedErrX seed := by
  classical
  simp only [seedErrX, seedErrY, swap, condY]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hG : τ ∈ S.good
  · simp only [hG, ↓reduceIte]
    let ν : PMF L := ((S.PY τ).map fun y => (leak τ y, y)).map Prod.fst
    have hbound : ∑ ℓ : L, ((S.μ τ).toReal * (ν ℓ).toReal) *
        dist ((S.PX τ).map (seed τ)) (PMF.uniformOfFintype Seed) =
        (S.μ τ).toReal * dist ((S.PX τ).map (seed τ)) (PMF.uniformOfFintype Seed) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
    rw [← hbound]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul]
    exact ite_zero_le (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      dist_nonneg)
  · simp [hG]

/-- Conditioning the `X`-side preserves `seedErrY` for any `Y`-measurable seed depending only on
the old transcript. -/
private theorem condX_seedErrY_le {α β T L Seed : Type}
    [Fintype T] [Fintype L] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ) (seed : T → β → Seed) :
    (S.condX leak hδ).seedErrY (fun p => seed p.1) ≤ S.seedErrY seed :=
  condY_seedErrX_le S.swap leak hδ seed

open Classical in
/-- **Core good-transcript extraction sum**: applying a strong extractor `ext` on the `X`-side with
a `Y`-measurable seed (and optional `Y`-measurable XOR shift) produces output whose good-transcript
average distance from uniform jointly with `Y` is at most `S.seedErrY seed + ε`. -/
private theorem extractX_good_sum {α β T Seed : Type} {nX m : ℕ}
    [Fintype T] [Fintype β] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (projX : α → BitString nX)
    {ext : BitString nX → Seed → BitString m} {k ε : ℝ} (hε : 0 ≤ ε)
    (hext : IsStrongExtractor ext k ε)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map projX))
    (seed : T → β → Seed) (shift : T → β → BitString m) :
    (∑ τ : T, if τ ∈ S.good then
      (S.μ τ).toReal * dist
        ((S.PY τ).bind fun y => (S.PX τ).map fun x => (y, ext (projX x) (seed τ y) + shift τ y))
        ((S.PY τ).bind fun y => (PMF.uniformOfFintype (BitString m)).map fun u => (y, u))
      else 0) ≤ S.seedErrY seed + ε := by
  classical
  refine (Finset.sum_le_sum (g := fun τ =>
    (if τ ∈ S.good then
      (S.μ τ).toReal * dist ((S.PY τ).map (seed τ)) (PMF.uniformOfFintype Seed) else 0) +
    (S.μ τ).toReal * ε) fun τ _ => ?_).trans_eq ?_
  · by_cases hG : τ ∈ S.good
    · simp only [hG, ↓reduceIte]
      by_cases hS : τ ∈ S.μ.support
      · have hrew : ((S.PY τ).bind fun y => (S.PX τ).map fun x =>
              (y, ext (projX x) (seed τ y) + shift τ y)) =
            (S.PY τ).bind fun y => ((S.PX τ).map projX).map fun z =>
              (y, ext z (seed τ y) + shift τ y) :=
          congrArg ((S.PY τ).bind ·) <| funext fun _ => by
            rw [PMF.map_comp]
            rfl
        rw [hrew]
        linarith [mul_le_mul_of_nonneg_left
          (dist_strongExtractor_nearUniform_seed_add_le hext (hX τ hG hS)
            (S.PY τ) (seed τ) (shift τ))
          (ENNReal.toReal_nonneg (a := S.μ τ))]
      · rw [(S.μ.apply_eq_zero_iff τ).mpr hS, ENNReal.toReal_zero]
        simp
    · simp only [hG, ↓reduceIte, zero_add]
      exact mul_nonneg ENNReal.toReal_nonneg hε
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
    rfl

/-- **Extraction followed by `condY`**: after extracting `ext (projX x) (seed τ y) + shift τ y`
and revealing a `Y`-side leakage `leak` that determines both `seed` and `shift`, the extracted
output is `X`-measurable with `seedErrX ≤ S.seedErrY seed + ε`. -/
private theorem extractX_condY_seedErrX_le {α β T L Seed : Type} {nX m : ℕ}
    [Fintype T] [Finite β] [Fintype L] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (projX : α → BitString nX)
    {ext : BitString nX → Seed → BitString m} {k ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hext : IsStrongExtractor ext k ε)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map projX))
    (leak : T → β → L) (seedOf : T × L → Seed) (shiftOf : T × L → BitString m) :
    (S.condY leak hδ).seedErrX (fun p x => ext (projX x) (seedOf p) + shiftOf p) ≤
      S.seedErrY (fun τ y => seedOf (τ, leak τ y)) + ε := by
  classical
  let _ := Fintype.ofFinite β
  refine le_trans ?_ (extractX_good_sum S projX hε hext hX
    (fun τ y => seedOf (τ, leak τ y)) (fun τ y => shiftOf (τ, leak τ y)))
  simp only [seedErrX, seedErrY, swap, condY]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hG : τ ∈ S.good
  · simp only [hG, ↓reduceIte]
    let ν : PMF L := ((S.PY τ).map fun y => (leak τ y, y)).map Prod.fst
    let fℓ (ℓ : L) := (S.PX τ).map fun x => ext (projX x) (seedOf (τ, ℓ)) + shiftOf (τ, ℓ)
    have hinner :
        ∑ ℓ : L, (ν ℓ).toReal * dist (fℓ ℓ) (PMF.uniformOfFintype (BitString m)) ≤
          dist ((S.PY τ).bind fun y => (S.PX τ).map fun x =>
              (y, ext (projX x) (seedOf (τ, leak τ y)) + shiftOf (τ, leak τ y)))
            ((S.PY τ).bind fun y => (PMF.uniformOfFintype (BitString m)).map fun u => (y, u)) := by
      rw [← dist_bind_pair ν fℓ (fun _ => PMF.uniformOfFintype (BitString m))]
      have hmapL : (ν.bind fun ℓ => (fℓ ℓ).map (ℓ, ·)) =
          ((S.PY τ).bind fun y => (S.PX τ).map fun x =>
            (y, ext (projX x) (seedOf (τ, leak τ y)) + shiftOf (τ, leak τ y))).map
              fun ⟨y, z⟩ => (leak τ y, z) := by
        simp only [ν, fℓ, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      have hmapR : (ν.bind fun ℓ => (PMF.uniformOfFintype (BitString m)).map (ℓ, ·)) =
          ((S.PY τ).bind fun y =>
            (PMF.uniformOfFintype (BitString m)).map fun u => (y, u)).map
              fun ⟨y, z⟩ => (leak τ y, z) := by
        simp only [ν, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [hmapL, hmapR]
      exact dist_map_le _ _ _
    refine (Finset.sum_le_sum (g := fun ℓ => (S.μ τ).toReal * ((ν ℓ).toReal *
      dist (fℓ ℓ) (PMF.uniformOfFintype (BitString m)))) fun ℓ _ => ?_).trans ?_
    · rw [bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc]
      exact ite_zero_le (mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg dist_nonneg))
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
  · simp [hG]

/-- Symmetric `Y`-side extraction followed by `condX`. -/
private theorem extractY_condX_seedErrY_le {α β T L Seed : Type} {nY m : ℕ}
    [Fintype T] [Finite α] [Fintype L] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (projY : β → BitString nY)
    {ext : BitString nY → Seed → BitString m} {k ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hext : IsStrongExtractor ext k ε)
    (hY : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PY τ).map projY))
    (leak : T → α → L) (seedOf : T × L → Seed) (shiftOf : T × L → BitString m) :
    (S.condX leak hδ).seedErrY (fun p y => ext (projY y) (seedOf p) + shiftOf p) ≤
      S.seedErrX (fun τ x => seedOf (τ, leak τ x)) + ε :=
  extractX_condY_seedErrX_le S.swap projY hε hδ hext hY leak seedOf shiftOf

open Classical in
/-- A `μ`-average of terms bounded by `1` is at most the `μ`-mass outside `G` plus the average
restricted to `G`. -/
private theorem sum_mul_le_compl_add {T : Type} [Fintype T] (μ : PMF T) (G : Set T)
    (d : T → ℝ) (hd : ∀ τ, d τ ≤ 1) :
    ∑ τ, (μ τ).toReal * d τ ≤
      (μ.toOuterMeasure Gᶜ).toReal + ∑ τ, if τ ∈ G then (μ τ).toReal * d τ else 0 := by
  rw [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hG : τ ∈ G
  · simp [hG]
  · simpa [hG] using mul_le_of_le_one_right ENNReal.toReal_nonneg (hd τ)

/-- **Final extraction readout**: converts `extractX_good_sum` into a joint statistical distance
bound against an independent uniform string alongside any `(τ, y)`-measurable observation
`obsOut`. -/
private theorem extractX_dist_le {α β T Seed Obs : Type} {nX m : ℕ}
    [Fintype T] [Finite β] [Fintype Seed] [Nonempty Seed] [Fintype Obs]
    (S : CondState α β T) (projX : α → BitString nX)
    {ext : BitString nX → Seed → BitString m} {k ε : ℝ} (hε : 0 ≤ ε)
    (hext : IsStrongExtractor ext k ε)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map projX))
    (seed : T → β → Seed) (shift : T → β → BitString m) (obsOut : T → β → Obs) :
    dist
      (S.joint.map fun ⟨τ, x, y⟩ => (obsOut τ y, ext (projX x) (seed τ y) + shift τ y))
      ((S.joint.map fun ⟨τ, _, y⟩ => obsOut τ y).bind fun o =>
        (PMF.uniformOfFintype (BitString m)).map fun u => (o, u)) ≤
      S.bad + S.seedErrY seed + ε := by
  classical
  let _ := Fintype.ofFinite β
  let P (τ : T) : PMF (β × BitString m) :=
    (S.PY τ).bind fun y => (S.PX τ).map fun x => (y, ext (projX x) (seed τ y) + shift τ y)
  let Q (τ : T) : PMF (β × BitString m) :=
    (S.PY τ).bind fun y => (PMF.uniformOfFintype (BitString m)).map fun u => (y, u)
  let f : T × (β × BitString m) → Obs × BitString m := fun ⟨τ, y, z⟩ => (obsOut τ y, z)
  have hL : (S.joint.map fun ⟨τ, x, y⟩ => (obsOut τ y, ext (projX x) (seed τ y) + shift τ y)) =
      (S.μ.bind fun τ => (P τ).map (τ, ·)).map f := by
    dsimp only [joint, P, f]
    pmf_swap
  have hR : ((S.joint.map fun ⟨τ, _, y⟩ => obsOut τ y).bind fun o =>
        (PMF.uniformOfFintype (BitString m)).map fun u => (o, u)) =
      (S.μ.bind fun τ => (Q τ).map (τ, ·)).map f := by
    dsimp only [joint, Q, f]
    pmf_swap
  rw [hL, hR]
  refine (dist_map_le _ _ f).trans ?_
  rw [dist_bind_pair]
  have hsplit := sum_mul_le_compl_add S.μ S.good (fun τ => dist (P τ) (Q τ))
    fun _ => dist_le_one _ _
  have hgood := extractX_good_sum S projX hε hext hX seed shift
  linarith [S.hbad]

/-- Conditioning the initial state on a `Y`-side leak `leak` yields `seedErrY ≤ η0` whenever
`seed` is `η0`-close to uniform jointly with `leak`. -/
private theorem init_condY_seedErrY_le {α β L Seed : Type} [Fintype L] [Fintype Seed]
    [Nonempty Seed] (PX₀ : PMF α) (PY₀ : PMF β) (leak : β → L) (seed : β → Seed)
    {δ η0 : ℝ} (hδ : 0 ≤ δ)
    (hη0 : dist (PY₀.map fun y => (leak y, seed y))
      ((PY₀.map leak).bind fun s' => (PMF.uniformOfFintype Seed).map (s', ·)) ≤ η0) :
    ((init PX₀ PY₀).condY (fun _ => leak) hδ).seedErrY (fun _ => seed) ≤ η0 := by
  classical
  refine le_trans ?_ hη0
  let J := PY₀.map fun y => (leak y, y)
  have hL : (PY₀.map fun y => (leak y, seed y)) =
      (J.map Prod.fst).bind fun s' => ((conditionalSnd J s').map seed).map (s', ·) := by
    simpa only [J, PMF.map_bind, PMF.map_comp, Function.comp_def] using
      (congrArg (PMF.map fun ⟨s', y⟩ => (s', seed y)) (bind_conditionalSnd J)).symm
  rw [hL, ← map_fst_map_prodMk PY₀ leak, dist_bind_pair]
  simp only [seedErrY, condY, init, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_le_sum fun s' _ => ?_
  simp only [bind_map_prodMk_apply, PMF.pure_apply, ↓reduceIte, one_mul, J]
  exact ite_zero_le (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)

end CondState

/-- Reusable log-cardinality helpers for leakage spaces. -/
private theorem logb_card_fin_bitString (r m : ℕ) :
    Real.logb 2 (Fintype.card (Fin r → BitString m)) = ((r * m : ℕ) : ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm,
    Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]

private theorem logb_card_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    Real.logb 2 (Fintype.card (A × B)) =
      Real.logb 2 (Fintype.card A) + Real.logb 2 (Fintype.card B) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul
    (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]

end CondEngine

/-! ### 3. Alternating extraction (`altExt`) -/

section AltExt

/-- **Alternating extraction (`altExt`)**: given `ext1` and `ext2`, sources `x, y`,
and initial seed `s0`, round `k` outputs `(R_k, S_{k+1})` where `S_0 = s0`, `R_k = ext1 x S_k`,
and `S_{k+1} = ext2 y R_k`. -/
@[expose] def altExt {nX nY d1 d2 : ℕ}
    (ext1 : BitString nX → BitString d1 → BitString d2)
    (ext2 : BitString nY → BitString d2 → BitString d1)
    (x : BitString nX) (y : BitString nY) (s0 : BitString d1) :
    ℕ → BitString d2 × BitString d1
  | 0 =>
      let r0 := ext1 x s0
      (r0, ext2 y r0)
  | k + 1 =>
      let prev := altExt ext1 ext2 x y s0 k
      let r := ext1 x prev.2
      (r, ext2 y r)

/-- The `k`-th `X`-extracted string `R_k` in alternating extraction. -/
@[expose] def altExtR {nX nY d1 d2 : ℕ}
    (ext1 : BitString nX → BitString d1 → BitString d2)
    (ext2 : BitString nY → BitString d2 → BitString d1)
    (x : BitString nX) (y : BitString nY) (s0 : BitString d1) (k : ℕ) : BitString d2 :=
  (altExt ext1 ext2 x y s0 k).1

/-- The `k`-th `Y`-side seed `S_k` in alternating extraction (`S₀ = s0`,
`S_{k+1} = ext2 y R_k`). -/
@[expose] def altExtS {nX nY d1 d2 : ℕ}
    (ext1 : BitString nX → BitString d1 → BitString d2)
    (ext2 : BitString nY → BitString d2 → BitString d1)
    (x : BitString nX) (y : BitString nY) (s0 : BitString d1) : ℕ → BitString d1
  | 0 => s0
  | k + 1 => (altExt ext1 ext2 x y s0 k).2

/-- Unfolding of `altExtR` at round `k` in terms of `altExtS`. -/
theorem altExtR_eq {nX nY d1 d2 : ℕ}
    (ext1 : BitString nX → BitString d1 → BitString d2)
    (ext2 : BitString nY → BitString d2 → BitString d1)
    (x : BitString nX) (y : BitString nY) (s0 : BitString d1) (k : ℕ) :
    altExtR ext1 ext2 x y s0 k = ext1 x (altExtS ext1 ext2 x y s0 k) := by
  cases k <;> rfl

/-- Recurrence `S_{k+1} = ext2 y R_k` for `altExtS`. -/
theorem altExtS_succ {nX nY d1 d2 : ℕ}
    (ext1 : BitString nX → BitString d1 → BitString d2)
    (ext2 : BitString nY → BitString d2 → BitString d1)
    (x : BitString nX) (y : BitString nY) (s0 : BitString d1) (k : ℕ) :
    altExtS ext1 ext2 x y s0 (k + 1) = ext2 y (altExtR ext1 ext2 x y s0 k) := by
  cases k <;> rfl

/-- **Per-round active-source linearity in `X`**: when `ext1` is `𝔽₂`-linear in its source argument,
`altExtR` splits linearly on `x₁ + x₂` at the round's seed `S_k`. In particular, round `k = 0`
satisfies `altExtR (x₁ + x₂) y s0 0 = altExtR x₁ y s0 0 + altExtR x₂ y s0 0`. -/
theorem altExtR_add_source {nX nY d1 d2 : ℕ}
    {ext1 : BitString nX → BitString d1 → BitString d2}
    (ext2 : BitString nY → BitString d2 → BitString d1)
    {k1 ε1 : ℝ} (h1 : IsLinearStrongExtractor ext1 k1 ε1)
    (x₁ x₂ : BitString nX) (y : BitString nY) (s0 : BitString d1) (k : ℕ) :
    altExtR ext1 ext2 (x₁ + x₂) y s0 k =
      ext1 x₁ (altExtS ext1 ext2 (x₁ + x₂) y s0 k) +
      ext1 x₂ (altExtS ext1 ext2 (x₁ + x₂) y s0 k) := by
  rw [altExtR_eq, h1.2]

/-- **Per-round active-source linearity in `Y`**: when `ext2` is `𝔽₂`-linear in its source argument,
`altExtS ... (k + 1)` splits linearly on `y₁ + y₂` at the round's seed `R_k`. -/
theorem altExtS_add_source {nX nY d1 d2 : ℕ}
    (ext1 : BitString nX → BitString d1 → BitString d2)
    {ext2 : BitString nY → BitString d2 → BitString d1}
    {k2 ε2 : ℝ} (h2 : IsLinearStrongExtractor ext2 k2 ε2)
    (x : BitString nX) (y₁ y₂ : BitString nY) (s0 : BitString d1) (k : ℕ) :
    altExtS ext1 ext2 x (y₁ + y₂) s0 (k + 1) =
      ext2 y₁ (altExtR ext1 ext2 x (y₁ + y₂) s0 k) +
      ext2 y₂ (altExtR ext1 ext2 x (y₁ + y₂) s0 k) := by
  rw [altExtS_succ, h2.2]

/-- `altExtS` is the `Nat.rec` iterate of any step `F` that agrees with one full round
`s ↦ ext2 y (ext1 x s)`. -/
private theorem natRec_eq_altExtS {nX nY d1 d2 : ℕ}
    {ext1 : BitString nX → BitString d1 → BitString d2}
    {ext2 : BitString nY → BitString d2 → BitString d1}
    {x : BitString nX} {y : BitString nY} {F : BitString d1 → BitString d1}
    (hF : ∀ s, F s = ext2 y (ext1 x s)) (s0 : BitString d1) (i : ℕ) :
    Nat.rec (motive := fun _ => BitString d1) s0 (fun _ prev => F prev) i =
      altExtS ext1 ext2 x y s0 i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [altExtS_succ, altExtR_eq, ← ih, ← hF]

/-- Min-entropy left on a source of min-entropy `kSrc` after round `k` of the look-ahead engine:
`(k + 1) * r + k` revealed `d`-bit strings, `k` shift leaks of log-size `c`, and `k + 1`
conditioning losses of `log₂ δ⁻¹`. -/
private noncomputable def roundBudget (kSrc : ℝ) (r d k : ℕ) (c δ : ℝ) : ℝ :=
  kSrc - (((k + 1) * r + k) * d : ℕ) - k * c - (k + 1 : ℕ) * Real.logb 2 δ⁻¹

private theorem roundBudget_succ (kSrc : ℝ) (r d k : ℕ) (c δ : ℝ) :
    roundBudget kSrc r d (k + 1) c δ =
      roundBudget kSrc r d k c δ - ((r + 1) * d : ℕ) - c - Real.logb 2 δ⁻¹ := by
  simp only [roundBudget]
  push_cast
  ring

/-- Log-size of one half-round leak: a `d`-bit string, its shift encoding, and `r` look-ahead
`d`-bit strings. -/
private theorem logb_card_leak (r d : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Real.logb 2 (Fintype.card ((BitString d × L) × (Fin r → BitString d))) =
      (((r + 1) * d : ℕ) : ℝ) + Real.logb 2 (Fintype.card L) := by
  rw [logb_card_prod, logb_card_prod, BitString.logb_card, logb_card_fin_bitString]
  push_cast
  ring

private theorem roundBudget_succ_le {kSrc δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (r d k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    roundBudget kSrc r d (k + 1) (Real.logb 2 (Fintype.card L)) δ ≤
      roundBudget kSrc r d k (Real.logb 2 (Fintype.card L)) δ := by
  have hlogδ : 0 ≤ Real.logb 2 δ⁻¹ := Real.logb_nonneg one_lt_two ((one_le_inv₀ hδ).mpr hδ1)
  have hL : 0 ≤ Real.logb 2 (Fintype.card L) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  rw [roundBudget_succ]
  linarith [Nat.cast_nonneg (α := ℝ) ((r + 1) * d)]

private theorem roundBudget_succ_of_leak {kSrc δ x : ℝ} {r d k : ℕ}
    {L : Type} [Fintype L] [Nonempty L]
    (h : roundBudget kSrc r d k (Real.logb 2 (Fintype.card L)) δ -
        Real.logb 2 (Fintype.card ((BitString d × L) × (Fin r → BitString d))) -
        Real.logb 2 δ⁻¹ ≤ x) :
    roundBudget kSrc r d (k + 1) (Real.logb 2 (Fintype.card L)) δ ≤ x := by
  rw [logb_card_leak] at h
  rw [roundBudget_succ]
  linarith

/-- Generic alternating-extraction look-ahead engine parameterized by shift encodings
(`LShiftX = Unit, LShiftY = Unit` yields two-source `altExt`; `LShiftX = BitString d2,
LShiftY = BitString d1` yields sumset `altExt`). -/
private theorem altExt_round_state {α β LShiftX LShiftY : Type} {nX nY d1 d2 r : ℕ}
    [Finite α] [Finite β] [Fintype LShiftX] [Nonempty LShiftX]
    [Fintype LShiftY] [Nonempty LShiftY]
    {ext1 : BitString nX → BitString d1 → BitString d2}
    {ext2 : BitString nY → BitString d2 → BitString d1}
    {k1 k2 ε1 ε2 kX kY η0 δ : ℝ}
    (hε1 : 0 ≤ ε1) (hε2 : 0 ≤ ε2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hext1 : IsStrongExtractor ext1 k1 ε1) (hext2 : IsStrongExtractor ext2 k2 ε2)
    (PX₀ : PMF α) (PY₀ : PMF β)
    (projX : α → BitString nX) (projY : β → BitString nY)
    (shXEnc : β → BitString d1 → LShiftX) (shXDec : LShiftX → BitString d2)
    (shYEnc : α → BitString d2 → LShiftY) (shYDec : LShiftY → BitString d1)
    (tR : Fin r → α → BitString d1 → BitString d2)
    (tS : Fin r → β → BitString d2 → BitString d1)
    (s0 : β → BitString d1) (s0' : Fin r → β → BitString d1)
    (hPX₀ : kX ≤ minEntropy (PX₀.map projX))
    (hPY₀ : kY ≤ minEntropy (PY₀.map projY))
    (hη0 : dist (PY₀.map fun y => ((fun j => s0' j y), s0 y))
      ((PY₀.map fun y => fun j => s0' j y).bind fun s' =>
        (PMF.uniformOfFintype (BitString d1)).map (s', ·)) ≤ η0)
    (k : ℕ)
    (hX_ent : k1 ≤ roundBudget kX r d2 k (Real.logb 2 (Fintype.card LShiftY)) δ)
    (hY_ent : k2 ≤ roundBudget kY r d1 k (Real.logb 2 (Fintype.card LShiftX)) δ) :
    let fR (x : α) (y : β) (s : BitString d1) : BitString d2 :=
      ext1 (projX x) s + shXDec (shXEnc y s)
    let fS (x : α) (y : β) (q : BitString d2) : BitString d1 :=
      ext2 (projY y) q + shYDec (shYEnc x q)
    let recS (x : α) (y : β) : ℕ → BitString d1 := fun i =>
      Nat.rec (s0 y) (fun _ prev => fS x y (fR x y prev)) i
    let recR (x : α) (y : β) (i : ℕ) : BitString d2 := fR x y (recS x y i)
    let recS' (j : Fin r) (x : α) (y : β) : ℕ → BitString d1 := fun i =>
      Nat.rec (s0' j y) (fun _ prev => tS j y (tR j x prev)) i
    let recR' (j : Fin r) (x : α) (y : β) (i : ℕ) : BitString d2 := tR j x (recS' j x y i)
    ∃ (T : Type) (_ : Fintype T) (S : CondState α β T) (obs : α → β → T)
      (curS : T → β → BitString d1)
      (histR : T → Fin k → BitString d2)
      (histR' : T → Fin (k + 1) → Fin r → BitString d2),
      S.joint = CondState.realJoint PX₀ PY₀ obs ∧
      S.bad ≤ (2 * k + 2 : ℕ) * δ ∧
      S.seedErrY curS ≤ η0 + k * (ε1 + ε2) ∧
      (∀ τ ∈ S.good, τ ∈ S.μ.support →
        roundBudget kX r d2 k (Real.logb 2 (Fintype.card LShiftY)) δ ≤
          minEntropy ((S.PX τ).map projX)) ∧
      (∀ τ ∈ S.good, τ ∈ S.μ.support →
        roundBudget kY r d1 k (Real.logb 2 (Fintype.card LShiftX)) δ ≤
          minEntropy ((S.PY τ).map projY)) ∧
      (∀ τ ∈ S.μ.support, ∀ x ∈ (S.PX τ).support, ∀ y ∈ (S.PY τ).support,
        obs x y = τ ∧
        curS τ y = recS x y k ∧
        (∀ i : Fin k, histR τ i = recR x y i.val) ∧
        (∀ i : Fin (k + 1), ∀ j : Fin r, histR' τ i j = recR' j x y i.val)) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  intro fR fS recS recR recS' recR'
  induction k with
  | zero =>
    let S0 := CondState.init PX₀ PY₀
    let leakY0 : Unit → β → (Fin r → BitString d1) := fun _ y j => s0' j y
    let S1 := S0.condY leakY0 hδ.le
    let leakX0 : (Unit × (Fin r → BitString d1)) → α → (Fin r → BitString d2) :=
      fun ⟨_, s'⟩ x j => tR j x (s' j)
    let S2 := S1.condX leakX0 hδ.le
    refine ⟨_, inferInstance, S2, fun x y => (((), fun j => s0' j y), fun j => tR j x (s0' j y)),
      fun _ y => s0 y, fun _ i => Fin.elim0 i, fun ⟨_, r'⟩ _ j => r' j, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [CondState.condX_joint, CondState.condY_joint, CondState.init_joint]
      simp only [CondState.realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, leakY0, leakX0]
    · simp only [S2, S1, S0, CondState.condX, CondState.condY, CondState.swap, CondState.init]
      cast_linarith
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (CondState.condX_seedErrY_le S1 leakX0 hδ.le (fun _ y => s0 y)).trans
          (CondState.init_condY_seedErrY_le PX₀ PY₀ (fun y j => s0' j y) s0 hδ.le hη0)
    · intro _ hpG hpS
      simpa only [roundBudget, logb_card_fin_bitString, zero_add, one_mul, add_zero, Nat.cast_zero,
        zero_mul, sub_zero, Nat.cast_one] using
        CondState.condX_minEntropy_X S1 leakX0 hδ projX (fun _ _ _ => hPX₀) hpG hpS
    · intro _ hpG hpS
      simpa only [roundBudget, logb_card_fin_bitString, zero_add, one_mul, add_zero, Nat.cast_zero,
        zero_mul, sub_zero, Nat.cast_one] using
        CondState.condX_minEntropy_Y S1 leakX0 hδ.le projY
          (fun _ hG hS => CondState.condY_minEntropy_Y S0 leakY0 hδ projY
            (fun _ _ _ => hPY₀) hG hS) hpG hpS
    · rintro ⟨⟨⟨⟩, _⟩, _⟩ hp x hx y hy
      obtain ⟨h1, hx1, hy1, rfl⟩ := CondState.condX_support S1 leakX0 hδ.le hp hx hy
      obtain ⟨-, -, -, rfl⟩ := CondState.condY_support S0 leakY0 hδ.le h1 hx1 hy1
      refine ⟨rfl, rfl, fun i => Fin.elim0 i, fun i j => ?_⟩
      rw [Fin.val_eq_zero i]
      rfl
  | succ k ih =>
    have hX_prev := hX_ent.trans (roundBudget_succ_le hδ hδ1 r d2 k LShiftY)
    have hY_prev := hY_ent.trans (roundBudget_succ_le hδ hδ1 r d1 k LShiftX)
    obtain ⟨T, hFT, S, obs, hrest⟩ := ih hX_prev hY_prev
    obtain ⟨curS, histR, histR', hJ, hrest⟩ := hrest
    obtain ⟨hbad, herr, hminX, hminY, hsupp⟩ := hrest
    let LY := (BitString d1 × LShiftX) × (Fin r → BitString d1)
    let leakY : T → β → LY := fun τ y =>
      ((curS τ y, shXEnc y (curS τ y)), fun j => tS j y (histR' τ (Fin.last k) j))
    let S1 := S.condY leakY hδ.le
    let curR : T × LY → α → BitString d2 := fun ⟨_, ⟨⟨s, sh⟩, _⟩⟩ x => ext1 (projX x) s + shXDec sh
    have hS1_err : S1.seedErrX curR ≤ S.seedErrY curS + ε1 :=
      CondState.extractX_condY_seedErrX_le S projX hε1 hδ.le hext1
        (fun τ hG hS => hX_prev.trans (hminX τ hG hS)) leakY
        (fun ⟨_, ⟨⟨s, _⟩, _⟩⟩ => s) (fun ⟨_, ⟨⟨_, sh⟩, _⟩⟩ => shXDec sh)
    have hS1_minY (τ1 : T × LY) (hG : τ1 ∈ S1.good) (hS : τ1 ∈ S1.μ.support) :=
      roundBudget_succ_of_leak (CondState.condY_minEntropy_Y S leakY hδ projY hminY hG hS)
    let LX := (BitString d2 × LShiftY) × (Fin r → BitString d2)
    let leakX : T × LY → α → LX := fun ⟨τ, ⟨⟨s, sh⟩, s'⟩⟩ x =>
      let q := curR (τ, ((s, sh), s')) x
      ((q, shYEnc x q), fun j => tR j x (s' j))
    let S2 := S1.condX leakX hδ.le
    let curS_next : (T × LY) × LX → β → BitString d1 :=
      fun ⟨_, ⟨⟨q, sh⟩, _⟩⟩ y => ext2 (projY y) q + shYDec sh
    have hS2_err : S2.seedErrY curS_next ≤ S1.seedErrX curR + ε2 :=
      CondState.extractY_condX_seedErrY_le S1 projY hε2 hδ.le hext2
        (fun τ1 hG hS => hY_ent.trans (hS1_minY τ1 hG hS)) leakX
        (fun ⟨_, ⟨⟨q, _⟩, _⟩⟩ => q) (fun ⟨_, ⟨⟨_, sh⟩, _⟩⟩ => shYDec sh)
    refine ⟨_, inferInstance, S2, fun x y => ((obs x y, leakY (obs x y) y),
        leakX (obs x y, leakY (obs x y) y) x),
      curS_next, fun ⟨⟨τ, _⟩, ⟨⟨q, _⟩, _⟩⟩ i => Fin.lastCases q (histR τ) i,
      fun ⟨⟨τ, _⟩, ⟨_, r'⟩⟩ i j => Fin.lastCases (r' j) (fun m => histR' τ m j) i,
      ?_, ?_, ?_, ?_,
      fun _ hG hS => CondState.condX_minEntropy_Y S1 leakX hδ.le projY hS1_minY hG hS, ?_⟩
    · rw [CondState.condX_joint, CondState.condY_joint, hJ]
      simp only [CondState.realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    · dsimp only [S2, S1, CondState.condX, CondState.condY, CondState.swap]
      cast_linarith
    · cast_linarith
    · exact fun _ hG hS => roundBudget_succ_of_leak <|
        CondState.condX_minEntropy_X S1 leakX hδ projX
          (fun _ hG1 hS1 => CondState.condY_minEntropy_X S leakY hδ.le projX hminX hG1 hS1) hG hS
    · rintro ⟨⟨τ, _⟩, _⟩ hp x hx y hy
      obtain ⟨h1, hx1, hy1, rfl⟩ := CondState.condX_support S1 leakX hδ.le hp hx hy
      obtain ⟨h0, hx0, hy0, rfl⟩ := CondState.condY_support S leakY hδ.le h1 hx1 hy1
      obtain ⟨rfl, hcurS, hhistR, hhistR'⟩ := hsupp τ h0 x hx0 y hy0
      refine ⟨rfl, ?_, fun i => ?_, fun i j => ?_⟩
      · simp only [curS_next, leakX, curR, leakY, hcurS]
        rfl
      · refine Fin.lastCases ?_ (fun m => ?_) i <;>
          simp only [leakX, curR, leakY, Fin.lastCases_last, Fin.lastCases_castSucc,
            hcurS, hhistR, Fin.val_last, Fin.val_castSucc, recR, fR]
      · refine Fin.lastCases ?_ (fun m => ?_) i <;>
          simp only [leakX, leakY, Fin.lastCases_last, Fin.lastCases_castSucc,
            hhistR', Fin.val_last, Fin.val_castSucc, recR', recS']

/-- **Two-source alternating-extraction look-ahead theorem**:
for independent `PX` (with `(X, X')` where `X` has min-entropy `≥ kX`) and `PY` (with `(Y, Y',
S₀, S'₀)` where `Y` has min-entropy `≥ kY` and `S₀` is `η₀`-close to uniform jointly with `S'₀`),
the `k`-th output `R_k = altExtR ext1 ext2 X Y S₀ k` is within
`η₀ + (k + 1) * ε₁ + k * ε₂ + (2 * k + 2) * δ` of an independent uniform string jointly with
`((Y, Y', S₀, S'₀), (R_0, …, R_{k-1}), (R'_0, …, R'_k))` (which deterministically fixes
`(S_0, …, S_k)` and `(S'_0, …, S'_k)` as well). -/
theorem dist_altExt_lookAhead_le {nX nY d1 d2 r : ℕ}
    {ext1 : BitString nX → BitString d1 → BitString d2}
    {ext2 : BitString nY → BitString d2 → BitString d1}
    {k1 k2 ε1 ε2 kX kY η0 δ : ℝ}
    (hε1 : 0 ≤ ε1) (hε2 : 0 ≤ ε2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hext1 : IsStrongExtractor ext1 k1 ε1) (hext2 : IsStrongExtractor ext2 k2 ε2)
    (PX : PMF (BitString nX × (Fin r → BitString nX)))
    (PY : PMF ((BitString nY × (Fin r → BitString nY)) × (BitString d1 × (Fin r → BitString d1))))
    (hPX : kX ≤ minEntropy (PX.map Prod.fst))
    (hPY : kY ≤ minEntropy (PY.map fun ⟨⟨y, _⟩, _⟩ => y))
    (hη0 : dist (PY.map fun ⟨_, ⟨s0, s0'⟩⟩ => (s0', s0))
      ((PY.map fun ⟨_, ⟨_, s0'⟩⟩ => s0').bind fun s' =>
        (PMF.uniformOfFintype (BitString d1)).map (s', ·)) ≤ η0)
    (k : ℕ)
    (hX_ent : k1 ≤ kX - (((k + 1) * r + k) * d2 : ℕ) - (k + 1 : ℕ) * Real.logb 2 δ⁻¹)
    (hY_ent : k2 ≤ kY - (((k + 1) * r + k) * d1 : ℕ) - (k + 1 : ℕ) * Real.logb 2 δ⁻¹) :
    let view
        (px : BitString nX × (Fin r → BitString nX))
        (py : (BitString nY × (Fin r → BitString nY)) × (BitString d1 × (Fin r → BitString d1))) :=
      let (x, x') := px
      let ((y, y'), (s0, s0')) := py
      (py, (fun i : Fin k => altExtR ext1 ext2 x y s0 i.val,
            fun i : Fin (k + 1) => fun j : Fin r =>
              altExtR ext1 ext2 (x' j) (y' j) (s0' j) i.val))
    dist
      (PX.bind fun px =>
        let (x, _) := px
        PY.map fun py =>
          let ((y, _), (s0, _)) := py
          (view px py, altExtR ext1 ext2 x y s0 k))
      ((PX.bind fun px => PY.map fun py => view px py).bind fun v =>
        (PMF.uniformOfFintype (BitString d2)).map fun u => (v, u)) ≤
      η0 + (k + 1 : ℕ) * ε1 + k * ε2 + (2 * k + 2 : ℕ) * δ := by
  classical
  intro view
  have hX_ent' : k1 ≤ roundBudget kX r d2 k (Real.logb 2 (Fintype.card Unit)) δ := by
    simpa [roundBudget] using hX_ent
  obtain ⟨T, hFT, S, obs, hrest⟩ :=
    altExt_round_state (LShiftX := Unit) (LShiftY := Unit)
      hε1 hε2 hδ hδ1 hext1 hext2 PX PY Prod.fst (fun ⟨⟨y, _⟩, _⟩ => y)
      (fun _ _ => ()) (fun _ => 0) (fun _ _ => ()) (fun _ => 0)
      (fun j ⟨_, x'⟩ s => ext1 (x' j) s) (fun j ⟨⟨_, y'⟩, _⟩ q => ext2 (y' j) q)
      (fun ⟨_, ⟨s0, _⟩⟩ => s0) (fun j ⟨_, ⟨_, s0'⟩⟩ => s0' j)
      hPX hPY hη0 k hX_ent' (by simpa [roundBudget] using hY_ent)
  obtain ⟨curS, histR, histR', hJ, hrest⟩ := hrest
  obtain ⟨hbad, herr, hminX, -, hsupp⟩ := hrest
  have hrecS_eq (x : BitString nX) (y : BitString nY) :=
    natRec_eq_altExtS (ext1 := ext1) (ext2 := ext2) (x := x) (y := y)
      (F := fun s => ext2 y (ext1 x s + 0) + 0) fun _ => by simp only [add_zero]
  have hrecS'_eq (x : BitString nX) (y : BitString nY) :=
    natRec_eq_altExtS (ext1 := ext1) (ext2 := ext2) (x := x) (y := y) (F := _) fun _ => rfl
  have hstep := CondState.extractX_dist_le S Prod.fst hε1 hext1
    (fun τ hG hS => hX_ent'.trans (hminX τ hG hS))
    curS (fun _ _ => 0) (fun τ y => (y, (histR τ, histR' τ)))
  have hL :
      (S.joint.map fun ⟨τ, x, y⟩ => ((y, (histR τ, histR' τ)), ext1 x.1 (curS τ y) + 0)) =
      PX.bind fun px => PY.map fun py => (view px py, altExtR ext1 ext2 px.1 py.1.1 py.2.1 k) := by
    trans S.joint.map fun ⟨_, px, py⟩ => (view px py, altExtR ext1 ext2 px.1 py.1.1 py.2.1 k)
    · simp only [PMF.map]
      refine PMF.bind_congr_on_support S.joint _ _ fun ⟨τ, px, py⟩ hmem => ?_
      rcases px with ⟨x1, x2⟩
      rcases py with ⟨⟨y1, y2⟩, ⟨s0, s0'⟩⟩
      have hmem' := CondState.support_of_mem_joint S hmem
      obtain ⟨-, hcurS, hhistR, hhistR'⟩ :=
        hsupp τ hmem'.1 (x1, x2) hmem'.2.1 ((y1, y2), (s0, s0')) hmem'.2.2
      refine congrArg PMF.pure (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_)
        (funext fun i => funext fun j => ?_))) ?_)
      · dsimp only [view]
        rw [hhistR i]
        dsimp only
        rw [add_zero, hrecS_eq, altExtR_eq]
      · dsimp only [view]
        rw [hhistR' i j]
        dsimp only
        rw [hrecS'_eq, altExtR_eq]
      · dsimp only
        rw [hcurS]
        dsimp only
        rw [add_zero, hrecS_eq, altExtR_eq]
    · rw [hJ]
      simp only [CondState.realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hR : (S.joint.map fun ⟨τ, _, y⟩ => (y, (histR τ, histR' τ))) =
      PX.bind fun px => PY.map fun py => view px py := by
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) hL
  rw [hL, hR] at hstep
  refine hstep.trans ?_
  cast_linarith

/-- **Sumset alternating-extraction look-ahead theorem**:
when `ext1` and `ext2` are `𝔽₂`-linear strong extractors (`IsLinearStrongExtractor`), running
`altExt ext1 ext2 (a + b) (a + b) s0` on a sumset `A + B` (where `A` is independent of `(B, s0)`)
preserves look-ahead uniformity: `R_k` is within `η₀ + (k + 1) * ε₁ + k * ε₂ + (2 * k + 2) * δ`
of uniform jointly with `(B, s0, R_0..R_{k-1})`. -/
theorem dist_altExt_sumset_lookAhead_le {n d1 d2 : ℕ}
    {ext1 : BitString n → BitString d1 → BitString d2}
    {ext2 : BitString n → BitString d2 → BitString d1}
    {k1 k2 ε1 ε2 kA kB η0 δ : ℝ}
    (hε1 : 0 ≤ ε1) (hε2 : 0 ≤ ε2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hext1 : IsLinearStrongExtractor ext1 k1 ε1) (hext2 : IsLinearStrongExtractor ext2 k2 ε2)
    (A : PMF (BitString n)) (JB : PMF (BitString n × BitString d1))
    (hA : kA ≤ minEntropy A) (hB : kB ≤ minEntropy (JB.map Prod.fst))
    (hη0 : dist (JB.map Prod.snd) (PMF.uniformOfFintype (BitString d1)) ≤ η0)
    (k : ℕ)
    (hA_ent : k1 ≤ kA - (k * d2 : ℕ) - (k * d1 : ℕ) - (k + 1 : ℕ) * Real.logb 2 δ⁻¹)
    (hB_ent : k2 ≤ kB - (k * d1 : ℕ) - (k * d2 : ℕ) - (k + 1 : ℕ) * Real.logb 2 δ⁻¹) :
    let view (a : BitString n) (bs : BitString n × BitString d1) :=
      (bs, fun i : Fin k => altExtR ext1 ext2 (a + bs.1) (a + bs.1) bs.2 i.val)
    dist
      (A.bind fun a => JB.map fun bs =>
        (view a bs, altExtR ext1 ext2 (a + bs.1) (a + bs.1) bs.2 k))
      ((A.bind fun a => JB.map fun bs => view a bs).bind fun v =>
        (PMF.uniformOfFintype (BitString d2)).map fun u => (v, u)) ≤
      η0 + (k + 1 : ℕ) * ε1 + k * ε2 + (2 * k + 2 : ℕ) * δ := by
  classical
  intro view
  have hη0' : dist (JB.map fun bs => ((fun j => Fin.elim0 j), bs.2))
      ((JB.map fun _ => (fun j => (Fin.elim0 : Fin 0 → BitString d1) j)).bind fun s' =>
        (PMF.uniformOfFintype (BitString d1)).map (s', ·)) ≤ η0 := by
    let e : BitString d1 ≃ (Fin 0 → BitString d1) × BitString d1 :=
      { toFun := fun s => (Fin.elim0, s)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => Fin.elim0 j) rfl }
    have hR : ((JB.map fun _ => (fun j => (Fin.elim0 : Fin 0 → BitString d1) j)).bind fun s' =>
          (PMF.uniformOfFintype (BitString d1)).map (s', ·)) =
        (PMF.uniformOfFintype (BitString d1)).map e := by
      rw [show (fun _ : BitString n × BitString d1 => fun j => (Fin.elim0 : Fin 0 → BitString d1) j)
        = Function.const _ Fin.elim0 from rfl, PMF.map_const, PMF.pure_bind]
      rfl
    rw [show (JB.map fun bs => ((fun j => Fin.elim0 j), bs.2)) = (JB.map Prod.snd).map e from
      (PMF.map_comp ..).symm, hR]
    exact (dist_map_le _ _ e).trans hη0
  have hA' : k1 ≤ roundBudget kA 0 d2 k (Real.logb 2 (Fintype.card (BitString d1))) δ := by
    rw [roundBudget, BitString.logb_card]
    cast_linarith
  have hB' : k2 ≤ roundBudget kB 0 d1 k (Real.logb 2 (Fintype.card (BitString d2))) δ := by
    rw [roundBudget, BitString.logb_card]
    cast_linarith
  obtain ⟨T, hFT, S, obs, hrest⟩ :=
    altExt_round_state (LShiftX := BitString d2) (LShiftY := BitString d1) (r := 0)
      hε1 hε2 hδ hδ1 hext1.1 hext2.1 A JB id Prod.fst
      (fun bs s => ext1 bs.1 s) id (fun a q => ext2 a q) id
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) Prod.snd (fun j _ => Fin.elim0 j)
      (by rwa [PMF.map_id]) hB hη0' k hA' hB'
  obtain ⟨curS, histR, _, hJ, hrest⟩ := hrest
  obtain ⟨hbad, herr, hminX, _, hsupp⟩ := hrest
  have hrecS_eq (a b : BitString n) :=
    natRec_eq_altExtS (ext1 := ext1) (ext2 := ext2) (x := a + b) (y := a + b)
      (F := fun s => ext2 b (ext1 a s + ext1 b s) + ext2 a (ext1 a s + ext1 b s))
      fun _ => by rw [hext1.2, hext2.2, add_comm (ext2 b _)]
  have hstep := CondState.extractX_dist_le S id hε1 hext1.1
    (fun τ hG hS => hA'.trans (hminX τ hG hS))
    curS (fun τ bs => ext1 bs.1 (curS τ bs)) (fun τ bs => (bs, histR τ))
  dsimp only [id] at hstep
  have hL :
      (S.joint.map fun ⟨τ, a, bs⟩ => ((bs, histR τ), ext1 a (curS τ bs) + ext1 bs.1 (curS τ bs))) =
      A.bind fun a => JB.map fun bs =>
        (view a bs, altExtR ext1 ext2 (a + bs.1) (a + bs.1) bs.2 k) := by
    trans S.joint.map fun ⟨_, a, bs⟩ =>
        (view a bs, altExtR ext1 ext2 (a + bs.1) (a + bs.1) bs.2 k)
    · simp only [PMF.map]
      refine PMF.bind_congr_on_support S.joint _ _ fun ⟨τ, a, bs⟩ hmem => ?_
      have hmem' := CondState.support_of_mem_joint S hmem
      obtain ⟨-, hcurS, hhistR, -⟩ := hsupp τ hmem'.1 a hmem'.2.1 bs hmem'.2.2
      refine congrArg PMF.pure (Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_)
      · dsimp only [view]
        rw [hhistR i]
        dsimp only [id]
        rw [hrecS_eq, ← hext1.2, altExtR_eq]
      · dsimp only
        rw [hcurS]
        dsimp only [id]
        rw [hrecS_eq, ← hext1.2, altExtR_eq]
    · rw [hJ]
      simp only [CondState.realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hR : (S.joint.map fun ⟨τ, _, bs⟩ => (bs, histR τ)) =
      A.bind fun a => JB.map fun bs => view a bs := by
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) hL
  rw [hL, hR] at hstep
  refine hstep.trans ?_
  cast_linarith

end AltExt

/-! ### 4. Polynomial `𝔽₂`-linear weak-seed correlation breaker (`vanderCB`) -/

section VanderCB

/-- **Polynomial (`BinaryField ℓ`) evaluation correlation breaker**:
partitions `b : BitString ((t + 1) * ℓ)` into `t + 1` coefficients over `BinaryField ℓ`, evaluates
the resulting degree-`≤ t` polynomial at `α : BitString ℓ` (viewed in `BinaryField ℓ`), and takes
the inner product with `y : BitString ℓ`. -/
noncomputable def vanderCB (t ℓ : ℕ) (hℓ : ℓ ≠ 0)
    (b : BitString ((t + 1) * ℓ)) (y : BitString ℓ) (α : BitString ℓ) : Bool :=
  let a := (BinaryField.equivBits hℓ).symm α
  let val : BinaryField ℓ :=
    ∑ i : Fin (t + 1), (BinaryField.equivBits hℓ).symm (BitString.block b i) * a ^ i.val
  BinaryField.equivBits hℓ val ⬝ᵥ y

/-- **Unconditional polynomial `IsLinearWeakSeedCB` over `2 ^ ℓ` advice strings**:
for `ℓ ≠ 0`, `t + 1 ≤ 2 ^ ℓ`, and `δ > 0`, `vanderCB t ℓ hℓ` is an `𝔽₂`-linear weak-seed
`t`-correlation breaker over `Advice = BitString ℓ` using only `(t + 1) * ℓ` source bits (compared
to `2 ^ ℓ * ℓ` bits for `blockDotCB`). -/
theorem isLinearWeakSeedCB_vander {t ℓ : ℕ} (hℓ : ℓ ≠ 0) (ht : t + 1 ≤ 2 ^ ℓ)
    {kSrc kSeed δ : ℝ} (hδ : 0 < δ) :
    IsLinearWeakSeedCB (vanderCB t ℓ hℓ) kSrc kSeed t
      (δ + 2 ^ (((((t + 1) * ℓ : ℕ) : ℝ) - kSrc - kSeed + Real.logb 2 δ⁻¹) / 2) / 2) := by
  classical
  let evalB (b : BitString ((t + 1) * ℓ)) (a : BinaryField ℓ) : BinaryField ℓ :=
    ∑ i : Fin (t + 1), (BinaryField.equivBits hℓ).symm (BitString.block b i) * a ^ i.val
  refine ⟨fun y α b₁ b₂ => by
    simp only [vanderCB, ← add_dotProduct, ← map_add, ← Finset.sum_add_distrib, ← add_mul]
    rfl, fun {r} hr α α' hα' B J hB hJ => ?_⟩
  let a₀ : BinaryField ℓ := (BinaryField.equivBits hℓ).symm α
  let a' : Fin r → BinaryField ℓ := fun j => (BinaryField.equivBits hℓ).symm (α' j)
  let S₀ : Finset (BinaryField ℓ) := Finset.univ.image a'
  let U : Finset (BinaryField ℓ) := Finset.univ.erase a₀
  have hS₀_sub : S₀ ⊆ U := fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hα' j ((BinaryField.equivBits hℓ).symm.injective h),
      Finset.mem_univ _⟩
  have hS₀_card : S₀.card ≤ t := by finset_card
  have hdiff_card : t - S₀.card ≤ (U \ S₀).card := by finset_card [BinaryField.card hℓ]
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hdiff_card
  let pts : Finset (BinaryField ℓ) := S₀ ∪ extra
  have hpts_card : pts.card = t := by finset_card
  have ha₀_notMem : a₀ ∉ pts := by finset_card
  have ha'_mem (j : Fin r) : a' j ∈ pts :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a' (Finset.mem_univ j))
  let Leak := pts → BinaryField ℓ
  let leak : BitString ((t + 1) * ℓ) → Leak := fun b p => evalB b p.val
  let JB : PMF (Leak × BitString ((t + 1) * ℓ)) := B.map fun b => (leak b, b)
  let μ : PMF Leak := JB.map Prod.fst
  have hlog_leak : Real.logb 2 (Fintype.card Leak) = (t * ℓ : ℕ) := by
    simp only [Leak, Fintype.card_fun, Fintype.card_coe, BinaryField.card hℓ, hpts_card,
      ← pow_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  let P (rest : Leak) : PMF (Bool × (Fin r → Bool)) :=
    (conditionalSnd JB rest).bind fun b =>
      J.map fun ⟨y, y'⟩ => (vanderCB t ℓ hℓ b y α, fun j => vanderCB t ℓ hℓ b (y' j) (α' j))
  let Q (rest : Leak) : PMF (Bool × (Fin r → Bool)) :=
    (PMF.uniformOfFintype Bool).bind fun u =>
      (conditionalSnd JB rest).bind fun b =>
        J.map fun ⟨_, y'⟩ => (u, fun j => vanderCB t ℓ hℓ b (y' j) (α' j))
  have hLHS : (B.bind fun b => J.map fun yy =>
        (vanderCB t ℓ hℓ b yy.1 α, fun j => vanderCB t ℓ hℓ b (yy.2 j) (α' j))) = μ.bind P := by
    conv_lhs => rw [← bind_conditionalSnd_of_map B leak]
    simp only [P, μ, JB, PMF.bind_bind]
  have hRHS : ((PMF.uniformOfFintype Bool).bind fun u =>
        B.bind fun b => J.map fun yy => (u, fun j => vanderCB t ℓ hℓ b (yy.2 j) (α' j))) =
      μ.bind Q := by
    conv_lhs => rw [← bind_conditionalSnd_of_map B leak]
    dsimp only [Q, μ, JB]
    pmf_swap
  rw [hLHS, hRHS]
  let G : Set Leak := {rest | δ / Fintype.card Leak ≤ (μ rest).toReal}
  have hGc : Gᶜ = {rest | (μ rest).toReal < δ / Fintype.card Leak} :=
    Set.ext fun _ => by simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  refine dist_bind_le_of_compl_le μ P Q G (by positivity)
    (hGc ▸ toOuterMeasure_badLeak_le μ hδ.le) fun rest hrest hsupp => ?_
  have hfix : ∀ b ∈ (conditionalSnd JB rest).support, leak b = rest := fun b hb =>
    eq_of_mem_support_conditionalSnd_map B leak (by rwa [← map_fst_map_prodMk]) hb
  have hinj : Set.InjOn (fun b => BinaryField.equivBits hℓ (evalB b a₀))
      (conditionalSnd JB rest).support := fun b₁ hb₁ b₂ hb₂ heq => by
    let poly (b : BitString ((t + 1) * ℓ)) : Polynomial.degreeLT (BinaryField ℓ) (t + 1) :=
      (Polynomial.degreeLTEquiv _ (t + 1)).symm fun i =>
        (BinaryField.equivBits hℓ).symm (BitString.block b i)
    have heval (b) (x) : (poly b : Polynomial (BinaryField ℓ)).eval x = evalB b x := by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv (poly b).property, Subtype.coe_eta,
        LinearEquiv.apply_symm_apply]
    have hP : (poly b₁ : Polynomial (BinaryField ℓ)) - poly b₂ = 0 := by
      by_contra h0
      refine h0 <| Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert a₀ pts)
        (fun x hx => ?_) ?_
      · rw [Polynomial.eval_sub, heval, heval, sub_eq_zero]
        rcases Finset.mem_insert.mp hx with rfl | hpx
        · exact (BinaryField.equivBits hℓ).injective heq
        · exact (congrFun (hfix b₁ hb₁) ⟨x, hpx⟩).trans (congrFun (hfix b₂ hb₂) ⟨x, hpx⟩).symm
      · rw [Finset.card_insert_of_notMem ha₀_notMem, hpts_card]
        exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ (poly b₁).property (poly b₂).property))
    exact BitString.blocksEquiv.injective <| funext fun i =>
      (BinaryField.equivBits hℓ).symm.injective <| congrFun
        ((Polynomial.degreeLTEquiv _ (t + 1)).symm.injective (Subtype.ext (sub_eq_zero.mp hP))) i
  have hkα : kSrc - (t * ℓ : ℕ) - Real.logb 2 δ⁻¹ ≤
      minEntropy ((conditionalSnd JB rest).map fun b => BinaryField.equivBits hℓ (evalB b a₀)) := by
    refine le_minEntropy_map_of_injOn _ hinj ?_
    simpa only [PMF.map_id, hlog_leak] using minEntropy_map_conditionalSnd_ge_of_apply_ge JB id
      (k := kSrc) hδ
      (by simpa only [JB, PMF.map_comp, Function.comp_def, PMF.map_id] using hB) hrest
  let tamper (j : Fin r) : BitString ℓ := BinaryField.equivBits hℓ (rest ⟨a' j, ha'_mem j⟩)
  have hcongr (f : BitString ((t + 1) * ℓ) → BitString ℓ → Bool) :
      ((conditionalSnd JB rest).bind fun b =>
        J.map fun ⟨y, y'⟩ => (f b y, fun j => vanderCB t ℓ hℓ b (y' j) (α' j))) =
      (conditionalSnd JB rest).bind fun b =>
        J.map fun ⟨y, y'⟩ => (f b y, fun j => tamper j ⬝ᵥ y' j) :=
    PMF.bind_congr_on_support _ _ _ fun _ hb => congrArg (J.map ·) <| funext fun ⟨_, y'⟩ =>
      Prod.ext rfl <| funext fun j => by
        simpa only [vanderCB, evalB, tamper, leak, a'] using
          congrArg (BinaryField.equivBits hℓ · ⬝ᵥ y' j) (congrFun (hfix _ hb) ⟨a' j, ha'_mem j⟩)
  dsimp only [P, Q]
  rw [hcongr (fun b y => vanderCB t ℓ hℓ b y α),
    congrArg ((PMF.uniformOfFintype Bool).bind ·) (funext fun u => hcongr (fun _ _ => u))]
  refine (dist_dotProduct_fiber_le _ J _ tamper hkα hJ).trans_eq ?_
  congr 2
  push_cast
  ring

end VanderCB

end Cslib.AffineDisperser.Li
