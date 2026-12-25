/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.MPC.ICPAuthenticatedShamir
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security, Coalition-Size Amplification, and Sharpness for ICP-Authenticated Shamir

Intermediate step toward `#10426` extending
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean` with coalition-size threshold
amplification, exact single-forger reconstruction success probability, threshold-violation breaks,
concrete `Game.IndistinguishableWithin` / `Game.SuccWithin` security, and asymptotic recovery:

1. **Coalition-size soundness amplification (`icAuthProb_reconstruct_sound_choose_le`,
   `icAuthReconstruct_succWithin_of_card`):**
   Under honest majority `2 * t + 1 ≤ n` and `c = |C| ≤ t`, any corrupt party can obtain at most
   `c` self-votes from `C` and must therefore forge check vectors against at least `t + 1 - c`
   independent honest verifiers in `Cᶜ`. Unioning over `(i, J)` with `i ∈ C` and
   `J ∈ Cᶜ.powersetCard (t + 1 - c)` yields reconstruction failure probability at most
   `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)` against any stateful randomized
   (`ProbComp`) two-round rushing coalition.
   - At `C = ∅`, failure probability is exact `0` (`icAuthReconstruct_succWithin_of_card` at
     `c = 0`).
   - For `1 ≤ c < t`, the error decays exponentially in the honest-vote deficit `t + 1 - c` (versus
     the worst-case `t * (n - t) / (|F| - 1)` bound of `icAuthProb_reconstruct_sound_le`).
   - At `c = t`, it recovers `t * (n - t) / (|F| - 1)`.
2. **Concrete `Game` packaging and polynomial-party asymptotic soundness:**
   - `icAuthPrivacy_indistinguishableWithin`: exact `0`-error `Game.IndistinguishableWithin` lift
     of `icAuth_privacy` for arbitrary `{Within}` enforcing `|corrupt| ≤ t`.
   - `icAuthReconstruct_succWithin` and `icAuthReconstruct_indistinguishable_of_poly`:
     `t * (n - t) / (|F| - 1)` concrete `Game.SuccWithin` soundness and non-vacuous asymptotic
     `Negligible` reconstruction soundness whenever `n` is `PolynomiallyBounded` and `(|F| - 1)⁻¹`
     is `Negligible` (avoiding dependence on how `t` and
     `(n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)` vary with `c` and `κ`).
3. **Single-forger success probability and threshold breakdowns (`icAuthShiftForgeAdv`,
   `icAuthAbstainAdv`, `icAuthPrivacyReconstructAdv`):**
   - `succProbability_icAuthReconstructGame_shiftForgeAdv`: when `2 * t + 1 ≤ n`, `|C| = t`, and
     `i₀ ∈ C`, shifting a single corrupt party `i₀` via `icAuthShiftForgeAdv` (`val + 1`,
     `masks - 1`) with all-`true` coalition votes breaks reconstruction with exact probability
     `1 - (1 - (|F| - 1)⁻¹) ^ (n - t)` (refutable against smaller `Game.SuccWithin` bounds via
     `Game.SuccWithin.not_of_lt`). Because only one corrupt party cheats rather than all `t` corrupt
     parties, this single-forger attack leaves a union-bound factor-of-`t` gap relative to
     `icAuthProb_reconstruct_sound_le` when `t ≥ 2`, and for `t = 1, n ≥ 3` lies strictly below the
     union bound `(n - t) / (|F| - 1)` (for example `7 / 16 < 1 / 2` over `ZMod 5` with `n = 3,
     t = 1`).
   - `succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold`: for `t + 1 ≤ |C|`,
     the same adversary forces probability-`1` wrong reconstruction unconditionally.
   - `succProbability_icAuthReconstructGame_abstainAdv`: whenever `n ≤ |C| + t` (including `|C| = t`
     and `n ≤ 2 * t`), silent abstention empties `icAuthAcceptedSet`, so empty-set Lagrange
     reconstruction outputs `0`, breaking reconstruction for every `s ≠ 0` with probability `1`.
   - `advantage_icAuthPrivacyGame_reconstructAdv`: Lagrange reconstruction over `C` breaks
     sharing-phase privacy between distinct secrets `s₁ ≠ s₀` with exact `Game.advantage = 1`
     whenever `t + 1 ≤ |C|`.

## Scope

Inherits the honest-dealer, synchronous two-round broadcast reconstruction model of
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean` (the honest-dealer step toward
`#10426`, not full Rabin-Ben-Or WSS/VSS or interactive dealer verification). Security is
information-theoretic under static corruption (`corrupt κ`), with stateful randomized (`ProbComp`)
two-round rushing active strategies
`ICAuthActiveAdversary.adv κ : ICAuthProbAdversary (F κ) (n κ) (corrupt κ)` (matching the
probabilistic view distinguishers `ICAuthPrivacyAdversary.dist : ... → ProbComp Bool`;
deterministic two-round rushing `ICAuthAdversary` strategies embed via
`ICAuthAdversary.toProbAdversary`). `icAuthPrivacyGame`, `icAuthReconstructGame`, and
`icAuthPrivacyReconstructAdv` are `noncomputable`, and `icAuthReconstruct_indistinguishable_of_poly`
/ `Game.SuccWithin` carry no computational hardness assumptions or running-time certificates.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthPrivacyAdversary`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthPrivacyGame`: concrete sharing-phase
  coalition-view distinguishing game.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthActiveAdversary`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstructGame`: concrete active
  reconstruction-failure game against stateful randomized (`ProbComp`) two-round rushing
  `ICAuthProbAdversary` strategies.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthShiftForgeAdv`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthActiveShiftForgeAdv`: explicit shift
  forgery adversary used for both honest-majority single-forger success probability and `t + 1`
  threshold breaking.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAbstainAdv`: abstaining adversary
  breaking non-honest-majority parameters (`n ≤ |C| + t`).
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthPrivacyReconstructAdv`: coalition
  reconstruction distinguisher breaking privacy for `t + 1 ≤ |C|`.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProbAuth_reconstruct_sound_choose_le`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProb_reconstruct_sound_choose_le`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct_succWithin_of_card`:
  honest-verifier threshold amplification bound
  `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)` (vanishing at `c = 0`).
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct_indistinguishable_of_poly`:
  concrete `0`-error privacy, `t * (n - t) / (|F| - 1)` reconstruction soundness, and asymptotic
  `Negligible` reconstruction soundness.
* `ICPAuthenticatedShamir.succProbability_icAuthReconstructGame_shiftForgeAdv`:
  exact `1 - (1 - (|F| - 1)⁻¹) ^ (n - t)` single-forger failure probability (combinable with
  `Game.SuccWithin.not_of_lt`).
* `ICPAuthenticatedShamir.succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold`,
  `ICPAuthenticatedShamir.succProbability_icAuthReconstructGame_abstainAdv`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.advantage_icAuthPrivacyGame_reconstructAdv`:
  probability-`1` / advantage-`1` threshold-breakdown witnesses (combinable with
  `Game.SuccWithin.not_of_lt` and `Game.IndistinguishableWithin.not_of_lt`).

## References

* T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*, Proc. 21st Annual ACM Symposium on Theory of Computing (STOC '89), pp. 73–85, 1989,
  `doi:10.1145/73007.73014`, `[RabinBenOr1989]` (background motivation; cited at paper level from
  verified bibliographic metadata). The concrete coalition-size amplification, `Game` packaging,
  asymptotic recovery, and concrete attack constructions in this file are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal NNReal

section Amplification

private lemma exists_corrupt_forgery_subset_with_of_reconstruct_ne
    {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (cSigs : (i : C) → ICSignature.BatchSignature F n) (cVotes : (j : C) → Fin n → Bool)
    (hne :
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigsWith C st cSigs
      icAuthReconstruct params (icAuthVotesWith C st oS cVotes) oS ≠ s) :
    let st := icAuthStateOf (Shamir.share params r s) y b
    let oS := icAuthOpenSigsWith C st cSigs
    ∃ i ∈ C, ∃ J ∈ Cᶜ.powersetCard (params.threshold + 1 - C.card),
      (oS i).val ≠ Shamir.share params r s i ∧
        ∀ j ∈ J, (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩ := by
  intro st oS
  obtain ⟨i, hiA, hiC, hiNe⟩ :=
    icAuth_accepted_forgery_with_of_ne params h2t C hC r s y b cSigs cVotes hne
  let honVotes := Cᶜ.filter fun j => (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩
  have hle : params.threshold + 1 - C.card ≤ honVotes.card := by
    finset_card [show Finset.univ.filter (fun j => icAuthVotesWith C st oS cVotes j i = true) ⊆
        C ∪ honVotes from fun j hj => if hjC : j ∈ C then Finset.mem_union_left _ hjC else
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjC, by
            simpa [icAuthVotesWith, icAuthHonestVotes, hjC] using (Finset.mem_filter.mp hj).2⟩),
      of_decide_eq_true (Finset.mem_filter.mp hiA).2]
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨i, hiC, J, Finset.mem_powersetCard.mpr ⟨hJsub.trans (Finset.filter_subset _ _), hJcard⟩,
    hiNe, fun j hj => (Finset.mem_filter.mp (hJsub hj)).2⟩

/-- **Fixed-Randomness Honest-Verifier Threshold Amplification (`ProbComp` two-round rushing,
`2t + 1 ≤ n`, `|C| ≤ t`):** on any fixed Shamir randomness `r` and secret `s`, any stateful
randomized (`ProbComp`) two-round rushing coalition `C` of size `c ≤ t` causes reconstruction
failure in `icAuthProbAuthRun` with probability at most
`c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)`. -/
theorem icAuthProbAuth_reconstruct_sound_choose_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthProbAdversary F n C) (r : Shamir.Randomness params) (s : F) :
    ((icAuthProbAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((C.card * (n - C.card).choose (params.threshold + 1 - C.card) : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) - 1) ^ (params.threshold + 1 - C.card) := by
  classical
  let k := params.threshold + 1 - C.card
  let sh := Shamir.share params r s
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  let badSub (y : Fin n → Fin n → F) (oS : Fin n → ICSignature.BatchSignature F n)
      (iJ : Fin n × Finset (Fin n)) : Set (Fin n × Fin n → Fˣ) :=
    {b | (oS iJ.1).val ≠ sh iJ.1 ∧ ∀ j ∈ iJ.2,
      ((icAuthStateOf sh y b).checks iJ.1 j).Verify ⟨(oS iJ.1).val, (oS iJ.1).masks j⟩}
  let Bad (y : Fin n → Fin n → F) (oS : Fin n → ICSignature.BatchSignature F n) :=
    ⋃ iJ ∈ C ×ˢ Cᶜ.powersetCard k, badSub y oS iJ
  refine icAuthProbAuthRun_ne_le_of_honestKeyEvent params C adv r s Bad
    (fun y oS {b₁ b₂} hEq => by
      simp only [Bad, Set.mem_iUnion₂, Finset.mem_product, badSub, Set.mem_ofPred_eq]
      exact exists_congr fun iJ => exists_congr fun hiJ => and_congr_right' <|
        forall_congr' fun j => imp_congr_right fun hj => by
          simp [icAuthStateOf, hEq (iJ.1, j)
            (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hiJ.2).1 hj))])
    (fun y b cSigs cVotes hfail =>
      let ⟨i, hiC, J, hJ, h1', h2'⟩ := exists_corrupt_forgery_subset_with_of_reconstruct_ne params
        h2t C hC r s y b cSigs cVotes hfail
      Set.mem_biUnion (x := (i, J)) (Finset.mem_product.mpr ⟨hiC, hJ⟩) ⟨h1', h2'⟩) fun y oS => ?_
  have hinvTop : ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hle : (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure (Bad y oS) ≤
      ((C.card * (n - C.card).choose k : ℕ) : ℝ≥0∞) *
        (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ k := by
    refine (MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure) (C ×ˢ Cᶜ.powersetCard k)
      (badSub y oS)).trans ((Finset.sum_le_card_nsmul _ _
        ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ k) fun iJ hiJ => ?_).trans_eq ?_)
    · rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp hiJ).2 with ⟨_, hJcard⟩
      let e := (Equiv.piEquivPiSubtypeProd (· ∈ ({iJ.1} ×ˢ iJ.2 : Finset _)) (fun _ => Fˣ)).trans
        (Equiv.prodComm _ _)
      refine (Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le e (fun _ => True)
        (· ∈ badSub y oS iJ) (p_top := 0) (p_bot := (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ k)
        (by simp) fun bOut _ => ?_).trans_eq (zero_add _)
      refine (Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton
        fun b₁ hb₁ b₂ hb₂ => funext fun ⟨⟨p, j⟩, hpS⟩ => ?_).trans_eq (by
          rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_units, Finset.card_product,
            Finset.card_singleton, one_mul, hJcard, Nat.cast_pow, ENNReal.inv_pow])
      rcases Finset.mem_product.mp hpS with ⟨hp, hj⟩
      rcases Finset.mem_singleton.mp hp with rfl
      have hv := ICSignature.verify_forge_subsingleton ⟨sh iJ.1, y iJ.1 j⟩
        ⟨(oS iJ.1).val, (oS iJ.1).masks j⟩ hb₁.1 (by simpa [icAuthStateOf] using hb₁.2 j hj)
        (by simpa [icAuthStateOf] using hb₂.2 j hj)
      simpa [e, Equiv.piEquivPiSubtypeProd, hpS, hj] using hv
    · rw [nsmul_eq_mul, Finset.card_product, Finset.card_powersetCard, Finset.card_compl,
        Fintype.card_fin, Nat.cast_mul]
  rw [div_eq_mul_inv, ← inv_pow, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (le_of_lt h1)]
  ennreal_to_real using hle

/-- **Honest-Verifier Threshold Amplification (`ProbComp` two-round rushing, `2t + 1 ≤ n`,
`|C| ≤ t`):** any stateful randomized (`ProbComp`) two-round rushing coalition `C` of size `c ≤ t`
can supply at most `c` self-votes, so a corrupt opening must simultaneously deceive `t + 1 - c`
independent honest verifiers in `Cᶜ`. Reconstruction in `icAuthProbRun` therefore fails with
probability at most `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)`, giving exact `0`
when `C = ∅` and exponential decay in `t + 1 - c` when `c < t`. -/
theorem icAuthProb_reconstruct_sound_choose_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthProbAdversary F n C) (s : F) :
    ((icAuthProbRun params C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((C.card * (n - C.card).choose (params.threshold + 1 - C.card) : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) - 1) ^ (params.threshold + 1 - C.card) := by
  have h1R : (1 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : F), 1, zero_ne_one⟩
  have hq : 0 ≤ ((C.card * (n - C.card).choose (params.threshold + 1 - C.card) : ℕ) : ℝ) /
      ((Fintype.card F : ℝ) - 1) ^ (params.threshold + 1 - C.card) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  rw [icAuthProbRun, icAuthShare, PMF.bind_bind]
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hq).mp
    (PMF.toOuterMeasure_bind_le _ _ _ fun r =>
      (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hq).mpr
        (icAuthProbAuth_reconstruct_sound_choose_le params h2t C hC adv r s))

end Amplification

section ConcreteGames

variable {F : ℕ → Type} {n : ℕ → ℕ}
  [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]

/-- Coalition-view distinguisher specifying a static corrupt coalition `corrupt κ ⊆ Fin (n κ)` and
a view distinguisher `dist κ`. -/
@[ext] structure ICAuthPrivacyAdversary (F : ℕ → Type) (n : ℕ → ℕ) where
  /-- Corrupt party indices at parameter `κ`. -/
  corrupt : ∀ κ, Finset (Fin (n κ))
  /-- Sharing-phase view distinguisher. -/
  dist : ∀ κ, ICAuthCoalitionView (F κ) (n κ) (corrupt κ) → ProbComp Bool

/-- Concrete sharing-phase privacy game returning `adversary.dist κ` applied to the coalition view
of `icAuthShare (params κ) (s κ)`. -/
@[expose] noncomputable def icAuthPrivacyGame
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (s : ∀ κ, F κ) (adversary : ICAuthPrivacyAdversary F n) (κ : ℕ) : Game :=
  (icAuthShare (params κ) (s κ)).bind fun st =>
    (adversary.dist κ (icAuthViewOf (adversary.corrupt κ) st)).eval

/-- Active reconstruction adversary specifying a static corrupt coalition `corrupt κ` and a
stateful randomized (`ProbComp`) two-round rushing `ICAuthProbAdversary`. -/
@[ext] structure ICAuthActiveAdversary (F : ℕ → Type) (n : ℕ → ℕ) where
  /-- Corrupt party indices at parameter `κ`. -/
  corrupt : ∀ κ, Finset (Fin (n κ))
  /-- Stateful randomized (`ProbComp`) two-round rushing active reconstruction strategy. -/
  adv : ∀ κ, ICAuthProbAdversary (F κ) (n κ) (corrupt κ)

/-- Concrete reconstruction-failure game checking whether `icAuthProbRun` outputs a value
`s' ≠ s κ`. -/
@[expose] noncomputable def icAuthReconstructGame
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (s : ∀ κ, F κ) (adversary : ICAuthActiveAdversary F n) (κ : ℕ) : Game :=
  (icAuthProbRun (params κ) (adversary.corrupt κ) (adversary.adv κ) (s κ)).map fun s' =>
    decide (s' ≠ s κ)

private lemma succProbability_ne_le_of_toReal_le {α : Type*} [DecidableEq α]
    (μ : PMF α) (s : α) {c : ℝ≥0}
    (h : (μ.toOuterMeasure {s' | s' ≠ s}).toReal ≤ (c : ℝ)) :
    Game.succProbability (μ.map fun s' => decide (s' ≠ s)) ≤ c := by
  rw [Game.succProbability_map_eq_toOuterMeasure]
  simpa only [decide_eq_true_eq, ← NNReal.coe_le_coe, ENNReal.coe_toNNReal_eq_toReal] using h

/-- **Concrete `0`-error sharing-phase privacy (`|corrupt| ≤ t`):** over arbitrary `{Resource,
Within}` enforcing `(adversary.corrupt κ).card ≤ (params κ).threshold`, `icAuthPrivacyGame`
distributions for `s₀` and `s₁` have exact distinguishing advantage `0`. -/
theorem icAuthPrivacy_indistinguishableWithin {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthPrivacyAdversary F n → Prop)
    (hC : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card ≤ (params κ).threshold)
    (s₀ s₁ : ∀ κ, F κ) :
    Game.IndistinguishableWithin (icAuthPrivacyGame params s₀) (icAuthPrivacyGame params s₁)
      Within (fun _ _ => 0) := by
  intro κ r adversary hw
  have hpriv := icAuth_privacy (params κ) (adversary.corrupt κ) (hC κ r adversary hw)
    (s₀ κ) (s₁ κ)
  have hmap (s : ∀ κ, F κ) : icAuthPrivacyGame params s adversary κ =
      ((icAuthShare (params κ) (s κ)).map (icAuthViewOf (adversary.corrupt κ))).bind
        fun v => (adversary.dist κ v).eval := by
    rw [icAuthPrivacyGame]
    exact (PMF.bind_map (icAuthShare (params κ) (s κ)) (icAuthViewOf (adversary.corrupt κ))
      fun v => (adversary.dist κ v).eval).symm
  rw [hmap s₀, hmap s₁, hpriv]
  simp

/-- **Concrete honest-verifier threshold soundness (`|corrupt| = c κ`, stateful `ProbComp`
two-round rushing):** for arbitrary `{Resource, Within}` enforcing `(adv.corrupt κ).card = c κ`
over static coalitions of stateful randomized (`ProbComp`) two-round rushing `ICAuthProbAdversary`
strategies, reconstruction failure has `Game.SuccWithin` bound
`c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)` (vanishing at `c = 0`). -/
theorem icAuthReconstruct_succWithin_of_card {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (h2t : ∀ κ, 2 * (params κ).threshold + 1 ≤ n κ)
    (c : ℕ → ℕ) (hc : ∀ κ, c κ ≤ (params κ).threshold)
    (hC : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card = c κ)
    (s : ∀ κ, F κ) :
    Game.SuccWithin (icAuthReconstructGame params s) Within
      (fun κ _ =>
        ((c κ * (n κ - c κ).choose ((params κ).threshold + 1 - c κ) : ℕ) : ℝ≥0) /
          ((Fintype.card (F κ) : ℝ≥0) - 1) ^ ((params κ).threshold + 1 - c κ)) := by
  intro κ r adv hw
  have hcard : (adv.corrupt κ).card = c κ := hC κ r adv hw
  have hreal := icAuthProb_reconstruct_sound_choose_le (params κ) (h2t κ) (adv.corrupt κ)
    (hcard.le.trans (hc κ)) (adv.adv κ) (s κ)
  rw [hcard] at hreal
  refine succProbability_ne_le_of_toReal_le _ (s κ) ?_
  have h1 : 1 ≤ Fintype.card (F κ) := Fintype.card_pos
  simpa [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub, h1] using hreal

/-- **Concrete robust reconstruction soundness (`|corrupt| ≤ t`, stateful `ProbComp` two-round
rushing):** over arbitrary `{Resource, Within}` enforcing
`(adv.corrupt κ).card ≤ (params κ).threshold` against static coalitions of stateful randomized
(`ProbComp`) two-round rushing `ICAuthProbAdversary` strategies, reconstruction fails with
probability at most `t * (n - t) / (|F| - 1)`. -/
theorem icAuthReconstruct_succWithin {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (h2t : ∀ κ, 2 * (params κ).threshold + 1 ≤ n κ)
    (hC : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card ≤ (params κ).threshold)
    (s : ∀ κ, F κ) :
    Game.SuccWithin (icAuthReconstructGame params s) Within
      (fun κ _ => ((params κ).threshold * (n κ - (params κ).threshold) : ℕ) /
        ((Fintype.card (F κ) : ℝ≥0) - 1)) := by
  intro κ r adv hw
  refine succProbability_ne_le_of_toReal_le _ (s κ) ?_
  rw [NNReal.coe_div, NNReal.coe_sub (by exact_mod_cast Fintype.card_pos (α := F κ)),
    NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_one]
  exact icAuthProb_reconstruct_sound_le (params κ) (h2t κ) (adv.corrupt κ) (hC κ r adv hw)
    (adv.adv κ) (s κ)

/-- **Asymptotic reconstruction soundness (`Negligible` failure):** whenever honest majority holds
(`2 * t + 1 ≤ n`), party count `n` is `PolynomiallyBounded`, and `(|F| - 1)⁻¹` is `Negligible`,
`icAuthReconstructGame` (which is `noncomputable`, with no running-time certificates) is
asymptotically `Game.Indistinguishable` from `PMF.pure false` against all static coalitions of
stateful randomized (`ProbComp`) two-round rushing `ICAuthProbAdversary` strategies eventually
satisfying `|corrupt κ| ≤ t κ`. -/
theorem icAuthReconstruct_indistinguishable_of_poly
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold + 1 ≤ n κ)
    (hn : PolynomiallyBounded n)
    (hF : Negligible fun κ => ((Fintype.card (F κ) : ℝ≥0) - 1)⁻¹)
    (s : ∀ κ, F κ) :
    Game.Indistinguishable (icAuthReconstructGame params s) (fun _ _ => PMF.pure false)
      (fun adv => ∀ᶠ κ in Filter.atTop, (adv.corrupt κ).card ≤ (params κ).threshold) := by
  refine ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (icAuthReconstruct_succWithin params
      (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ (params κ).threshold)
      h2t (fun _ _ _ hw => hw) s)).indistinguishable
      (fun _ => True) (fun adv hadv => ⟨fun _ => (), trivial, hadv⟩) ?_
  intro _ _
  have hpoly : PolynomiallyBounded fun κ =>
      (params κ).threshold * (n κ - (params κ).threshold) := by
    refine (hn.mul hn).mono_of_le fun κ => ?_
    have h2tκ := h2t κ
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  simpa only [div_eq_mul_inv, Nat.cast_mul] using hF.polynomiallyBounded_mul hpoly

end ConcreteGames

section SharpnessAndBreaks

private lemma icAuthReconstruct_add_single_ne {F : Type} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (S : Finset (Fin n))
    (hS : params.threshold + 1 ≤ S.card) {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (r : Shamir.Randomness params) (s δ : F) (hδ : δ ≠ 0)
    (f : S → F) (hf : ∀ x : S, f x = Shamir.share params r s x.val + if x.val = i₀ then δ else 0) :
    Shamir.reconstruct params S f ≠ s := by
  have hfun : f = (fun x : S => Shamir.share params r s x.val) +
      Pi.single (⟨i₀, hi₀⟩ : S) δ := by
    ext x
    simp [hf, Pi.single_apply, Subtype.ext_iff, eq_comm]
  rw [hfun, Shamir.reconstruct_add, Shamir.reconstruct_share_eq_secret params r s hS,
    Shamir.reconstruct, Shamir.Polynomial.reconstruct_single]
  have hnz : Shamir.Polynomial.lagrangeWeightAtZero
      (fun x : S => params.point x.val) ⟨i₀, hi₀⟩ ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (params.point_injective hab))
      (fun a => params.point_nonzero a.val) ⟨i₀, hi₀⟩
  exact add_ne_left.mpr (mul_ne_zero hδ hnz)

/-- Explicit shift-forgery `ICAuthAdversary`: corrupt party `i₀` adds `1` to its opened value
and `-1` to every verification mask while all corrupt verifiers vote `true`. -/
@[expose] def icAuthShiftForgeAdv {F : Type} [Add F] [Sub F] [One F] {n : ℕ}
    (C : Finset (Fin n)) (i₀ : Fin n) : ICAuthAdversary F n C where
  forgeSigs view _ i :=
    if i.val = i₀ then ⟨(view.sigs i).val + 1, fun j => (view.sigs i).masks j - 1⟩
    else view.sigs i
  forgeVotes _ _ _ _ _ := true

/-- Active family wrapper around `icAuthShiftForgeAdv`. -/
@[expose] def icAuthActiveShiftForgeAdv {F : ℕ → Type} {n : ℕ → ℕ}
    [∀ κ, Add (F κ)] [∀ κ, Sub (F κ)] [∀ κ, One (F κ)]
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) : ICAuthActiveAdversary F n where
  corrupt := C
  adv κ := (icAuthShiftForgeAdv (C κ) (i₀ κ)).toProbAdversary

/-- Explicit deterministic abstention `ICAuthAdversary`: all corrupt parties open honestly but vote
`false` for every party. -/
@[expose] def icAuthAbstainDetAdv {F : Type} {n : ℕ} (C : Finset (Fin n)) :
    ICAuthAdversary F n C where
  forgeSigs view _ i := view.sigs i
  forgeVotes _ _ _ _ _ := false

/-- Explicit abstention `ICAuthActiveAdversary`: all corrupt parties open honestly but vote
`false` for every party. -/
@[expose] def icAuthAbstainAdv {F : ℕ → Type} {n : ℕ → ℕ}
    (C : ∀ κ, Finset (Fin (n κ))) : ICAuthActiveAdversary F n where
  corrupt := C
  adv κ := (icAuthAbstainDetAdv (C κ)).toProbAdversary

/-- Coalition Lagrange reconstruction distinguisher testing whether `C`'s Shamir shares
reconstruct `s₀ κ`. -/
@[expose] noncomputable def icAuthPrivacyReconstructAdv {F : ℕ → Type} {n : ℕ → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (s₀ : ∀ κ, F κ) : ICAuthPrivacyAdversary F n where
  corrupt := C
  dist κ view :=
    pure (decide (Shamir.reconstruct (params κ) (C κ) (fun i => (view.sigs i).val) = s₀ κ))

private lemma icAuthOpenSigs_shiftForgeAdv {F : Type} [Field F] {n : ℕ}
    (C : Finset (Fin n)) (i₀ : Fin n) (sh : Fin n → F) (y : Fin n → Fin n → F)
    (b : Fin n × Fin n → Fˣ) (hi₀ : i₀ ∈ C) (k : Fin n) :
    (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀) (icAuthStateOf sh y b) k).val =
      sh k + if k = i₀ then 1 else 0 := by
  by_cases hki₀ : k = i₀ <;> by_cases hkC : k ∈ C <;>
    simp [icAuthOpenSigs, icAuthOpenSigsWith, icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf,
      hi₀, hkC, hki₀]

private lemma icAuthShiftForgeAdv_votes_i₀_iff {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) (j : Fin n) :
    icAuthVotes C (icAuthShiftForgeAdv C i₀) (icAuthStateOf sh y b) j i₀ = true ↔
      j ∈ C ∨ (j ∉ C ∧ b (i₀, j) = 1) := by
  by_cases hj : j ∈ C
  · simp [icAuthVotes, icAuthVotesWith, icAuthShiftForgeAdv, hj]
  · simp only [hj, false_or]
    have heq : (sh i₀ + 1 + (y i₀ j - 1) * (b (i₀, j) : F) =
        sh i₀ + y i₀ j * (b (i₀, j) : F)) ↔ b (i₀, j) = 1 := by
      rw [← Units.val_inj, Units.val_one]
      exact ⟨fun h => (sub_eq_zero.mp (by linear_combination h)).symm, fun h => by rw [h]; ring⟩
    simpa [icAuthVotes, icAuthVotesWith, icAuthHonestVotes, icAuthOpenSigs, icAuthOpenSigsWith,
      icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf, ICSignature.CheckVec.Verify, hj, hi₀]
      using heq

private lemma icAuthShiftForgeAdv_reconstruct_ne_iff {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card = params.threshold) {i₀ : Fin n} (hi₀ : i₀ ∈ C)
    (r : Shamir.Randomness params) (s : F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) :
    let st := icAuthStateOf (Shamir.share params r s) y b
    icAuthReconstruct params (icAuthVotes C (icAuthShiftForgeAdv C i₀) st)
        (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀) st) ≠ s ↔
      ∃ j ∈ Cᶜ, b (i₀, j) = 1 := by
  intro st
  let votes := icAuthVotes C (icAuthShiftForgeAdv C i₀) st
  have hvotes := icAuthShiftForgeAdv_votes_i₀_iff C hi₀ (Shamir.share params r s) y b
  constructor
  · intro hne
    obtain ⟨i, _, j, hj, hneVal, hverify⟩ :=
      icAuth_corrupt_forgery_of_ne params h2t C hC.le
        (icAuthShiftForgeAdv C i₀) r s y b hne
    have rfl_i : i₀ = i := by
      by_contra hi
      exact hneVal (by simp [icAuthOpenSigs_shiftForgeAdv C i₀ _ y b hi₀ i, Ne.symm hi])
    rcases rfl_i with rfl
    have hv : votes j i₀ = true := by
      simpa [votes, icAuthVotes, icAuthVotesWith, icAuthHonestVotes, Finset.mem_compl.mp hj]
        using hverify
    exact ⟨j, hj, ((hvotes j).mp hv).resolve_left (Finset.mem_compl.mp hj) |>.2⟩
  · rintro ⟨j₀, hj₀, hb1⟩
    have hsub : insert j₀ C ⊆ Finset.univ.filter fun j => votes j i₀ = true := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hvotes j).mpr
        ((Finset.mem_insert.mp hj).elim (fun h => Or.inr ⟨h ▸ Finset.mem_compl.mp hj₀, h ▸ hb1⟩)
          Or.inl)⟩
    have hi₀Acc : i₀ ∈ icAuthAcceptedSet params votes := Finset.mem_filter.mpr
      ⟨Finset.mem_univ i₀, decide_eq_true (by
        rw [← hC, ← Finset.card_insert_of_notMem (Finset.mem_compl.mp hj₀)]
        exact Finset.card_le_card hsub)⟩
    exact icAuthReconstruct_add_single_ne params (icAuthAcceptedSet params votes)
      (icAuth_acceptedSet_authorized params h2t C hC.le _ _ y b) hi₀Acc r s 1 one_ne_zero _
      fun ⟨k, _⟩ => icAuthOpenSigs_shiftForgeAdv C i₀ _ y b hi₀ k

variable {F : ℕ → Type} {n : ℕ → ℕ}
  [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]

/-- **Exact single-forger reconstruction failure probability (`|C| = t`, `2t + 1 ≤ n`):** under
honest majority with a full-threshold coalition `C κ₀` (`|C κ₀| = t κ₀`) containing `i₀`,
`icAuthActiveShiftForgeAdv` defeats `icAuthReconstructGame` with exact probability
`1 - (1 - (|F κ₀| - 1)⁻¹) ^ (n κ₀ - t κ₀)` (combinable with `Game.SuccWithin.not_of_lt`; omits
the union-bound factor of `t` for `t ≥ 2` and lies strictly below `(n - t) / (|F| - 1)` when
`t = 1, n ≥ 3`). -/
theorem succProbability_icAuthReconstructGame_shiftForgeAdv
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) (s : ∀ κ, F κ) (κ₀ : ℕ)
    (h2t : 2 * (params κ₀).threshold + 1 ≤ n κ₀)
    (hC : (C κ₀).card = (params κ₀).threshold) (hi₀ : i₀ κ₀ ∈ C κ₀) :
    Game.succProbability
        (icAuthReconstructGame params s (icAuthActiveShiftForgeAdv C i₀) κ₀) =
      1 - (1 - ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹) ^
        (n κ₀ - (params κ₀).threshold) := by
  classical
  let k := n κ₀ - (params κ₀).threshold
  let eIdx : ↥(C κ₀)ᶜ ≃ Fin k := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hC])
  let e : Fin k ↪ Fin (n κ₀) × Fin (n κ₀) :=
    ⟨fun m => (i₀ κ₀, (eIdx.symm m).val),
      fun _ _ h => eIdx.symm.injective (Subtype.ext (congrArg Prod.snd h))⟩
  let p : ℝ≥0 := ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹
  have h1lt : 1 < Fintype.card (F κ₀) := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hp_coe : (p : ℝ≥0∞) = (PMF.uniformOfFintype (F κ₀)ˣ).toOuterMeasure {1} := by
    rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_units, ENNReal.coe_inv (ne_of_gt (tsub_pos_of_lt (by exact_mod_cast h1lt)))]
    congr 1
    exact congrArg (Coe.coe : ℝ≥0 → ℝ≥0∞) (NNReal.coe_inj.mp (by
      rw [NNReal.coe_sub (by exact_mod_cast h1lt.le), NNReal.coe_natCast,
        NNReal.coe_natCast, Nat.cast_sub h1lt.le, Nat.cast_one, NNReal.coe_one]))
  dsimp only [icAuthReconstructGame, icAuthActiveShiftForgeAdv]
  rw [icAuthProbRun_toProbAdversary, icAuthRun, icAuthShare, PMF.map_comp, PMF.map_bind]
  refine Game.succProbability_bind_eq_of_support _ fun r _ => ?_
  rw [icAuthVectors, PMF.map_comp, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  refine Game.succProbability_bind_eq_of_support _ fun y _ => ?_
  rw [PMF.map_comp, Game.succProbability_map_eq_toOuterMeasure]
  dsimp only [Function.comp_def]
  rw [show {b : Fin (n κ₀) × Fin (n κ₀) → (F κ₀)ˣ |
      decide (icAuthReconstruct (params κ₀)
        (icAuthVotes (C κ₀) (icAuthShiftForgeAdv (C κ₀) (i₀ κ₀))
          (icAuthStateOf (Shamir.share (params κ₀) r (s κ₀)) y b))
        (icAuthOpenSigs (C κ₀) (icAuthShiftForgeAdv (C κ₀) (i₀ κ₀))
          (icAuthStateOf (Shamir.share (params κ₀) r (s κ₀)) y b)) ≠ s κ₀) = true} =
      (fun b m => b (e m)) ⁻¹' {v | ∃ m, v m ∈ ({1} : Set (F κ₀)ˣ)} from Set.ext fun b => by
    simp only [decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine (icAuthShiftForgeAdv_reconstruct_ne_iff (params κ₀) h2t (C κ₀) hC hi₀ r (s κ₀) y b
      ).trans ⟨fun ⟨j, hj, hb1⟩ => ⟨eIdx ⟨j, hj⟩, by
          change b (i₀ κ₀, (eIdx.symm (eIdx ⟨j, hj⟩)).val) = 1
          rw [eIdx.symm_apply_apply]
          exact hb1⟩,
        fun ⟨m, hm⟩ => ⟨(eIdx.symm m).val, (eIdx.symm m).property, hm⟩⟩]
  rw [← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
    ← Probability.PMF.iid_uniformOfFintype, Probability.PMF.toOuterMeasure_iid_exists, ← hp_coe,
    ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_pow, ← ENNReal.coe_sub,
    ENNReal.toNNReal_coe]

/-- **Corruption-threshold breakdown (`t + 1 ≤ |C|`):** once `|C κ₀| ≥ t κ₀ + 1`, corrupt
parties vote `true` for all parties (`icAuthAcceptedSet = univ`) and shifting one corrupt party
`i₀ ∈ C κ₀` breaks `icAuthReconstructGame` with exact probability `1`. -/
theorem succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) (s : ∀ κ, F κ) (κ₀ : ℕ)
    (hC : (params κ₀).threshold + 1 ≤ (C κ₀).card) (hi₀ : i₀ κ₀ ∈ C κ₀) :
    Game.succProbability
        (icAuthReconstructGame params s (icAuthActiveShiftForgeAdv C i₀) κ₀) = 1 := by
  dsimp only [icAuthReconstructGame, icAuthActiveShiftForgeAdv]
  rw [icAuthProbRun_toProbAdversary, Game.succProbability_eq_one_iff,
    Probability.PMF.map_eq_pure_iff]
  intro s' hs'
  supp_cases hs' [icAuthRun, icAuthShare, icAuthVectors] with ⟨_, ⟨r, ⟨y, b⟩, rfl⟩, rfl⟩
  let st := icAuthStateOf (Shamir.share (params κ₀) r (s κ₀)) y b
  let votes := icAuthVotes (C κ₀) (icAuthShiftForgeAdv (C κ₀) (i₀ κ₀)) st
  have hacc : ∀ i : Fin (n κ₀), i ∈ icAuthAcceptedSet (params κ₀) votes := fun i => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    simp only [icAuthAccepted, decide_eq_true_eq]
    have hsub : C κ₀ ⊆ Finset.univ.filter fun j => votes j i = true := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        simp [votes, icAuthVotes, icAuthVotesWith, icAuthShiftForgeAdv, hj]⟩
    exact hC.trans (Finset.card_le_card hsub)
  have hauth : Shamir.authorized (params κ₀) (icAuthAcceptedSet (params κ₀) votes) := by
    rw [Finset.eq_univ_iff_forall.mpr hacc]
    exact Shamir.authorized_univ (params κ₀)
  refine decide_eq_true ?_
  refine icAuthReconstruct_add_single_ne (params κ₀) (icAuthAcceptedSet (params κ₀) votes)
    hauth (hacc (i₀ κ₀)) r (s κ₀) 1 one_ne_zero _ fun ⟨k, _⟩ =>
      icAuthOpenSigs_shiftForgeAdv (C κ₀) (i₀ κ₀) _ y b hi₀ k

/-- **Honest-majority breakdown (`n ≤ |C| + t`):** whenever fewer than `t + 1` honest verifiers
exist (`n κ₀ ≤ (C κ₀).card + t κ₀`, e.g. `n κ₀ ≤ 2 * t κ₀` with `|C κ₀| = t κ₀`), corrupt abstention
`icAuthAbstainAdv C` empties `icAuthAcceptedSet`; since empty-set Lagrange reconstruction evaluates
an empty sum (`0`), reconstruction fails with exact probability `1` whenever `s κ₀ ≠ 0`. -/
theorem succProbability_icAuthReconstructGame_abstainAdv
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (s : ∀ κ, F κ) (κ₀ : ℕ)
    (hnohm : n κ₀ ≤ (C κ₀).card + (params κ₀).threshold) (hs : s κ₀ ≠ 0) :
    Game.succProbability (icAuthReconstructGame params s (icAuthAbstainAdv C) κ₀) = 1 := by
  dsimp only [icAuthReconstructGame, icAuthAbstainAdv]
  rw [icAuthProbRun_toProbAdversary, Game.succProbability_eq_one_iff,
    Probability.PMF.map_eq_pure_iff]
  intro s' hs'
  supp_cases hs' [icAuthRun, icAuthShare, icAuthVectors] with ⟨_, ⟨r, ⟨y, b⟩, rfl⟩, rfl⟩
  let st := icAuthStateOf (Shamir.share (params κ₀) r (s κ₀)) y b
  let votes := icAuthVotes (C κ₀) (icAuthAbstainDetAdv (C κ₀)) st
  have hempty : icAuthAcceptedSet (params κ₀) votes = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have hacc : (params κ₀).threshold + 1 ≤
        (Finset.univ.filter fun j => votes j i = true).card := by
      simpa [icAuthAcceptedSet, icAuthAccepted] using (Finset.mem_filter.mp hi).2
    have hsub : Finset.univ.filter (fun j => votes j i = true) ⊆ (C κ₀)ᶜ := fun j hj => by
      have hjv : votes j i = true := (Finset.mem_filter.mp hj).2
      exact Finset.mem_compl.mpr fun hjC => by
        simp [votes, icAuthVotes, icAuthVotesWith, icAuthAbstainDetAdv, hjC] at hjv
    finset_card [hsub, hacc, hnohm]
  refine decide_eq_true ?_
  have hempty' : IsEmpty (icAuthAcceptedSet (params κ₀) votes) :=
    ⟨fun ⟨_, hx⟩ => by rw [hempty] at hx; exact Finset.notMem_empty _ hx⟩
  have hzero : icAuthReconstruct (params κ₀) votes
      (icAuthOpenSigs (C κ₀) (icAuthAbstainDetAdv (C κ₀)) st) = 0 := by
    rw [icAuthReconstruct, Shamir.reconstruct,
      Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero, Fintype.sum_empty]
  change icAuthReconstruct (params κ₀) votes
    (icAuthOpenSigs (C κ₀) (icAuthAbstainDetAdv (C κ₀)) st) ≠ s κ₀
  rw [hzero]
  exact hs.symm

/-- **Privacy threshold breakdown (`t + 1 ≤ |C|`):** for distinct secrets `s₁ κ₀ ≠ s₀ κ₀`, an
authorized coalition reconstructs the dealt secret from `view.sigs`, achieving exact distinguishing
advantage `1`. -/
theorem advantage_icAuthPrivacyGame_reconstructAdv
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (κ₀ : ℕ)
    (hC : (params κ₀).threshold + 1 ≤ (C κ₀).card) (hne : s₁ κ₀ ≠ s₀ κ₀) :
    Game.advantage
        (icAuthPrivacyGame params s₀ (icAuthPrivacyReconstructAdv params C s₀) κ₀)
        (icAuthPrivacyGame params s₁ (icAuthPrivacyReconstructAdv params C s₀) κ₀) = 1 := by
  have heval (s : ∀ κ, F κ) :
      icAuthPrivacyGame params s (icAuthPrivacyReconstructAdv params C s₀) κ₀ =
        PMF.pure (decide (s κ₀ = s₀ κ₀)) := by
    rw [icAuthPrivacyGame, icAuthShare, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    rw [icAuthVectors, PMF.bind_map]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨y, b⟩ _ => ?_
    dsimp only [Function.comp_def, icAuthPrivacyReconstructAdv, icAuthViewOf, icAuthStateOf]
    rw [ProbComp.eval_pure, Shamir.reconstruct_share_eq_secret (params κ₀) r (s κ₀) hC]
  rw [heval s₀, heval s₁, decide_eq_true rfl, decide_eq_false hne]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

end SharpnessAndBreaks

end Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
