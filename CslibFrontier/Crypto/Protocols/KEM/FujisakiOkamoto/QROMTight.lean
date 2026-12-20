/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight.Decoupling
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight QROM IND-CCA Security Bound for Implicit-Rejection Fujisaki–Okamoto (`FO-notbot`)

This module proves an end-to-end Quantum Random Oracle Model (QROM) IND-CCA security bound in
canonical `Game.advantage` (`ℝ≥0`) spelling for the implicit-rejection Fujisaki–Okamoto transform
`FO-notbot = U-notbot ∘ T` (`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`) over finite
explicit-coin PKE schemes, combining:

1. **Fallback & secret-key decoupling (`QROMTight.Decoupling`)**: Hops 1–3 replace
   implicit-rejection keys `H(dk.fallback, c)` with `Hq(c)` (`2 · q / √|M|` per challenge bit),
   couple accepted ciphertexts identically, and decouple `sk` via `PMF.eq_coin_bind_filter` +
   `PMF.pi_bind` (`4 · q · √δ` per challenge bit for any `δ`-correct PKE).
2. **Tight semi-classical O2H challenge hop (`advantage_foQrom_keyless_real_ideal_le`)**:
   reprogramming `G(m*)` and `H(m*, c*)` simultaneously via `advantage_o2h_semiclassical_standard`
   gives `2 · √(q · foQromFindProb)` — avoiding the loose quadratic `q²` loss on the OW-CPA
   extraction probability.
3. **OW-CPA / IND-CPA bridges (`foQromFindProb_le_keylessCpaGame_advantage`,
   `foQromFindProb_le_cpaAdvantage_of_approx`)**: reducing `foQromFindProb` to the underlying PKE's
   IND-CPA security (either via the exact keyless CPA game `foQromKeylessCpaGame` or any supplied
   `TwoStage` approximator `B`) with fake-message hitting probability `4 · q / |M|` via
   `semiClassicalFindProb_le_four_mul_extractProb` and `O2H.expected_extractProb_le_of_marginal`.
4. **Checked failure witness (`advantage_foQrom_singletonMsg`)**: concrete `1`-query
   `FOQromAdversary` showing that collapsing the message space to `Unit` yields exact
   `Game.advantage = 1 - |K|⁻¹` (matching the `O(1 / √|M|)` barrier).

## Query model and scope

The adversary `A : FOQromAdversary PK M CT V W K` is a query-bounded sequential unitary quantum
algorithm (`Cslib.Crypto.QROM.QuantumOracleAlg`) making at most `q = A.queryBound` coherent
queries in total across the joint oracle `FOQromQuery M CT` comprising:
* `hashG m` (`G : M → R`),
* `hashH m c` (`H : M × CT → K`), and
* `decaps c` (punctured decapsulation returning `none` at `c = c*` and `some (decapsNotBot ...)`
  for `c ≠ c*`).

Thus decapsulation queries are explicitly modeled inside the quantum oracle (full post-challenge
QROM IND-CCA access), while pre-challenge queries prior to receiving `⟨pk, c*, k*⟩` and
quantum-circuit or PPT running-time bounds are outside the single-stage `FOQromAdversary`
interface (`#5293`).

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical`:
  `Adv^{FO-QROM}(A) ≤ 4 · q / √|M| + 8 · q · √δ + 2 · √(q · foQromFindProb S step A)`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFindProb_le_keylessCpaGame_advantage`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFindProb_le_cpaAdvantage_of_approx`:
  IND-CPA upper bounds on `foQromFindProb`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_singletonMsg`:
  checked `M = Unit` failure witness (`Game.advantage = 1 - |K|⁻¹`).

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], TCC 2017 / ePrint 2017/604 (2 Nov 2021),
  §3.1–§3.2.2.
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (`ePrint 2018/904`).
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 1: Hop 4 (Tight Semi-Classical O2H) and Full FO-QROM Theorem -/

section Hop4AndMain

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

private structure FOQromSample (PK SK M R CT K : Type) where
  keys : PK × SK
  mStar : M
  rStar : R
  G : M → R
  H : M × CT → K
  Hq : CT → K
  kRand : K

private def foQromSampleEquiv (PK SK M R CT K : Type) :
    FOQromSample PK SK M R CT K ≃
      ((PK × SK) × M × R) × ((M → R) × (M × CT → K) × (CT → K) × K) where
  toFun s := ((s.keys, s.mStar, s.rStar), (s.G, s.H, s.Hq, s.kRand))
  invFun
    | ((keys, mStar, rStar), (G, H, Hq, kRand)) => ⟨keys, mStar, rStar, G, H, Hq, kRand⟩
  left_inv _ := rfl
  right_inv
    | ((_, _, _), (_, _, _, _)) => rfl

private instance [DecidableEq M] [DecidableEq CT] [Fintype PK] [Fintype SK]
    [Fintype R] [Fintype K] :
    Fintype (FOQromSample PK SK M R CT K) :=
  Fintype.ofEquiv _ (foQromSampleEquiv PK SK M R CT K).symm

private theorem foQromKeylessGame_eq_resampled [DecidableEq M] [DecidableEq CT]
    [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    foQromKeylessGame S step A b =
      (ProbComp.eval S.pke.keyGen).bind fun keys =>
        (ProbComp.eval S.sampleMsg).bind fun mStar =>
          (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
            S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H =>
              (S.keyTable CT).bind fun Hq => (ProbComp.eval S.sampleKey).bind fun kRand =>
                let cStar := S.pke.encDet keys.1 mStar rStar
                let G' := Function.update G mStar rStar
                let H' := if b then H else Function.update H (mStar, cStar) kRand
                let ch : KEM.Challenge PK CT K := ⟨keys.1, cStar, kRand⟩
                fixedOracleGame step (A.alg ch) (A.norm_init ch).le
                  (foKeylessOracle S keys.1 cStar G' H' Hq) (A.acc ch) := by
  unfold foQromKeylessGame
  peel_binds keys
  rcases keys with ⟨pk, sk⟩
  dsimp only
  rw [foQrom_resample_coinTable]
  cases b
  · pmf_hoist (S.keyTable CT)
    peel_binds Hq mStar rStar G
    have hsw := (Cslib.Probability.PMF.bind_pi_const_update_swap (ProbComp.eval S.sampleKey)
      (mStar, S.pke.encDet pk mStar rStar) (fun H k =>
        let cStar := S.pke.encDet pk mStar rStar
        let G' := Function.update G mStar rStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, k⟩
        fixedOracleGame step (A.alg ch) (A.norm_init ch).le
          (foKeylessOracle S pk cStar G' (Function.update H (mStar, cStar) k) Hq)
          (A.acc ch))).symm
    simpa only [Scheme.keyTable, Bool.false_eq_true, ↓reduceIte, Function.update_idem,
      Function.update_eq_self] using hsw
  · rfl

private theorem foKeylessOracle_agree_compl_target [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (mStar : M) (rStar : R)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) (kRand : K) :
    let cStar := S.pke.encDet pk mStar rStar
    ∀ q ∉ foTargetSet (CT := CT) mStar,
      foKeylessOracle S pk cStar (Function.update G mStar rStar)
          (Function.update H (mStar, cStar) kRand) Hq q =
        foKeylessOracle S pk cStar (Function.update G mStar rStar) H Hq q ∧
      foKeylessOracle S pk cStar (Function.update G mStar rStar) H Hq q =
        foKeylessOracle S pk cStar G H Hq q := by
  intro cStar q hq
  cases q with
  | hashG m =>
    have hm : m ≠ mStar := fun h => hq (by simp [h])
    simp [foKeylessOracle, hm]
  | hashH m c =>
    have hm : m ≠ mStar := fun h => hq (by simp [h])
    have hpair : (m, c) ≠ (mStar, cStar) := fun h => hm (congrArg Prod.fst h)
    simp [foKeylessOracle, hm, hpair]
  | decaps c => simp [foKeylessOracle]

/-- **Hop 4 (`foQromKeylessGame false` ↔ `foQromKeylessGame true`)**: tight semi-classical O2H
reprogramming of `(G(m*), H(m*, c*))` yields `≤ 2 · √(q · foQromFindProb)`. -/
theorem advantage_foQrom_keyless_real_ideal_le [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    (Game.advantage (foQromKeylessGame S step A false) (foQromKeylessGame S step A true) : ℝ) ≤
      2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  let μ : PMF (FOQromSample PK SK M R CT K) :=
    (ProbComp.eval S.pke.keyGen).bind fun keys =>
      (ProbComp.eval S.sampleMsg).bind fun mStar =>
        (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
          S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H =>
            (S.keyTable CT).bind fun Hq => (ProbComp.eval S.sampleKey).map fun kRand =>
              ⟨keys, mStar, rStar, G, H, Hq, kRand⟩
  let z (s : FOQromSample PK SK M R CT K) : KEM.Challenge PK CT K :=
    ⟨s.keys.1, S.pke.encDet s.keys.1 s.mStar s.rStar, s.kRand⟩
  let O0 (s : FOQromSample PK SK M R CT K) :=
    let cStar := S.pke.encDet s.keys.1 s.mStar s.rStar
    foKeylessOracle S s.keys.1 cStar (Function.update s.G s.mStar s.rStar)
      (Function.update s.H (s.mStar, cStar) s.kRand) s.Hq
  let O1 (s : FOQromSample PK SK M R CT K) :=
    foKeylessOracle S s.keys.1 (S.pke.encDet s.keys.1 s.mStar s.rStar)
      (Function.update s.G s.mStar s.rStar) s.H s.Hq
  have hfalse : foQromKeylessGame S step A false =
      jointQromGame step μ O0 z A.alg A.acc (fun s _ => (A.norm_init (z s)).le) := by
    rw [foQromKeylessGame_eq_resampled, ← bind_fixedOracleGame_eq_jointQromGame]
    simp only [μ, O0, z, pmf_norm, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
  have htrue : foQromKeylessGame S step A true =
      jointQromGame step μ O1 z A.alg A.acc (fun s _ => (A.norm_init (z s)).le) := by
    rw [foQromKeylessGame_eq_resampled, ← bind_fixedOracleGame_eq_jointQromGame]
    simp only [μ, O1, z, pmf_norm, Function.comp_def, ↓reduceIte]
  have hfind : (qromJointFindProb step μ O1 (fun s => foTargetSet s.mStar) z A.alg : ℝ) =
      foQromFindProb S step A := by
    rw [coe_qromJointFindProb]
    have hpt (s : FOQromSample PK SK M R CT K) :
        semiClassicalFindProb step (A.alg (z s)) (O1 s) (foTargetSet s.mStar) =
          semiClassicalFindProb step (A.alg (z s))
            (foKeylessOracle S s.keys.1 (S.pke.encDet s.keys.1 s.mStar s.rStar) s.G s.H s.Hq)
            (foTargetSet s.mStar) :=
      semiClassicalFindProb_eq_of_agree_compl step (A.alg (z s)) fun q hq =>
        (foKeylessOracle_agree_compl_target S s.keys.1 s.mStar s.rStar s.G s.H s.Hq s.kRand q hq).2
    simp only [hpt, μ, z, Cslib.Probability.PMF.sum_bind_mul, Cslib.Probability.PMF.sum_map_mul,
      foQromFindProb, foQromKeylessFindProbAt]
  rw [hfalse, htrue]
  have hsc := NNReal.coe_le_coe.mpr <| advantage_o2h_semiclassical_standard step μ O0 O1
    (fun s => foTargetSet s.mStar) z A.alg A.acc A.queryBound
    (fun s _ => A.queries_le (z s)) (fun s _ => (A.norm_init (z s)).le)
    (fun s _ q hq =>
      (foKeylessOracle_agree_compl_target S s.keys.1 s.mStar s.rStar s.G s.H s.Hq s.kRand q hq).1)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt, hfind] using hsc

/-- **Tight QROM IND-CCA Security Bound for `FO-notbot`**:
for any `δ`-correct finite `ExplicitCoinPKE` with uniform message space `M`, any `q`-query
quantum IND-CCA adversary `A` with coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 · q / √|M| + 8 · q · √δ + 2 · √(q · foQromFindProb S step A)`. -/
theorem advantage_foQrom_le_semiclassical [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    {δ : ℝ} (hδ : S.pke.DeltaCorrect δ)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) +
        8 * (A.queryBound : ℝ) * Real.sqrt δ +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  have hbit (b : Bool) :
      (Game.advantage (foQromGame S step A b) (foQromKeylessGame S step A b) : ℝ) ≤
        2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) +
          4 * (A.queryBound : ℝ) * Real.sqrt δ := by
    game_trans using
      [advantage_foQrom_real_fb_le S hmsg step A b,
       foQromFbGame_eq_coupled S step A b,
       advantage_foQrom_coupled_keyless_le S hδ step A b]
  have hdiv : 2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) +
      2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) =
      4 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) := by ring
  unfold foQromRealGame foQromIdealGame
  game_trans using [hbit false, advantage_foQrom_keyless_real_ideal_le S step A, hbit true]

end Hop4AndMain

/-! ### Section 2: Bridging `foQromFindProb` to Underlying PKE IND-CPA Security -/

section CPABridge

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

private theorem sum_uniform_semiClassicalFindProb_emb_le {M₀ : Type} [Fintype M₀] [Nonempty M₀]
    [DecidableEq M] [DecidableEq CT] (S : Scheme PK SK M R CT K) (f : M₀ ↪ M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) (kRand : K) :
    ∑ m₀ : M₀, ((Cslib.Probability.PMF.uniformOfFintype M₀) m₀).toReal *
        semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
          (foKeylessOracle S pk cStar G H Hq) (foTargetSet (f m₀)) ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M₀ : ℝ) := by
  let ν := Cslib.Probability.PMF.uniformOfFintype M₀
  let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kRand⟩
  have hmarg (q : FOQromQuery M CT) :
      (∑ m₀ : M₀, if q ∈ foTargetSet (CT := CT) (f m₀) then (ν m₀).toReal else 0) ≤
        (Fintype.card M₀ : ℝ)⁻¹ := by
    cases q with
    | decaps _ => simp
    | hashG m | hashH m _ =>
      by_cases hex : ∃ m₀ : M₀, f m₀ = m
      · obtain ⟨m₀, rfl⟩ := hex
        rw [sum_eq_single m₀ (fun m' _ hne => by simp [f.injective.ne hne.symm])
          (fun h => absurd (mem_univ _) h)]
        simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply]
      · simp [fun m₀ => Ne.symm (show f m₀ ≠ m from fun h => hex ⟨m₀, h⟩)]
  have hex := expected_extractProb_le_of_marginal step (A.alg ch) (A.norm_init ch)
    (foKeylessOracle S pk cStar G H Hq) ν (fun m₀ => foTargetSet (f m₀)) hmarg
  have hex0 : 0 ≤ ∑ m₀ : M₀, (ν m₀).toReal *
      extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (foTargetSet (f m₀)) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (extractProb_nonneg ..)
  have hq : ((A.alg ch).queries : ℝ) ≤ (A.queryBound : ℝ) := Nat.cast_le.mpr (A.queries_le ch)
  calc _ ≤ 4 * ((A.alg ch).queries : ℝ) * ∑ m₀ : M₀, (ν m₀).toReal *
            extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq)
              (foTargetSet (f m₀)) := by
          rw [mul_sum]
          refine sum_le_sum fun m₀ _ => ?_
          rw [← mul_assoc, mul_comm (4 * _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (semiClassicalFindProb_le_four_mul_extractProb ..)
            ENNReal.toReal_nonneg
    _ ≤ 4 * (A.queryBound : ℝ) / (Fintype.card M₀ : ℝ) := by
          rw [div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_right (by linarith) hex0).trans
            (mul_le_mul_of_nonneg_left hex (by positivity))

/-- Pointwise average of `foQromKeylessFindProbAt` over an independent uniform target drawn from
an embedded message fiber `f : M₀ ↪ M` is at most `4 · q / |M₀|`. -/
theorem sum_uniform_foQromKeylessFindProbAt_emb_le {M₀ : Type} [Fintype M₀] [Nonempty M₀]
    [DecidableEq M] [DecidableEq CT] [Fintype R] [Fintype K]
    (S : Scheme PK SK M R CT K) (f : M₀ ↪ M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (cStar : CT) :
    ∑ m₀ : M₀, ((Cslib.Probability.PMF.uniformOfFintype M₀) m₀).toReal *
        foQromKeylessFindProbAt S step A pk (f m₀) cStar ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M₀ : ℝ) := by
  let ν := Cslib.Probability.PMF.uniformOfFintype M₀
  have hswap :
      (∑ m₀ : M₀, (ν m₀).toReal * foQromKeylessFindProbAt S step A pk (f m₀) cStar) =
        ∑ G : M → R, (S.coinTable G).toReal *
          ∑ H : M × CT → K, (S.keyTable (M × CT) H).toReal *
            ∑ Hq : CT → K, (S.keyTable CT Hq).toReal *
              ∑ kRand : K, (ProbComp.eval S.sampleKey kRand).toReal *
                ∑ m₀ : M₀, (ν m₀).toReal *
                  semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
                    (foKeylessOracle S pk cStar G H Hq) (foTargetSet (f m₀)) := by
    unfold foQromKeylessFindProbAt
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Hq _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun kRand _ => sum_congr rfl fun m₀ _ => by ring
  rw [hswap]
  exact Cslib.Probability.PMF.sum_mul_le S.coinTable _ _ fun G =>
    Cslib.Probability.PMF.sum_mul_le (S.keyTable (M × CT)) _ _ fun H =>
      Cslib.Probability.PMF.sum_mul_le (S.keyTable CT) _ _ fun Hq =>
        Cslib.Probability.PMF.sum_mul_le (ProbComp.eval S.sampleKey) _ _ fun kRand =>
          sum_uniform_semiClassicalFindProb_emb_le S f step A pk cStar G H Hq kRand

/-- Pointwise average of `foQromKeylessFindProbAt` over an independent uniform target message
`mTarget ← uniformOfFintype M` is at most `4 · q / |M|`. -/
theorem sum_uniform_foQromKeylessFindProbAt_le [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (cStar : CT) :
    ∑ mTarget : M, ((Cslib.Probability.PMF.uniformOfFintype M) mTarget).toReal *
        foQromKeylessFindProbAt S step A pk mTarget cStar ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) :=
  sum_uniform_foQromKeylessFindProbAt_emb_le S (Function.Embedding.refl M) step A pk cStar

private theorem sum_cpaFalse_foQromKeylessFindProbAt_le [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
      ∑ m0 : M, (ProbComp.eval S.sampleMsg m0).toReal *
        ∑ m1 : M, (ProbComp.eval S.sampleMsg m1).toReal *
          ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
            foQromKeylessFindProbAt S step A keys.1 m1 (S.pke.encDet keys.1 m0 rStar) ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
  refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun keys =>
    Cslib.Probability.PMF.sum_mul_le _ _ _ fun m0 => ?_
  rw [hmsg]
  calc _ = ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
            ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
              foQromKeylessFindProbAt S step A keys.1 m1 (S.pke.encDet keys.1 m0 rStar) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) :=
          Cslib.Probability.PMF.sum_mul_le _ _ _ fun rStar =>
            sum_uniform_foQromKeylessFindProbAt_le S step A keys.1 _

/-- Exact `PMF Bool` IND-CPA distinguishing game whose `true` branch has success probability
`foQromFindProb S step A` and whose `false` branch encrypts an independent random message `m₀`. -/
@[expose] noncomputable def foQromKeylessCpaGame [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun keys =>
    (ProbComp.eval S.sampleMsg).bind fun m0 =>
      (ProbComp.eval S.sampleMsg).bind fun m1 =>
        (ProbComp.eval (S.pke.encrypt keys.1 (if b then m1 else m0))).bind fun cStar =>
          Cslib.Probability.PMF.coin
            ⟨foQromKeylessFindProbAt S step A keys.1 m1 cStar,
             foQromKeylessFindProbAt_nonneg .., foQromKeylessFindProbAt_le_one ..⟩

/-- Exact IND-CPA bridge for `foQromKeylessCpaGame` (zero discretization loss):
`foQromFindProb S step A` is bounded by `Adv(foQromKeylessCpaGame true, false) + 4q / |M|`. -/
theorem foQromFindProb_le_keylessCpaGame_advantage [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    foQromFindProb S step A ≤
      (Game.advantage (foQromKeylessCpaGame S step A true)
        (foQromKeylessCpaGame S step A false) : ℝ) +
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
  have htrue : (Game.succProbability (foQromKeylessCpaGame S step A true) : ℝ) =
      foQromFindProb S step A := by
    simp only [foQromKeylessCpaGame, ExplicitCoinPKE.encrypt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ↓reduceIte, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal]
    unfold foQromFindProb
    refine sum_congr rfl fun keys _ => congrArg _ ?_
    rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hfalse : (Game.succProbability (foQromKeylessCpaGame S step A false) : ℝ) ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
    simpa only [foQromKeylessCpaGame, ExplicitCoinPKE.encrypt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal,
      Cslib.Probability.PMF.coin_apply_toReal] using
      sum_cpaFalse_foQromKeylessFindProbAt_le S hmsg step A
  have hadv : (Game.succProbability (foQromKeylessCpaGame S step A true) : ℝ) -
      (Game.succProbability (foQromKeylessCpaGame S step A false) : ℝ) ≤
      (Game.advantage (foQromKeylessCpaGame S step A true)
        (foQromKeylessCpaGame S step A false) : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  linarith

private theorem sum_weighted_mono {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ)
    (h : ∀ a, f a ≤ g a) :
    ∑ a, (μ a).toReal * f a ≤ ∑ a, (μ a).toReal * g a :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

private theorem le_experiment_advantage_add {eFalse eTrue : Experiment} {x b ε : ℝ}
    (htrue : x - ε ≤ Pr[eTrue]) (hfalse : Pr[eFalse] ≤ b) :
    x ≤ (Experiment.advantage eFalse eTrue : ℝ) + b + ε := by
  have hadv : Pr[eTrue] - Pr[eFalse] ≤ (Experiment.advantage eFalse eTrue : ℝ) := by
    rw [Experiment.advantage, Game.advantage_comm, Game.coe_advantage,
      Game.coe_succProbability, Game.coe_succProbability]
    exact le_abs_self _
  linarith

/-- Generic `TwoStage` IND-CPA bridge: any `TwoStage` adversary `B` whose stage 1 draws
`(m₀, m₁) ← S.sampleMsg` and remembers `(pk, m₁)`, and whose stage 2 accepts with probability
in `[foQromKeylessFindProbAt - ε, foQromKeylessFindProbAt]`, upper-bounds `foQromFindProb S step A`
by `Experiment.advantage (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B false)
(S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B true) + 4 · q / |M| + ε`. -/
theorem foQromFindProb_le_cpaAdvantage_of_approx [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K)
    (B : TwoStage PK (MessagePair M) CT Bool (PK × M)) (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← S.sampleMsg
      let m1 ← S.sampleMsg
      return (⟨m0, m1⟩, (pk, m1)))
    (hlo : ∀ pk m1 cStar,
      foQromKeylessFindProbAt S step A pk m1 cStar - ε ≤
        ((ProbComp.eval (B.guess (pk, m1) cStar)) true).toReal)
    (hhi : ∀ pk m1 cStar,
      ((ProbComp.eval (B.guess (pk, m1) cStar)) true).toReal ≤
        foQromKeylessFindProbAt S step A pk m1 cStar) :
    foQromFindProb S step A ≤
      (Experiment.advantage
          (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B false)
          (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B true) : ℝ) +
        4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) + ε := by
  have heval (b : Bool) :
      Pr[S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B b] =
        ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
          ∑ m0 : M, (ProbComp.eval S.sampleMsg m0).toReal *
            ∑ m1 : M, (ProbComp.eval S.sampleMsg m1).toReal *
              ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
                Pr[B.guess (keys.1, m1)
                  (S.pke.encDet keys.1 (if b then m1 else m0) rStar)] := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      hchoose, MessagePair.select, cond_eq_ite, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, ↓reduceIte, Cslib.Probability.PMF.bind_apply_toReal]
  refine le_experiment_advantage_add ?_ ?_
  · rw [heval true]
    refine (?_ : _ = _).trans_le (sum_weighted_mono _ _ _ fun keys =>
      sum_weighted_mono _ _ _ fun _ => sum_weighted_mono _ _ _ fun m1 =>
        sum_weighted_mono _ _ _ fun rStar => by
          simpa only [↓reduceIte] using hlo keys.1 m1 (S.pke.encDet keys.1 m1 rStar))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    rfl
  · rw [heval false]
    refine (sum_weighted_mono _ _ _ fun keys => sum_weighted_mono _ _ _ fun m0 =>
      sum_weighted_mono _ _ _ fun m1 => sum_weighted_mono _ _ _ fun rStar => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hhi keys.1 m1 (S.pke.encDet keys.1 m0 rStar)).trans
      (sum_cpaFalse_foQromKeylessFindProbAt_le S hmsg step A)

private theorem sum_cpaFalse_prod_foQromKeylessFindProbAt_le {Salt CT₀ : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Salt] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK (M × Salt) R CT K) (basePKE : ExplicitCoinPKE PK SK M R CT₀)
    (wrap : CT₀ → Salt → CT)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK (M × Salt) CT V W K) :
    ∑ keys : PK × SK, (ProbComp.eval basePKE.keyGen keys).toReal *
      ∑ m0 : M, (Cslib.Probability.PMF.uniformOfFintype M m0).toReal *
        ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
          ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
            ∑ rStar : R, (ProbComp.eval basePKE.sampleCoins rStar).toReal *
              foQromKeylessFindProbAt S step A keys.1 (m1, salt)
                (wrap (basePKE.encDet keys.1 m0 rStar) salt) ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
  refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun keys =>
    Cslib.Probability.PMF.sum_mul_le _ _ _ fun m0 => ?_
  calc _ = ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
            ∑ rStar : R, (ProbComp.eval basePKE.sampleCoins rStar).toReal *
              ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
                foQromKeylessFindProbAt S step A keys.1 (m1, salt)
                  (wrap (basePKE.encDet keys.1 m0 rStar) salt) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun salt _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun rStar _ => sum_congr rfl fun m1 _ => by ring
    _ ≤ 4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) :=
          Cslib.Probability.PMF.sum_mul_le _ _ _ fun salt =>
            Cslib.Probability.PMF.sum_mul_le _ _ _ fun rStar =>
              sum_uniform_foQromKeylessFindProbAt_emb_le S
                ⟨fun m => (m, salt), fun _ _ h => congrArg Prod.fst h⟩ step A keys.1 _

private theorem eval_cpaExperiment_prod_uniform {Salt CT₀ : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype PK] [Fintype SK] [Fintype R] [Nonempty M]
    (basePKE : ExplicitCoinPKE PK SK M R CT₀)
    (B : TwoStage PK (MessagePair M) CT₀ Bool (PK × M × Salt))
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform M
      let m1 ← ProbComp.uniform M
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt))) (b : Bool) :
    Pr[basePKE.toPKE.cpaExperiment (fun _ _ _ => true) B b] =
      ∑ keys : PK × SK, (ProbComp.eval basePKE.keyGen keys).toReal *
        ∑ m0 : M, (Cslib.Probability.PMF.uniformOfFintype M m0).toReal *
          ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
            ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
              ∑ rStar : R, (ProbComp.eval basePKE.sampleCoins rStar).toReal *
                Pr[B.guess (keys.1, m1, salt)
                  (basePKE.encDet keys.1 (if b then m1 else m0) rStar)] := by
  simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
    hchoose, MessagePair.select, cond_eq_ite, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, ↓reduceIte,
    Cslib.Probability.PMF.bind_apply_toReal]

/-- Same-salt product-plaintext `TwoStage` IND-CPA approximation bridge: for any `Scheme` over
`M × Salt` whose encryption wraps an unsalted `basePKE` alongside the public salt `salt`, any
supplied `TwoStage` adversary `B` against `basePKE` that draws `(m₀, m₁, salt)` uniformly in stage 1
and approximates `foQromKeylessFindProbAt` (holding `salt` fixed) within `ε` in stage 2
upper-bounds `foQromFindProb S step A` by `Adv^{IND-CPA}(B) + 4 · q / |M| + ε`. -/
theorem foQromFindProb_prod_le_cpaAdvantage_of_approx {Salt CT₀ : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Salt] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK (M × Salt) R CT K) (basePKE : ExplicitCoinPKE PK SK M R CT₀)
    (wrap : CT₀ → Salt → CT)
    (hkg : S.pke.keyGen = basePKE.keyGen)
    (hcoins : S.pke.sampleCoins = basePKE.sampleCoins)
    (henc : ∀ pk m salt r, S.pke.encDet pk (m, salt) r = wrap (basePKE.encDet pk m r) salt)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype (M × Salt))
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK (M × Salt) CT V W K)
    (B : TwoStage PK (MessagePair M) CT₀ Bool (PK × M × Salt)) (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform M
      let m1 ← ProbComp.uniform M
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt S step A pk (m1, salt) (wrap cStar salt) - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt S step A pk (m1, salt) (wrap cStar salt)) :
    foQromFindProb S step A ≤
      (Experiment.advantage
          (basePKE.toPKE.cpaExperiment (fun _ _ _ => true) B false)
          (basePKE.toPKE.cpaExperiment (fun _ _ _ => true) B true) : ℝ) +
        4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) + ε := by
  refine le_experiment_advantage_add ?_ ?_
  · rw [eval_cpaExperiment_prod_uniform basePKE B hchoose true]
    refine (?_ : _ = _).trans_le (sum_weighted_mono _ _ _ fun keys =>
      sum_weighted_mono _ _ _ fun _ => sum_weighted_mono _ _ _ fun m1 =>
        sum_weighted_mono _ _ _ fun salt => sum_weighted_mono _ _ _ fun rStar => by
          simpa only [↓reduceIte] using hlo keys.1 m1 salt (basePKE.encDet keys.1 m1 rStar))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    congr 1
    unfold foQromFindProb
    rw [hkg, hcoins]
    refine sum_congr rfl fun keys _ => congrArg _ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun m1 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun salt _ => ?_
    have hprod : (ProbComp.eval S.sampleMsg (m1, salt)).toReal =
        (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
          (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal := by
      simp only [hmsg, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
        Nat.cast_mul]
      ennreal_to_real
      rw [mul_inv]
    simp only [hprod, mul_assoc, henc]
  · rw [eval_cpaExperiment_prod_uniform basePKE B hchoose false]
    refine (sum_weighted_mono _ _ _ fun keys => sum_weighted_mono _ _ _ fun m0 =>
      sum_weighted_mono _ _ _ fun m1 => sum_weighted_mono _ _ _ fun salt =>
        sum_weighted_mono _ _ _ fun rStar => by
          simpa only [Bool.false_eq_true, ↓reduceIte] using
            hhi keys.1 m1 salt (basePKE.encDet keys.1 m0 rStar)).trans
      (sum_cpaFalse_prod_foQromKeylessFindProbAt_le S basePKE wrap step A)

end CPABridge

/-! ### Section 3: Checked Failure Witness & Inline Non-Vacuity Witnesses -/

section FailureWitnesses

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

/-- **Checked Failure Witness (singleton message space `M = Unit`)**: with a `1`-query quantum
adversary querying `H((), c*)` via `addStep` on `V = FOQromResp R K`, the real `FO-notbot` game
accepts with probability `1` while the ideal game accepts with probability `|K|⁻¹`, giving
`Game.advantage = 1 - |K|⁻¹` (matching the `O(1 / √|M|)` barrier). -/
theorem advantage_foQrom_singletonMsg [DecidableEq CT] [Finite PK] [Finite SK] [Fintype R]
    [Fintype K] [DecidableEq R] [DecidableEq K] [AddGroup (FOQromResp R K)] [Nonempty K]
    (S : Scheme PK SK Unit R CT K)
    (hkey : ProbComp.eval S.sampleKey = Cslib.Probability.PMF.uniformOfFintype K) :
    let A : FOQromAdversary PK Unit CT (FOQromResp R K) Unit K :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH () ch.ct, (0 : FOQromResp R K), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch => {(FOQromQuery.hashH () ch.ct, FOQromResp.respH ch.key, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) =
      1 - (Fintype.card K : ℝ)⁻¹ := by
  have : Fintype PK := Fintype.ofFinite PK
  have : Fintype SK := Fintype.ofFinite SK
  intro A
  have hstep_single (ch : KEM.Challenge PK CT K) (O : FOQromQuery Unit CT → FOQromResp R K) :
      (fixedOracleGame addStep (A.alg ch) (A.norm_init ch).le O (A.acc ch) true).toReal =
        if O (FOQromQuery.hashH () ch.ct) = FOQromResp.respH ch.key then 1 else 0 := by
    rw [← Game.coe_succProbability, fixedOracleGame, succProbability_stateQromGame,
      Real.coe_toNNReal _ (measureProb_nonneg ..)]
    have hrun : (A.alg ch).run addStep O =
        ket (FOQromQuery.hashH () ch.ct, O (FOQromQuery.hashH () ch.ct), ()) := by
      simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, A,
        LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]
    rw [hrun]
    simp only [measureProb, A, Finset.sum_singleton, ket_apply, Prod.mk.injEq, true_and, and_true,
      eq_comm]
    split_ifs <;> simp
  have hunit : (ProbComp.eval S.sampleMsg ()).toReal = 1 := by
    simpa using Cslib.Probability.PMF.sum_toReal (ProbComp.eval S.sampleMsg)
  have hreal : (Game.succProbability (foQromRealGame S addStep A) : ℝ) = 1 := by
    unfold foQromRealGame foQromGame Scheme.keyGenNotBot
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal, hstep_single, foRealOracle]
    simp [hunit, Cslib.Probability.PMF.sum_toReal]
  have hideal : (Game.succProbability (foQromIdealGame S addStep A) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ := by
    unfold foQromIdealGame foQromGame Scheme.keyGenNotBot
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal, hstep_single, foRealOracle]
    simp [hkey, Cslib.Probability.PMF.uniformOfFintype_apply, hunit, ← sum_mul,
      Cslib.Probability.PMF.sum_toReal]
  rw [Game.coe_advantage, hreal, hideal, abs_of_nonneg]
  have h1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  linarith [inv_le_one_of_one_le₀ h1]

private def respUnitBoolEquivZMod6 : FOQromResp Unit Bool ≃ ZMod 6 where
  toFun
    | .respG () => 0
    | .respH false => 1
    | .respH true => 2
    | .respDecaps none => 3
    | .respDecaps (some false) => 4
    | .respDecaps (some true) => 5
  invFun
    | ⟨0, _⟩ => .respG ()
    | ⟨1, _⟩ => .respH false
    | ⟨2, _⟩ => .respH true
    | ⟨3, _⟩ => .respDecaps none
    | ⟨4, _⟩ => .respDecaps (some false)
    | ⟨5, _⟩ => .respDecaps (some true)
  left_inv x := by
    cases x with
    | respG u => cases u; rfl
    | respH b => cases b <;> rfl
    | respDecaps o => cases o with | none => rfl | some b => cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

private local instance : AddGroup (FOQromResp Unit Bool) := Equiv.addGroup respUnitBoolEquivZMod6

private noncomputable def toyIdPKE64 : ExplicitCoinPKE Unit Unit (Fin 64) Unit (Fin 64) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

private noncomputable def toyFOScheme64 : Scheme Unit Unit (Fin 64) Unit (Fin 64) Bool where
  pke := toyIdPKE64
  sampleMsg := ProbComp.uniform (Fin 64)
  sampleKey := ProbComp.uniform Bool

private noncomputable def oneQueryFOAdv64 :
    FOQromAdversary Unit (Fin 64) (Fin 64) (FOQromResp Unit Bool) Unit Bool where
  alg _ :=
    { queries := 1
      init := ket (FOQromQuery.hashG (0 : Fin 64), (0 : FOQromResp Unit Bool), ())
      unitary := fun _ => LinearIsometry.id }
  acc _ := {(FOQromQuery.hashG (0 : Fin 64), FOQromResp.respG (), ())}
  queryBound := 1
  queries_le _ := le_rfl
  norm_init _ := norm_ket _

/-- Inline `q = 1` `addStep` non-vacuity witness for `advantage_foQrom_le_semiclassical` on
`M = Fin 64`: proves both the FO-QROM bound and that its RHS equals `3 / 4 < 1`. -/
private example :
    let rhs :=
      4 * (oneQueryFOAdv64.queryBound : ℝ) / Real.sqrt (Fintype.card (Fin 64)) +
        8 * (oneQueryFOAdv64.queryBound : ℝ) * Real.sqrt (0 : ℝ) +
        2 * Real.sqrt ((oneQueryFOAdv64.queryBound : ℝ) *
          foQromFindProb toyFOScheme64 addStep oneQueryFOAdv64)
    (Game.advantage (foQromRealGame toyFOScheme64 addStep oneQueryFOAdv64)
      (foQromIdealGame toyFOScheme64 addStep oneQueryFOAdv64) : ℝ) ≤ rhs ∧
      rhs = 3 / 4 ∧ rhs < 1 := by
  intro rhs
  have hδ : toyIdPKE64.DeltaCorrect 0 :=
    ExplicitCoinPKE.deltaCorrect_zero_of_perfect toyIdPKE64 fun _ _ _ _ _ _ => rfl
  have hle := advantage_foQrom_le_semiclassical toyFOScheme64 (by simp [toyFOScheme64])
    hδ addStep oneQueryFOAdv64
  have hsc (ch : KEM.Challenge Unit (Fin 64) Bool)
      (O : FOQromQuery (Fin 64) (Fin 64) → FOQromResp Unit Bool) (m : Fin 64) :
      semiClassicalFindProb addStep (oneQueryFOAdv64.alg ch) O (foTargetSet m) =
        if m = 0 then 1 else 0 := by
    simp only [semiClassicalFindProb, oneQueryFOAdv64, Finset.range_one, Finset.sum_singleton,
      runPunctured, LinearIsometry.id_apply, norm_sq_setQueryProj_eq_measureProb]
    simp only [measureProb, Finset.sum_filter]
    rw [Finset.sum_eq_single (FOQromQuery.hashG (0 : Fin 64), (0 : FOQromResp Unit Bool), ())
      (fun _ _ hp => by simp [ket_apply, hp]) (fun h => absurd (mem_univ _) h)]
    by_cases hm : m = 0
    · subst hm; simp [ket_apply]
    · have hnot : (FOQromQuery.hashG (0 : Fin 64) : FOQromQuery (Fin 64) (Fin 64)) ∉
          foTargetSet m := by simp [Ne.symm hm]
      simp [hm, hnot]
  have hfind : foQromFindProb toyFOScheme64 addStep oneQueryFOAdv64 = (64 : ℝ)⁻¹ := by
    unfold foQromFindProb foQromKeylessFindProbAt
    simp_rw [hsc, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    simp only [toyFOScheme64, toyIdPKE64, ProbComp.eval_uniform]
    rw [Finset.sum_eq_single (0 : Fin 64) (fun _ _ hm => by simp [hm])
      (fun h => absurd (mem_univ _) h)]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  have hsqrt64 : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : rhs = 3 / 4 := by
    dsimp only [rhs]
    rw [hfind]
    simp only [oneQueryFOAdv64, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul,
      Real.sqrt_zero, mul_zero, add_zero, Real.sqrt_inv, hsqrt64]
    norm_num
  exact ⟨hle, hrhs, by linarith⟩

/-- Inline singleton-message (`M = Unit`, `K = Bool`) failure witness instantiating
`advantage_foQrom_singletonMsg` to exact `Game.advantage = 1 / 2`. -/
private example :
    let S : Scheme Unit Unit Unit Unit Unit Bool :=
      { pke := { keyGen := pure ((), ()), sampleCoins := pure (),
                 encDet := fun _ _ _ => (), dec := fun _ _ => some () }
        sampleMsg := ProbComp.uniform Unit
        sampleKey := ProbComp.uniform Bool }
    let A : FOQromAdversary Unit Unit Unit (FOQromResp Unit Bool) Unit Bool :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH () ch.ct, (0 : FOQromResp Unit Bool), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch => {(FOQromQuery.hashH () ch.ct, FOQromResp.respH ch.key, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) = 1 / 2 := by
  intro S A
  have h := advantage_foQrom_singletonMsg S (by simp [S])
  norm_num [Fintype.card_bool] at h
  exact h

end FailureWitnesses

end Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
