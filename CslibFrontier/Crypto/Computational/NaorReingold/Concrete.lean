/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.NaorReingold.PRF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation
import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security and Overhead Bounds for the Naor–Reingold PRF

Quantitative `(t, q, ε)` DDH-to-Naor–Reingold PRF security bounds, native `MultiTapePTM`
overhead bounds on `ComputesOracleInTime` / `ComputesInTimeOn`, finite-control asymptotic recovery
from `WithinDDHControl` and `WithinDistinguisherControl`, non-vacuous `< 1` parameter regimes, and
certified `IsOraclePPT` sharpness / necessity witnesses complementing
`CslibFrontier.Crypto.Computational.NaorReingold.Security` and
`CslibFrontier.Crypto.Computational.NaorReingold.PRF` ([NaorReingold2004], Section 4.1,
Theorems 4.1 & 4.3; [BonehShoup2023], Exercises 10.4 & 10.11).

## Main definitions

* **Concrete error terms:** `nrDDHSamplingTerm`, `nrGroupWordConcreteError`,
  `nrGroupProbConcreteError`, `nrHashedLHLTerm`, `nrHashedWordConcreteError`,
  `nrHashedProbConcreteError`, and `nrSeededConcreteError`.
* **Clocked DDH runners and distinguishers:** `naorReingoldHashedToDDHDistinguisher`,
  `naorReingoldClockedDDHRunner`, `naorReingoldMachineToDDHDistinguisher`,
  `naorReingoldHashedClockedDDHRunner`, and `naorReingoldHashedMachineToDDHDistinguisher`.
* **Concrete counterexample distinguishers:** `nrImageScanDistinguisher` and
  `nrDDHTupleDistinguisher`.

## Main results

* **Quantitative advantage bounds:** `advantage_naorReingoldWordGame_concrete_le`,
  `advantage_naorReingoldProbGame_concrete_le`, `advantage_naorReingoldHashedWordGame_concrete_le`,
  `advantage_naorReingoldHashedProbGame_concrete_le`, and
  `advantage_naorReingoldSeededPRF_concrete_le`.
* **Native machine overhead and unpacked concrete reductions:**
  `exists_naorReingoldFixedBudgetDDH_of_computesOracleInTime`,
  `exists_naorReingoldUniformDDH_of_computesOracleInTime`, and
  `exists_naorReingoldHashedUniformDDH_of_computesOracleInTime`.
* **Finite-control asymptotic recovery:** `pseudorandomFunction_naorReingoldSeeded_of_concrete`.
* **Sharpness and refutation witnesses:**
  `not_indistinguishableWithin_naorReingoldHashed_of_small_order` and
  `not_indistinguishableWithin_naorReingoldWordGame_const`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11 (Exercises 10.4 and 10.11, pp. 424–426; locators not
  checked).
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.1 (Constructions 4.1 & 4.2, Theorems 4.1 & 4.3;
  locators not checked).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Game _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local fun_prop] isPPTOn_naorReingoldFrontierOracle

variable (F : PrimeOrderGroupFamily)

/-! ### 1. Concrete Error Terms and Quantitative Advantage Bounds -/

section ConcreteErrors

/-- Modular-reduction sampling slack incurred when simulating `inLen` binary inputs and `Q`
oracle queries using descriptors of encoded length at least `descLen` at security parameter `n`. -/
@[expose] noncomputable def nrDDHSamplingTerm (inLen Q descLen n : ℕ) : ℝ≥0 :=
  ((inLen + 2 * Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + descLen)

/-- Concrete DDH-to-group-Naor–Reingold PRF error surface for exact uniform `ZMod (F.order d)`
exponents, making explicit the hybrid guess loss `dyadicSize inLen`. -/
@[expose] noncomputable def nrGroupWordConcreteError (inLen : ℕ)
    (εDDH εSample εOrder : ℝ≥0) : ℝ≥0 :=
  (dyadicSize inLen : ℝ≥0) * (εDDH + 2 * εSample + εOrder)

/-- Concrete DDH-to-group-Naor–Reingold PRF error surface for `sampleNaorReingoldExp`-sampled
exponents (`naorReingoldProbRealGame` vs. `naorReingoldWordIdealGame`). -/
@[expose] noncomputable def nrGroupProbConcreteError (inLen n : ℕ)
    (εDDH εSample εOrder : ℝ≥0) : ℝ≥0 :=
  nrGroupWordConcreteError inLen εDDH εSample εOrder + ((inLen + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Leftover Hash Lemma error term for `Q` oracle queries of output length `outLen` in groups of
order at least `qMin`. -/
@[expose] noncomputable def nrHashedLHLTerm (Q outLen qMin : ℕ) : ℝ≥0 :=
  (Q : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ outLen / (qMin : ℝ≥0)) / 2)

/-- Concrete DDH-to-hashed-Naor–Reingold PRF error surface for uniform exponents
(`naorReingoldHashedRealGame` vs. `naorReingoldHashedIdealGame`). -/
@[expose] noncomputable def nrHashedWordConcreteError (inLen outLen Q qMin : ℕ)
    (εDDH εSample : ℝ≥0) : ℝ≥0 :=
  nrGroupWordConcreteError inLen εDDH εSample (1 / (qMin : ℝ≥0)) + nrHashedLHLTerm Q outLen qMin

/-- Concrete DDH-to-hashed-Naor–Reingold PRF error surface for sampled exponents
(`naorReingoldHashedProbRealGame` vs. `naorReingoldHashedIdealGame`). -/
@[expose] noncomputable def nrHashedProbConcreteError (inLen outLen Q qMin n : ℕ)
    (εDDH εSample : ℝ≥0) : ℝ≥0 :=
  nrGroupProbConcreteError inLen n εDDH εSample (1 / (qMin : ℝ≥0)) +
    nrHashedLHLTerm Q outLen qMin

/-- Concrete `(PRG + DDH)` error surface for `naorReingoldSeededPRF` at input/output length `n`. -/
@[expose] noncomputable def nrSeededConcreteError (n Q qMin : ℕ)
    (εPRG εDDH εSample : ℝ≥0) : ℝ≥0 :=
  εPRG + ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
    nrHashedWordConcreteError n n Q qMin εDDH εSample

private theorem expected_inv_order_le_of_le (setup : ℕ → PMF F.Desc) (n qMin : ℕ)
    (hq0 : 0 < qMin) (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / (qMin : ℝ≥0) := by
  have hle : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹) ≤ (qMin : ℝ≥0∞)⁻¹ :=
    Probability.PMF.tsum_mul_le_of_support (setup n) fun d hd =>
      ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hq d hd))
  have hnn : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹) ≤ ↑(1 / (qMin : ℝ≥0)) := by
    simpa [one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hq0.ne')] using hle
  ennreal_to_nnreal at hnn
  exact hnn

/-- Query-bound monotonicity for `nrDDHSamplingTerm` against descriptor lengths `≥ descMin`. -/
private theorem nrDDHSamplingTerm_le {inLen Q Q' descMin descLen n : ℕ}
    (hQ : Q ≤ Q') (hdesc : descMin ≤ descLen) :
    nrDDHSamplingTerm inLen Q descLen n ≤ nrDDHSamplingTerm inLen Q' descMin n := by
  unfold nrDDHSamplingTerm
  refine div_le_div₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left 2 hQ) inLen)
    (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hdesc n))

end ConcreteErrors

section ConcreteAdvantage

/-- **Concrete DDH-to-group-Naor–Reingold PRF bound (uniform exponents).** -/
theorem advantage_naorReingoldWordGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n Q descMin qMin : ℕ)
    (hq0 : 0 < qMin)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      nrGroupWordConcreteError (inLen n)
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n)
        (1 / (qMin : ℝ≥0)) := by
  have hbase := F.advantage_naorReingoldWordGame_le setup inLen adversary n (fun _ => Q) hQ
    (fun d hd => nrDDHSamplingTerm_le le_rfl (hdesc d hd))
  refine hbase.trans ?_
  unfold nrGroupWordConcreteError
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (F.expected_inv_order_le_of_le setup n qMin hq0 hq))
    (Nat.cast_nonneg _)

/-- **Concrete DDH-to-group-Naor–Reingold PRF bound (sampled exponents).** -/
theorem advantage_naorReingoldProbGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n Q descMin qMin : ℕ)
    (hq0 : 0 < qMin)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      nrGroupProbConcreteError (inLen n) n
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n)
        (1 / (qMin : ℝ≥0)) := by
  unfold nrGroupProbConcreteError
  game_trans using
    [F.advantage_naorReingoldProbRealGame_wordRealGame_le setup inLen adversary n,
      F.advantage_naorReingoldWordGame_concrete_le setup inLen adversary n Q descMin qMin hq0 hq
        hdesc hQ]

/-- Explicit single-challenge DDH distinguisher on `F` built from a hashed Naor–Reingold
adversary by sampling the linear-hash seed and running
`F.withSeed.naorReingoldDescToDDHDistinguisher` on `F.hashedAdvGroup`. -/
@[expose] noncomputable def naorReingoldHashedToDDHDistinguisher
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (adversary : OracleDistinguisher) : F.DDHDistinguisher :=
  F.seededDDHDistinguisher (F.linearHashSeedLen outLen bound)
    (F.withSeed.naorReingoldDescToDDHDistinguisher inLen
      (F.hashedAdvGroup inLen outLen bound adversary))

/-- Uniform strict PPT preservation for `naorReingoldHashedToDDHDistinguisher`. -/
theorem isPPT_naorReingoldHashedToDDHDistinguisher {inLen outLen : ℕ → ℕ}
    {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary).IsPPT := by
  refine F.isPPT_seededDDHDistinguisher
    (F.computableInPolyTime_linearHashSeedLen houtLen hbound) ?_
  exact F.withSeed.isPPT_naorReingoldDescToDDHDistinguisher hinLen
    (F.isOraclePPTOn_hashedAdvGroup hinLen houtLen hbound hadversary)

private theorem withSeed_encDesc_length_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (seed : List Bool) :
    (F.encDesc d).length ≤ (F.withSeed.encDesc (d, seed)).length := by
  change (F.encDesc d).length ≤ (encProd F.encDesc encBits (d, seed)).length
  enc_len

/-- **Concrete DDH-to-hashed-Naor–Reingold PRF bound (uniform exponents).** -/
theorem advantage_naorReingoldHashedWordGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n Q descMin qMin : ℕ) (hq0 : 0 < qMin)
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ seed : BitString (outLen n * (2 * bound d + 1)),
        (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
      nrHashedWordConcreteError (inLen n) (outLen n) Q qMin
        (Game.advantage
          (F.ddhRealGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n)
          (F.ddhRandomGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n) := by
  let sSetup := F.seededSetup setup (F.linearHashSeedLen outLen bound)
  have hQ' : ∀ ds ∈ (sSetup n).support,
      (adversary n (F.withSeed.encDesc ds)).IsQueryBounded Q := by
    intro ds hds
    dsimp only [sSetup, seededSetup, linearHashSeedLen] at hds
    supp_cases hds with ⟨d, hd, seed, hseed_len, heq⟩
    subst heq
    have hseed_unif : seed.length = outLen n * (2 * bound d + 1) :=
      BitString.length_of_mem_support_uniformList hseed_len
    have hq_d := hQ d hd (BitString.ofList (outLen n * (2 * bound d + 1)) seed)
    rwa [BitString.ofFn_ofList hseed_unif] at hq_d
  have hdesc' : ∀ ds ∈ (sSetup n).support,
      ((inLen n + 2 * Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + (F.withSeed.encDesc ds).length) ≤
        nrDDHSamplingTerm (inLen n) Q descMin n := by
    intro ds hds
    dsimp only [sSetup, seededSetup] at hds
    supp_cases hds with ⟨d, hd, _, _, heq⟩
    subst heq
    exact nrDDHSamplingTerm_le le_rfl ((hdesc d hd).trans (withSeed_encDesc_length_ge F d _))
  have hord :
      (∑' ds, sSetup n ds * (F.withSeed.order ds : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / (qMin : ℝ≥0) := by
    refine F.withSeed.expected_inv_order_le_of_le sSetup n qMin hq0 fun ds hds => ?_
    dsimp only [sSetup, seededSetup] at hds
    supp_cases hds with ⟨d, hd, _, _, heq⟩
    subst heq
    exact hq d hd
  have hgroup : Game.advantage
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedGroupIdealGame setup inLen outLen bound adversary n) ≤
      nrGroupWordConcreteError (inLen n)
        (Game.advantage
          (F.ddhRealGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n)
          (F.ddhRandomGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n)
        (1 / (qMin : ℝ≥0)) := by
    refine (F.advantage_naorReingoldHashedReal_groupIdeal_le setup inLen outLen bound adversary n
      (fun _ => Q) hbound hQ' hdesc').trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hord) (Nat.cast_nonneg _)
  have hlhl := F.advantage_naorReingoldHashedIdeal_le setup inLen outLen bound adversary n Q qMin
    hq0 hbound hq hQ
  unfold nrHashedWordConcreteError nrHashedLHLTerm
  game_trans using [hgroup, hlhl]

/-- **Concrete DDH-to-hashed-Naor–Reingold PRF bound (sampled exponents).** -/
theorem advantage_naorReingoldHashedProbGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n Q descMin qMin : ℕ) (hq0 : 0 < qMin)
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ seed : BitString (outLen n * (2 * bound d + 1)),
        (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
      nrHashedProbConcreteError (inLen n) (outLen n) Q qMin n
        (Game.advantage
          (F.ddhRealGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n)
          (F.ddhRandomGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n) := by
  unfold nrHashedProbConcreteError nrGroupProbConcreteError
  have h1 := F.advantage_naorReingoldHashedProbRealGame_hashedRealGame_le
    setup inLen outLen bound adversary n
  have h2 := F.advantage_naorReingoldHashedWordGame_concrete_le setup inLen outLen bound adversary
    n Q descMin qMin hq0 hbound hq hdesc hQ
  simp only [nrHashedWordConcreteError] at h2
  game_trans using [h1, h2]

/-- **Concrete `(PRG + DDH)` security bound for `naorReingoldSeededPRF`.** -/
theorem advantage_naorReingoldSeededPRF_concrete_le (desc : ℕ → F.Desc)
    (bound : F.Desc → ℕ) (expWidth targetLen : ℕ → ℕ) (expand : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n Q descMin qMin : ℕ) (hq0 : 0 < qMin)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hq : qMin ≤ F.order (desc n)) (hdesc : descMin ≤ (F.encDesc (desc n)).length)
    (hexp : (F.order (desc n)).size + n ≤ expWidth n)
    (hlen : expWidth n + (n * expWidth n + n * (2 * bound (desc n) + 1)) ≤ targetLen n)
    (hQ : (adversary n []).IsQueryBounded Q) :
    Game.advantage
      ((prfRealGame id (F.naorReingoldSeededPRF desc bound expWidth expand) adversary n).eval)
      ((prfIdealGame id id adversary n).eval) ≤
      nrSeededConcreteError n Q qMin
        (Game.advantage
          (ProbComp.eval
            (prgRealGame expand (F.prfTapeDistinguisher desc bound expWidth adversary) n))
          (ProbComp.eval
            (prgIdealGame targetLen (F.prfTapeDistinguisher desc bound expWidth adversary) n)))
        (Game.advantage
          (F.ddhRealGame (fun k => PMF.pure (desc k))
            (F.naorReingoldHashedToDDHDistinguisher id id bound (fun k _ => adversary k [])) n)
          (F.ddhRandomGame (fun k => PMF.pure (desc k))
            (F.naorReingoldHashedToDDHDistinguisher id id bound (fun k _ => adversary k [])) n))
        (nrDDHSamplingTerm n Q descMin n) := by
  have hprf := F.advantage_naorReingoldSeededPRF_le desc bound expWidth targetLen expand adversary
    n hexp hlen
  have hhashed := F.advantage_naorReingoldHashedWordGame_concrete_le (fun k => PMF.pure (desc k))
    id id bound (fun k _ => adversary k []) n Q descMin qMin hq0
    (fun _ hd x => by supp_cases hd; exact hbound x)
    (fun _ hd => by supp_cases hd; exact hq)
    (fun _ hd => by supp_cases hd; exact hdesc)
    (fun _ _ _ => hQ)
  unfold nrSeededConcreteError
  simp only [id_eq] at hhashed
  exact hprf.trans (add_le_add le_rfl hhashed)

end ConcreteAdvantage

/-! ### 2. Native Machine Overhead (`ComputesOracleInTime` -> `ComputesInTimeOn` /
`WithinDDHControl`) -/

section ConcreteOverhead

private noncomputable def frontierPostOracle (G : PrimeOrderGroupFamily) (inLen : ℕ → ℕ)
    (post : G.DDHInput → List Bool → List Bool) (x : G.DDHInput) (level : ℕ)
    (αs : List ℕ) (query : List Bool) : StateT NaorReingoldCache ProbComp (List Bool) :=
  fun cache =>
    if query.length = inLen x.secParam then do
      let (raw, cache') ← G.naorReingoldFrontierOracle x.secParam (inLen x.secParam) level
        x.groupParameters (G.encode _ x.leftPublic) (G.encode _ x.rightPublic)
        (G.encode _ x.candidateShared) αs query cache
      pure (post x raw, cache')
    else pure ([], cache)

private noncomputable def clockedDDHPostRunner (G : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) (post : G.DDHInput → List Bool → List Bool) :
    ℕ × G.DDHInput → ProbComp Bool :=
  fun p => do
    let m := inLen p.2.secParam
    let level ← ProbComp.sampleDyadicIndex m
    if level < m then do
      let αs ← OracleComp.replicate (m - (level + 1))
        (G.sampleNaorReingoldExp p.2.secParam p.2.groupParameters)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
          (fun request => frontierPostOracle G inLen post p.2 level αs request.2))
        (machine.runOracle p.1
          (encProd encUnary encBits (p.2.secParam, G.encDesc p.2.groupParameters)))).run []
      pure (Decoder.bool.decode res.1)
    else pure false

/-- Explicit clocked DDH runner executing `machine.runOracle clock` directly against
`F.naorReingoldFrontierOracle`, taking `(clock, ⟨n, d, u, v, w⟩)` on input so `prependConst`
supplies constant clocks in linear time. -/
noncomputable def naorReingoldClockedDDHRunner
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) : ℕ × F.DDHInput → ProbComp Bool :=
  clockedDDHPostRunner F machine inLen fun _ raw => raw

/-- Parameterized DDH distinguisher obtained by evaluating `naorReingoldClockedDDHRunner` at step
budget `clock n d`. -/
@[expose] noncomputable def naorReingoldMachineToDDHDistinguisher
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) (clock : ℕ → F.Desc → ℕ) : F.DDHDistinguisher :=
  fun n d u v w =>
    F.naorReingoldClockedDDHRunner machine inLen
      (clock n d, (⟨⟨n, d, u, v⟩, w⟩ : F.DDHInput))

/-- Explicit clocked DDH runner for hashed Naor–Reingold taking
`(clock, F.withSeed.DDHInput)`. -/
noncomputable def naorReingoldHashedClockedDDHRunner
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) : ℕ × F.withSeed.DDHInput → ProbComp Bool :=
  clockedDDHPostRunner F.withSeed machine inLen fun x raw =>
    F.linearHashKDF (fun _ => outLen x.secParam) bound
      (x.groupParameters, raw.take (bound x.groupParameters.1))

/-- `naorReingoldHashedClockedDDHRunner` on `(n, ds, u, v, w)` at step budget `clock n ds`. -/
@[expose] noncomputable def naorReingoldHashedMachineToDDHDistinguisher
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (clock : ℕ → F.withSeed.Desc → ℕ) : F.DDHDistinguisher :=
  F.seededDDHDistinguisher (F.linearHashSeedLen outLen bound)
    (fun n ds u v w =>
      F.naorReingoldHashedClockedDDHRunner machine inLen outLen bound
        (clock n ds, (⟨⟨n, ds, u, v⟩, w⟩ : F.withSeed.DDHInput)))

private abbrev ClockedDDHCaller (G : PrimeOrderGroupFamily) := ((ℕ × G.DDHInput) × ℕ) × List ℕ

private abbrev clockedDDHCallerEnc (G : PrimeOrderGroupFamily) :
    ClockedDDHCaller G ↪ List Bool :=
  encProd (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat)

private theorem isPPTOn_frontierPostOracle (G : PrimeOrderGroupFamily) {inLen : ℕ → ℕ}
    {post : G.DDHInput → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpost : ComputableInPolyTime (fun p : G.DDHInput × List Bool => post p.1 p.2)
      (encProd G.encDDHInput encBits) encBits) :
    IsPPTOn
      (encProd (clockedDDHCallerEnc G)
        (encProd (encProd (encFinEnum Unit) encBits) naorReingoldCacheEncoding))
      (encProd encBits naorReingoldCacheEncoding)
      (fun q => frontierPostOracle G inLen post q.1.1.1.2 q.1.1.2 q.1.2 q.2.1.2 q.2.2) := by
  let E_in := encProd (clockedDDHCallerEnc G)
    (encProd (encProd (encFinEnum Unit) encBits) naorReingoldCacheEncoding)
  have _ : ComputableInPolyTime
      (fun q : ClockedDDHCaller G × (Unit × List Bool) × NaorReingoldCache =>
        inLen q.1.1.1.2.secParam) E_in encUnary := hinLen.comp (by fun_prop)
  have _ : ComputableInPolyTime
      (fun p : (ClockedDDHCaller G × (Unit × List Bool) × NaorReingoldCache) ×
          (List Bool × NaorReingoldCache) =>
        post p.1.1.1.1.2 p.2.1)
      (encProd E_in (encProd encBits naorReingoldCacheEncoding)) encBits :=
    hpost.comp (by fun_prop : ComputableInPolyTime
      (fun p : (ClockedDDHCaller G × (Unit × List Bool) × NaorReingoldCache) ×
          (List Bool × NaorReingoldCache) => (p.1.1.1.1.2, p.2.1))
      (encProd E_in (encProd encBits naorReingoldCacheEncoding))
      (encProd G.encDDHInput encBits))
  realize_ppt [frontierPostOracle]

private theorem frontierPostOracle_preserve (G : PrimeOrderGroupFamily) (inLen : ℕ → ℕ)
    (post : G.DDHInput → List Bool → List Bool) {cE eE cPost dPost : ℕ}
    (hE : ∀ (d : G.Desc) (x : G.Carrier d),
      (G.encode d x).length ≤ cE * ((G.encDesc d).length + 1) ^ eE)
    (hpost_len : ∀ x raw,
      raw.length ≤ cE * ((G.encDesc x.groupParameters).length + 1) ^ eE →
        (post x raw).length ≤ cPost * ((G.encDDHInput x).length + 1) ^ dPost)
    (caller : ClockedDDHCaller G) (req : Unit × List Bool) (cache : NaorReingoldCache)
    (res : List Bool × NaorReingoldCache)
    (hcache : ∀ entry ∈ cache,
      ∃ x₁ x₂ : G.Carrier caller.1.1.2.groupParameters,
        entry.2 = (G.encode _ x₁, G.encode _ x₂))
    (hres : res ∈ (ProbComp.eval (frontierPostOracle G inLen post
      caller.1.1.2 caller.1.2 caller.2 req.2 cache)).support) :
    (∀ entry ∈ res.2,
      ∃ x₁ x₂ : G.Carrier caller.1.1.2.groupParameters,
        entry.2 = (G.encode _ x₁, G.encode _ x₂)) ∧
      res.1.length ≤ 4 * req.2.length +
        6 * (cE * ((clockedDDHCallerEnc G caller).length + 1) ^ eE) +
        cPost * ((clockedDDHCallerEnc G caller).length + 1) ^ dPost + 7 ∧
      (naorReingoldCacheEncoding res.2).length ≤ (naorReingoldCacheEncoding cache).length +
        (4 * req.2.length + 6 * (cE * ((clockedDDHCallerEnc G caller).length + 1) ^ eE) +
          cPost * ((clockedDDHCallerEnc G caller).length + 1) ^ dPost + 7) := by
  unfold frontierPostOracle at hres
  by_cases hq : req.2.length = inLen caller.1.1.2.secParam
  · simp only [hq, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hres
    supp_cases hres with ⟨⟨raw, cache'⟩, hfront, rfl⟩
    let x := caller.1.1.2
    let d := x.groupParameters
    obtain ⟨hcache', hraw_len, hgrowth⟩ := G.naorReingoldFrontierOracle_preserve hE
      x.secParam (inLen x.secParam) caller.1.2 d x.leftPublic x.rightPublic x.candidateShared
      caller.2 req.2 cache (raw, cache') hcache hfront
    have hddh_le : (G.encDDHInput x).length ≤ (clockedDDHCallerEnc G caller).length := by
      dsimp only [x]; enc_len
    have hdesc_le : (G.encDesc d).length ≤ (G.encDDHInput x).length := by
      dsimp only [d]; rw [G.encDDHInput_apply]; enc_len
    have hp_le := Nat.mul_le_mul_left cPost
      (Nat.pow_le_pow_left (Nat.add_le_add_right hddh_le 1) dPost)
    have he_le := Nat.mul_le_mul_left cE
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hdesc_le.trans hddh_le) 1) eE)
    exact ⟨hcache', (hpost_len _ _ hraw_len).trans (by omega), hgrowth.trans (by omega)⟩
  · simp only [hq, ↓reduceIte, ProbComp.eval_pure] at hres
    supp_cases hres
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

private theorem isPPTOn_clockedDDHPostRunner (G : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Unit)
    {inLen : ℕ → ℕ} {post : G.DDHInput → List Bool → List Bool} {cPost dPost : ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpost : ComputableInPolyTime (fun p : G.DDHInput × List Bool => post p.1 p.2)
      (encProd G.encDDHInput encBits) encBits)
    (hpost_len : ∃ cE eE,
      (∀ (d : G.Desc) (x : G.Carrier d),
        (G.encode d x).length ≤ cE * ((G.encDesc d).length + 1) ^ eE) ∧
      ∀ x raw, raw.length ≤ cE * ((G.encDesc x.groupParameters).length + 1) ^ eE →
        (post x raw).length ≤ cPost * ((G.encDDHInput x).length + 1) ^ dPost) :
    IsPPTOn (encProd encUnary G.encDDHInput) encBool
      (clockedDDHPostRunner G machine inLen post) := by
  obtain ⟨cE, eE, hE, hpost_b⟩ := hpost_len
  let resPoly (L : ℕ) : ℕ := 4 * L + 6 * (cE * (L + 1) ^ eE) + cPost * (L + 1) ^ dPost + 7
  have hres : PolynomiallyBounded resPoly := by dsimp only [resPoly]; fun_prop
  have hword : ComputableInPolyTime
      (fun a : ClockedDDHCaller G =>
        encProd encUnary encBits (a.1.1.2.secParam, G.encDesc a.1.1.2.groupParameters))
      (clockedDDHCallerEnc G) encBits :=
    ComputableInPolyTime.of_enc_eq (by fun_prop) (fun _ => rfl)
  have hcount : ComputableInPolyTime (fun a : ClockedDDHCaller G => a.1.1.1)
      (clockedDDHCallerEnc G) encUnary := by fun_prop
  have hloop := ((OpenOracleSimulation.isOraclePPTOn_run (External := Empty)
      (handler := fun a req st =>
        ProbOracleComp.sample (frontierPostOracle G inLen post a.1.1.2 a.1.2 a.2 req.2 st))
      machine hword hcount (isPPTOn_frontierPostOracle G hinLen hpost).isOraclePPTOn
      (ComputableInPolyTime.const ([] : NaorReingoldCache))
      (fun a cache => ∀ entry ∈ cache,
        ∃ x₁ x₂ : G.Carrier a.1.1.2.groupParameters, entry.2 = (G.encode _ x₁, G.encode _ x₂))
      (fun _ _ hmem => by simp at hmem) hres fun a req st hinv res hres' => by
        have h := frontierPostOracle_preserve G inLen post hE hpost_b a req st res hinv
          ((ProbOracleComp.support_sample _).subset hres')
        exact ⟨h.1, h.2.1.trans (by dsimp only [resPoly]; gcongr <;> omega),
          h.2.2.trans (Nat.add_le_add_left (by dsimp only [resPoly]; gcongr <;> omega) _)⟩).congr
      fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn
  have _ := hinLen
  realize_ppt [clockedDDHPostRunner]

/-- `naorReingoldClockedDDHRunner` is uniform strict PPT on `(ℕ × F.DDHInput)`, with machine
architecture depending only on `(F, inLen, machine)`. -/
theorem isPPTOn_naorReingoldClockedDDHRunner {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    IsPPTOn (encProd encUnary F.encDDHInput) encBool
      (F.naorReingoldClockedDDHRunner machine inLen) := by
  obtain ⟨cE, eE, hE⟩ := F.exists_length_encode_le
  exact isPPTOn_clockedDDHPostRunner F machine (post := fun _ raw => raw)
    (cPost := cE) (dPost := eE) hinLen (by fun_prop) ⟨cE, eE, hE, fun x raw h => h.trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by rw [F.encDDHInput_apply]; enc_len) eE))⟩

/-- `naorReingoldHashedClockedDDHRunner` is uniform strict PPT on `(ℕ × F.withSeed.DDHInput)`,
with machine architecture depending only on `(F, inLen, outLen, bound, machine)`. -/
theorem isPPTOn_naorReingoldHashedClockedDDHRunner {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary) :
    IsPPTOn (encProd encUnary F.withSeed.encDDHInput) encBool
      (F.naorReingoldHashedClockedDDHRunner machine inLen outLen bound) := by
  let post : F.withSeed.DDHInput → List Bool → List Bool := fun x raw =>
    F.linearHashKDF (fun _ => outLen x.secParam) bound
      (x.groupParameters, raw.take (bound x.groupParameters.1))
  have hpost : ComputableInPolyTime (fun p : F.withSeed.DDHInput × List Bool => post p.1 p.2)
      (encProd F.withSeed.encDDHInput encBits) encBits := by
    have enc_eq : F.withSeed.encDesc = encProd F.encDesc encBits := rfl
    have hds : ComputableInPolyTime
        (fun p : F.withSeed.DDHInput × List Bool => p.1.groupParameters)
        (encProd F.withSeed.encDDHInput encBits) (encProd F.encDesc encBits) :=
      enc_eq ▸ (by fun_prop : ComputableInPolyTime _ (encProd F.withSeed.encDDHInput encBits)
        F.withSeed.encDesc)
    have _ := hinLen; have _ := houtLen; have _ := hbound
    have hbd := hbound.comp hds.fst'
    have hseed := hds.snd'
    realize_ppt [post, linearHashKDF]
  obtain ⟨cE, eE, hE⟩ := F.withSeed.exists_length_encode_le
  obtain ⟨co, do_, ho⟩ := houtLen.polyBounded_length.exists_le
  exact isPPTOn_clockedDDHPostRunner F.withSeed machine (post := post) (cPost := co)
    (dPost := do_) hinLen hpost ⟨cE, eE, hE, fun x raw _ => by
      dsimp only [post]
      rw [F.length_linearHashKDF]
      have ho' := ho x.secParam
      simp only [encUnary_apply, List.length_replicate] at ho'
      exact ho'.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left
        (by rw [F.withSeed.encDDHInput_apply]; enc_len) do_))⟩

private theorem eval_clockedDDHPostRunner_eq (G : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) (post : G.DDHInput → List Bool → List Bool)
    (clock T : ℕ) (n : ℕ) (d : G.Desc) (u v w : G.Carrier d)
    (origAdv targetAdv : FunctionOracleComp Unit Bool)
    (hT : ∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> origAdv) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle T (encProd encUnary encBits (n, G.encDesc d))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom T
            (machine.initialConfig (encProd encUnary encBits (n, G.encDesc d)))) s).support,
        final.1.tapes.state = none)
    (hle : T ≤ clock)
    (hinterp : ∀ level αs,
      ProbOracleComp.runWith
        (fun req st => ProbComp.eval
          (frontierPostOracle G inLen post ⟨⟨n, d, u, v⟩, w⟩ level αs req.2 st))
        origAdv [] =
      ProbOracleComp.runWith
        (fun req st => ProbComp.eval
          (G.naorReingoldFrontierOracle n (inLen n) level d
            (G.encode d u) (G.encode d v) (G.encode d w) αs req.2 st))
        targetAdv []) :
    ProbComp.eval
        (clockedDDHPostRunner G machine inLen post (clock, (⟨⟨n, d, u, v⟩, w⟩ : G.DDHInput))) =
      ProbComp.eval
        (G.naorReingoldDescToDDHDistinguisher inLen (fun _ _ => targetAdv) n d u v w) := by
  simp only [clockedDDHPostRunner, naorReingoldDescToDDHDistinguisher, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun level => ?_)
  split_ifs
  · simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun αs => ?_)
    simp only [ProbComp.eval_pure, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    let oracle : Unit × List Bool → StateT NaorReingoldCache PMF (List Bool) :=
      fun req st => ProbComp.eval
        (frontierPostOracle G inLen post ⟨⟨n, d, u, v⟩, w⟩ level αs req.2 st)
    obtain ⟨hlaw, hhalt⟩ := hT NaorReingoldCache oracle []
    have hpad : ProbOracleComp.runWith oracle (machine.runOracle clock
          (encProd encUnary encBits (n, G.encDesc d))) [] =
        ProbOracleComp.runWith oracle (machine.runOracle T
          (encProd encUnary encBits (n, G.encDesc d))) [] := by
      rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ hle [] hhalt]
    rw [hpad, ← hlaw, ProbOracleComp.runWith_map, PMF.bind_map, hinterp level αs,
      ← PMF.monad_map_eq_map, ← bind_pure_comp]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, Prod.map_fst,
      Decoder.bool.decode_enc]
  · rfl

/-- Exact distributional equivalence between `naorReingoldMachineToDDHDistinguisher` (at any
halting clock `T ≤ clock`) and `F.naorReingoldToDDHDistinguisher`. -/
theorem eval_naorReingoldMachineToDDHDistinguisher_eq
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) (clock : ℕ → F.Desc → ℕ) (adversary : OracleDistinguisher)
    (T : ℕ → ℕ → ℕ) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (hT : ∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> adversary n (F.encDesc d)) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (T n (F.encDesc d).length)
            (encProd encUnary encBits (n, F.encDesc d))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (T n (F.encDesc d).length)
            (machine.initialConfig (encProd encUnary encBits (n, F.encDesc d)))) s).support,
        final.1.tapes.state = none)
    (hle : T n (F.encDesc d).length ≤ clock n d) :
    ProbComp.eval (F.naorReingoldMachineToDDHDistinguisher machine inLen clock n d u v w) =
      ProbComp.eval (F.naorReingoldToDDHDistinguisher inLen adversary n d u v w) := by
  refine eval_clockedDDHPostRunner_eq F machine inLen (fun _ raw => raw)
    (clock n d) (T n (F.encDesc d).length) n d u v w
    (adversary n (F.encDesc d)) (adversary n (F.encDesc d)) hT hle fun level αs => ?_
  congr 1; funext req st
  by_cases hq : req.2.length = inLen n
  · simp [frontierPostOracle, naorReingoldFrontierOracle, hq, Prod.mk.eta]
  · simp [frontierPostOracle, naorReingoldFrontierOracle, hq]

/-- Exact distributional equivalence between `naorReingoldHashedMachineToDDHDistinguisher` (at any
halting clock `T ≤ clock` for support seeds) and `F.naorReingoldHashedToDDHDistinguisher`. -/
theorem eval_naorReingoldHashedMachineToDDHDistinguisher_eq
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (clock : ℕ → F.withSeed.Desc → ℕ)
    (adversary : OracleDistinguisher) (T : ℕ → ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (hT : ∀ (ds : F.withSeed.Desc) (_ : ds.1 = d) (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> adversary n (F.withSeed.encDesc ds)) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (T n (F.withSeed.encDesc ds).length)
            (encProd encUnary encBits (n, F.withSeed.encDesc ds))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (T n (F.withSeed.encDesc ds).length)
            (machine.initialConfig
              (encProd encUnary encBits (n, F.withSeed.encDesc ds)))) s).support,
        final.1.tapes.state = none)
    (hle : ∀ ds : F.withSeed.Desc, ds.1 = d →
      ds.2.length = F.linearHashSeedLen outLen bound n d →
        T n (F.withSeed.encDesc ds).length ≤ clock n ds) :
    ProbComp.eval
        (F.naorReingoldHashedMachineToDDHDistinguisher machine inLen outLen bound clock n d u v w) =
      ProbComp.eval
        (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary n d u v w) := by
  simp only [naorReingoldHashedMachineToDDHDistinguisher, naorReingoldHashedToDDHDistinguisher,
    seededDDHDistinguisher, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
  rw [BitString.eval_sampleList] at hseed
  have hseed_len : seed.length = F.linearHashSeedLen outLen bound n d :=
    BitString.length_of_mem_support_uniformList hseed
  let ds : F.withSeed.Desc := (d, seed)
  refine eval_clockedDDHPostRunner_eq F.withSeed machine inLen
    (fun x raw => F.linearHashKDF (fun _ => outLen x.secParam) bound
      (x.groupParameters, raw.take (bound x.groupParameters.1)))
    (clock n ds) (T n (F.withSeed.encDesc ds).length) n ds u v w
    (adversary n (F.withSeed.encDesc ds)) (F.hashedAdvGroup inLen outLen bound adversary n ds)
    (hT ds rfl) (hle ds rfl hseed_len) fun level αs => ?_
  rw [← ProbOracleComp.eval_run_interpret_eq_runWith,
    ← ProbOracleComp.eval_run_interpret_eq_runWith]
  congr 2
  unfold hashedAdvGroup
  rw [OracleComp.interpret_interpret]
  congr 1; funext q
  cases q with
  | inl r =>
    simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
  | inr req =>
    funext st
    dsimp only [ds, OracleComp.sumHandler, Function.comp_apply, frontierPostOracle]
    by_cases hq : req.2.length = inLen n
    · simp only [hq, ↓reduceIte]
      have hmap : ∀ (f : List Bool → List Bool)
          (x : StateT NaorReingoldCache ProbComp (List Bool)),
          (f <$> x) st = (fun a => (f a.1, a.2)) <$> x st := fun f x => StateT.run_map f x st
      simp [hmap]
    · simp [hq]; rfl

private theorem ddhGame_eq_of_eval_eq (setup : ℕ → PMF F.Desc)
    {d1 d2 : F.DDHDistinguisher} (n : ℕ)
    (heval : ∀ d ∈ (setup n).support, ∀ u v w,
      ProbComp.eval (d1 n d u v w) = ProbComp.eval (d2 n d u v w)) :
    Game.advantage (F.ddhRealGame setup d1 n) (F.ddhRandomGame setup d1 n) =
      Game.advantage (F.ddhRealGame setup d2 n) (F.ddhRandomGame setup d2 n) := by
  have hr : F.ddhRealGame setup d1 n = F.ddhRealGame setup d2 n := by
    simp only [ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ =>
      heval d hd (a • F.generator d) (b • F.generator d) ((a * b) • F.generator d)
  have hl : F.ddhRandomGame setup d1 n = F.ddhRandomGame setup d2 n := by
    simp only [ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ =>
      heval d hd (a • F.generator d) (b • F.generator d) (c • F.generator d)
  rw [hr, hl]

/-- **Fixed-budget unpacked concrete `(t, q, ε)` DDH reduction from `ComputesOracleInTime`:**
given any fixed-machine oracle adversary `ComputesOracleInTime encBool T adversary`, there exist
a single finite-control `machine`, uniform clocked-runner polynomial constants `(C, D)` for
`F.naorReingoldClockedDDHRunner machine inLen`
(`ComputesInTimeOn (encProd encUnary F.encDDHInput)`),
and parameter- and budget-independent constants `(C₀, D₀)` such that at any security parameter `n`
and step cap `B` bounding `T` on `(setup n).support`, the named fixed-budget distinguisher
`ddh := F.naorReingoldMachineToDDHDistinguisher machine inLen (fun _ _ => B)` runs in time
`C₀ * (|F.encDDHInput x| + B + 1) ^ D₀` (`ComputesInTimeOn F.encDDHInput`, where `prependConst`
supplies `B` without capping control-state count independently of `B`) and upper-bounds the
`naorReingoldProbRealGame` advantage via `nrGroupProbConcreteError`. -/
theorem exists_naorReingoldFixedBudgetDDH_of_computesOracleInTime
    (setup : ℕ → PMF F.Desc) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {T : ℕ → ℕ → ℕ} {adversary : OracleDistinguisher}
    (hadv : ComputesOracleInTime encBool T adversary) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Unit) (C D C₀ D₀ : ℕ),
      ComputesInTimeOn (encProd encUnary F.encDDHInput) encBool
        (fun p => C * ((encProd encUnary F.encDDHInput p).length + 1) ^ D)
        (F.naorReingoldClockedDDHRunner machine inLen) ∧
      ∀ (n B Q descMin qMin : ℕ), 0 < qMin →
        (∀ d ∈ (setup n).support, qMin ≤ F.order d) →
        (∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length) →
        (∀ d ∈ (setup n).support, T n (F.encDesc d).length ≤ B) →
        (∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) →
        let ddh := F.naorReingoldMachineToDDHDistinguisher machine inLen (fun _ _ => B)
        ComputesInTimeOn F.encDDHInput encBool
          (fun x => C₀ * ((F.encDDHInput x).length + B + 1) ^ D₀)
          (fun x =>
            ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
        Game.advantage
          (F.naorReingoldProbRealGame setup inLen adversary n)
          (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
          nrGroupProbConcreteError (inLen n) n
            (Game.advantage (F.ddhRealGame setup ddh n) (F.ddhRandomGame setup ddh n))
            (nrDDHSamplingTerm (inLen n) Q descMin n) (1 / (qMin : ℝ≥0)) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hadv
  let _ := hfin
  obtain ⟨t, ht, hcomp0⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (F.isPPTOn_naorReingoldClockedDDHRunner machine hinLen)
  obtain ⟨C, D, hCD⟩ := ht.exists_le
  have hcomp := hcomp0.mono hCD
  refine ⟨k, Control, hfin, machine, C, D, 28 + C * 2 ^ D, max 1 D, hcomp,
    fun n B Q descMin qMin hq0 hq hdesc hB hQ => ?_⟩
  let ddh := F.naorReingoldMachineToDDHDistinguisher machine inLen (fun _ _ => B)
  refine ⟨?_, ?_⟩
  · have hprep := ComputesInTimeOn.prependConst encUnary F.encDDHInput B
    have hbind := hprep.bind hcomp
      (t₂' := fun x => C * (2 * ((F.encDDHInput x).length + B + 1)) ^ D)
      fun x p hp => by
        supp_cases hp
        refine Nat.mul_le_mul_left C (Nat.pow_le_pow_left ?_ D)
        have hBlen : (encUnary B).length = B := by simp [encUnary_apply]
        enc_len
    have hmono : ComputesInTimeOn F.encDDHInput encBool
        (fun x => (28 + C * 2 ^ D) * ((F.encDDHInput x).length + B + 1) ^ max 1 D)
        (fun x => do let p ← pure (B, x); F.naorReingoldClockedDDHRunner machine inLen p) := by
      refine hbind.mono fun x => ?_
      have hlin : (F.encDDHInput x).length + B + 1 ≤
          ((F.encDDHInput x).length + B + 1) ^ max 1 D := by
        simpa only [pow_one] using Nat.pow_le_pow_right
          (by omega : 0 < (F.encDDHInput x).length + B + 1) (le_max_left 1 D)
      have hpow : ((F.encDDHInput x).length + B + 1) ^ D ≤
          ((F.encDDHInput x).length + B + 1) ^ max 1 D :=
        Nat.pow_le_pow_right (by omega) (le_max_right 1 D)
      calc 2 * (2 * (2 * (encUnary B).length + 3) + 2 + (2 * (F.encDDHInput x).length + 4)) +
            C * (2 * ((F.encDDHInput x).length + B + 1)) ^ D + 4
          = 8 * B + 4 * (F.encDDHInput x).length + 28 +
            C * 2 ^ D * ((F.encDDHInput x).length + B + 1) ^ D := by
              rw [show (2 * ((F.encDDHInput x).length + B + 1)) ^ D =
                2 ^ D * ((F.encDDHInput x).length + B + 1) ^ D from mul_pow _ _ D]
              simp only [encUnary_apply, List.length_replicate]
              ring
        _ ≤ 28 * ((F.encDDHInput x).length + B + 1) ^ max 1 D +
            C * 2 ^ D * ((F.encDDHInput x).length + B + 1) ^ max 1 D := by
              refine Nat.add_le_add ?_ (Nat.mul_le_mul_left (C * 2 ^ D) hpow)
              exact (show 8 * B + 4 * (F.encDDHInput x).length + 28 ≤
                28 * ((F.encDDHInput x).length + B + 1) by omega).trans
                (Nat.mul_le_mul_left 28 hlin)
        _ = (28 + C * 2 ^ D) * ((F.encDDHInput x).length + B + 1) ^ max 1 D := by ring
    exact hmono.congr fun x => by
      rcases x with ⟨⟨n, d, u, v⟩, w⟩
      simp only [naorReingoldMachineToDDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
  · have heq := F.ddhGame_eq_of_eval_eq setup n fun d hd u v w =>
      F.eval_naorReingoldMachineToDDHDistinguisher_eq machine inLen (fun _ _ => B) adversary
        T n d u v w (fun State oracle s => hrun (n, F.encDesc d) State oracle s) (hB d hd)
    rw [heq]
    exact F.advantage_naorReingoldProbGame_concrete_le setup inLen adversary n Q descMin qMin
      hq0 hq hdesc hQ

/-- **Uniform polynomial-clocked `(t, q, ε)` DDH reduction from `ComputesOracleInTime`:**
whenever a fixed-machine `ComputesOracleInTime encBool T adversary` is bounded by a
`ComputableInPolyTime` clock envelope `clock`, a single DDH distinguisher `ddh` simultaneously
satisfies `ddh.IsPPT`, `F.WithinDDHControl n prof ddh` for a single `n`-independent `prof`
(`PolynomiallyBounded prof.profile`), an explicit polynomial `ComputesInTimeOn`, and the concrete
`nrGroupProbConcreteError` bound for all `n`. Here `(ddh, prof, C, D)` are existentially quantified
per fixed adversary machine and `clock` (not an adversary-independent overhead map from `T`). -/
theorem exists_naorReingoldUniformDDH_of_computesOracleInTime
    (setup : ℕ → PMF F.Desc) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → F.Desc → ℕ} {adversary : OracleDistinguisher}
    (hadv : ComputesOracleInTime encBool T adversary)
    (hclock_poly : ComputableInPolyTime (fun p : ℕ × F.Desc => clock p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hle : ∀ n, ∀ d ∈ (setup n).support, T n (F.encDesc d).length ≤ clock n d) :
    ∃ (ddh : F.DDHDistinguisher) (prof : ControlTime.ControlProfile) (C D : ℕ),
      ddh.IsPPT ∧ PolynomiallyBounded prof.profile ∧
      (∀ n, F.WithinDDHControl n prof ddh) ∧
      ComputesInTimeOn F.encDDHInput encBool
        (fun x => C * ((F.encDDHInput x).length + 1) ^ D)
        (fun x => ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
      ∀ n Q descMin qMin, 0 < qMin →
        (∀ d ∈ (setup n).support, qMin ≤ F.order d) →
        (∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length) →
        (∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) →
        Game.advantage
          (F.naorReingoldProbRealGame setup inLen adversary n)
          (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
          nrGroupProbConcreteError (inLen n) n
            (Game.advantage (F.ddhRealGame setup ddh n) (F.ddhRandomGame setup ddh n))
            (nrDDHSamplingTerm (inLen n) Q descMin n) (1 / (qMin : ℝ≥0)) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hadv
  let _ := hfin
  let ddh := F.naorReingoldMachineToDDHDistinguisher machine inLen clock
  have hclock_app : ComputableInPolyTime
      (fun x : F.DDHInput => clock x.secParam x.groupParameters) F.encDDHInput encUnary :=
    hclock_poly.comp (by fun_prop : ComputableInPolyTime
      (fun x : F.DDHInput => (x.secParam, x.groupParameters)) F.encDDHInput
      (encProd encUnary F.encDesc))
  have hprep : ComputableInPolyTime (fun x : F.DDHInput => (clock x.secParam x.groupParameters, x))
      F.encDDHInput (encProd encUnary F.encDDHInput) := by fun_prop
  have hppt_on : IsPPTOn F.encDDHInput encBool
      (fun x => ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) :=
    (F.isPPTOn_naorReingoldClockedDDHRunner machine hinLen).preprocess hprep
  have hppt : ddh.IsPPT := hppt_on
  obtain ⟨prof, hprof_poly, hprof_within⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn hppt_on
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt_on
  obtain ⟨C, D, hCD⟩ := ht.exists_le
  refine ⟨ddh, prof, C, D, hppt, hprof_poly, hprof_within, hcomp.mono hCD,
    fun n Q descMin qMin hq0 hq hdesc hQ => ?_⟩
  have heq := F.ddhGame_eq_of_eval_eq setup n fun d hd u v w =>
    F.eval_naorReingoldMachineToDDHDistinguisher_eq machine inLen clock adversary T n d u v w
      (fun State oracle s => hrun (n, F.encDesc d) State oracle s) (hle n d hd)
  rw [heq]
  exact F.advantage_naorReingoldProbGame_concrete_le setup inLen adversary n Q descMin qMin
    hq0 hq hdesc hQ

/-- **Uniform polynomial-clocked `(t, q, ε)` DDH reduction for hashed Naor–Reingold:**
analogous to `exists_naorReingoldUniformDDH_of_computesOracleInTime` for
`naorReingoldHashedProbRealGame` against `naorReingoldHashedIdealGame`. -/
theorem exists_naorReingoldHashedUniformDDH_of_computesOracleInTime
    (setup : ℕ → PMF F.Desc) {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → F.withSeed.Desc → ℕ} {adversary : OracleDistinguisher}
    (hadv : ComputesOracleInTime encBool T adversary)
    (hclock_poly : ComputableInPolyTime (fun p : ℕ × F.withSeed.Desc => clock p.1 p.2)
      (encProd encUnary F.withSeed.encDesc) encUnary)
    (hle : ∀ n ds, ds.1 ∈ (setup n).support →
      ds.2.length = F.linearHashSeedLen outLen bound n ds.1 →
        T n (F.withSeed.encDesc ds).length ≤ clock n ds) :
    ∃ (ddh : F.DDHDistinguisher) (prof : ControlTime.ControlProfile) (C D : ℕ),
      ddh.IsPPT ∧ PolynomiallyBounded prof.profile ∧
      (∀ n, F.WithinDDHControl n prof ddh) ∧
      ComputesInTimeOn F.encDDHInput encBool
        (fun x => C * ((F.encDDHInput x).length + 1) ^ D)
        (fun x => ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
      ∀ n Q descMin qMin, 0 < qMin →
        (∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d) →
        (∀ d ∈ (setup n).support, qMin ≤ F.order d) →
        (∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length) →
        (∀ d ∈ (setup n).support,
          ∀ seed : BitString (outLen n * (2 * bound d + 1)),
            (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) →
        Game.advantage
          (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
          (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
          nrHashedProbConcreteError (inLen n) (outLen n) Q qMin n
            (Game.advantage (F.ddhRealGame setup ddh n) (F.ddhRandomGame setup ddh n))
            (nrDDHSamplingTerm (inLen n) Q descMin n) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hadv
  let _ := hfin
  let ddh := F.naorReingoldHashedMachineToDDHDistinguisher machine inLen outLen bound clock
  have hclock_app : ComputableInPolyTime
      (fun x : F.withSeed.DDHInput => clock x.secParam x.groupParameters)
      F.withSeed.encDDHInput encUnary :=
    hclock_poly.comp (by fun_prop : ComputableInPolyTime
      (fun x : F.withSeed.DDHInput => (x.secParam, x.groupParameters)) F.withSeed.encDDHInput
      (encProd encUnary F.withSeed.encDesc))
  have hprep : ComputableInPolyTime
      (fun x : F.withSeed.DDHInput => (clock x.secParam x.groupParameters, x))
      F.withSeed.encDDHInput (encProd encUnary F.withSeed.encDDHInput) := by fun_prop
  let seedDDH : F.withSeed.DDHDistinguisher := fun n ds u v w =>
    F.naorReingoldHashedClockedDDHRunner machine inLen outLen bound
      (clock n ds, (⟨⟨n, ds, u, v⟩, w⟩ : F.withSeed.DDHInput))
  have hseed_ppt : seedDDH.IsPPT :=
    (F.isPPTOn_naorReingoldHashedClockedDDHRunner machine hinLen houtLen hbound_poly).preprocess
      hprep
  have hppt : ddh.IsPPT :=
    F.isPPT_seededDDHDistinguisher (F.computableInPolyTime_linearHashSeedLen houtLen hbound_poly)
      hseed_ppt
  obtain ⟨prof, hprof_poly, hprof_within⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hppt
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨C, D, hCD⟩ := ht.exists_le
  refine ⟨ddh, prof, C, D, hppt, hprof_poly, hprof_within, hcomp.mono hCD,
    fun n Q descMin qMin hq0 hbound hq hdesc hQ => ?_⟩
  have heq := F.ddhGame_eq_of_eval_eq setup n fun d hd u v w =>
    F.eval_naorReingoldHashedMachineToDDHDistinguisher_eq machine inLen outLen bound clock
      adversary T n d u v w
      (fun ds _ State oracle s => hrun (n, F.withSeed.encDesc ds) State oracle s)
      (fun ds hds hseed => hle n ds (hds ▸ hd) (hds ▸ hseed))
  rw [heq]
  exact F.advantage_naorReingoldHashedProbGame_concrete_le setup inLen outLen bound adversary n
    Q descMin qMin hq0 hbound hq hdesc hQ

end ConcreteOverhead

/-! ### 3. `Game.IndistinguishableWithin` and Asymptotic Recovery -/

section IndistinguishableWithinSection

/-- **Asymptotic recovery for `naorReingoldSeededPRF`:** recovers `PseudorandomFunction` from
concrete `WithinDistinguisherControl` PRG security and concrete `WithinDDHControl` DDH security. -/
theorem pseudorandomFunction_naorReingoldSeeded_of_concrete {desc : ℕ → F.Desc}
    {bound : F.Desc → ℕ} {expWidth targetLen : ℕ → ℕ} {expand : List Bool → List Bool}
    {εPRG εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ n, ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hexpWidth : ComputableInPolyTime expWidth encUnary encUnary)
    (hexp : ∀ n, (F.order (desc n)).size + n ≤ expWidth n)
    (hexpand_poly : ComputableInPolyTime expand encBits encBits)
    (hexpand_len : ∀ word, (expand word).length = targetLen word.length)
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame expand adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame targetLen adversary n))
      WithinDistinguisherControl εPRG)
    (hPRG_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εPRG n b)
    (hlen : ∀ n, (n + 1) * expWidth n + n * (2 * bound (desc n) + 1) ≤ targetLen n)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ n / (F.order (desc n) : ℝ≥0)) :
    PseudorandomFunction (F.naorReingoldSeededPRF desc bound expWidth expand) := by
  have hstretch : ∀ n, n < targetLen n := fun n => by
    have hpos : 0 < (F.order (desc n)).size :=
      Nat.size_pos.mpr (F.prime_order (desc n)).pos
    have hexp_n := hexp n
    have hlen_n := hlen n
    have hmul : expWidth n ≤ (n + 1) * expWidth n :=
      Nat.le_mul_of_pos_left (expWidth n) (Nat.succ_pos n)
    omega
  have hprg_ind : ComputationallyIndistinguishable (generatorEnsemble expand)
      (fun n => BitString.uniformList (targetLen n)) := by
    simp only [eval_prgRealGame, eval_prgIdealGame] at hPRG
    exact indistinguishable_of_controlWithin hPRG hPRG_neg
  have hprg := PseudorandomGenerator.of_indistinguishable hexpand_poly hexpand_len hstretch hprg_ind
  exact (F.ddh_of_controlWithin hDDH hDDH_neg).pseudorandomFunction_naorReingoldSeeded hdesc
    hbound_poly hbound hexpWidth hexp hprg hlen hneg

end IndistinguishableWithinSection

/-! ### 4. Non-Vacuous `< 1` Regimes and Sharpness / Necessity Witnesses -/

section Witnesses

-- Non-vacuous `< 1` regime for the group-valued Naor–Reingold PRF concrete error at
-- `inLen = 1, n = 5, εDDH = 1/64, Q = 1, descMin = 6, qMin = 11` (`< 1`).
private example :
    nrGroupProbConcreteError 1 5 (1 / 64) (nrDDHSamplingTerm 1 1 6 5) (1 / 11) < 1 := by
  unfold nrGroupProbConcreteError nrGroupWordConcreteError nrDDHSamplingTerm
  have hdy : dyadicSize 1 = 2 := by decide
  rw [hdy]
  norm_num

-- Non-vacuous `< 1` regime for the hashed Naor–Reingold PRF concrete error at
-- `inLen = 1, outLen = 1, Q = 1, qMin = 11, n = 6, εDDH = 1/64, descMin = 6` (`< 1`).
private example :
    nrHashedProbConcreteError 1 1 1 11 6 (1 / 64) (nrDDHSamplingTerm 1 1 6 6) < 1 := by
  unfold nrHashedProbConcreteError nrGroupProbConcreteError nrGroupWordConcreteError
    nrDDHSamplingTerm nrHashedLHLTerm
  have hdy : dyadicSize 1 = 2 := by decide
  rw [hdy]
  have hsqrt : NNReal.sqrt ((2 : ℝ≥0) ^ 1 / (11 : ℝ≥0)) ≤ 1 := by
    refine NNReal.sqrt_le_one.mpr ?_
    rw [← NNReal.coe_le_coe]
    norm_num
  have h1 : ((2 : ℕ) : ℝ≥0) * (1 / 64 + 2 * (((1 + 2 * 1 : ℕ) : ℝ≥0) / 2 ^ (6 + 6)) + 1 / 11) +
      ((1 + 1 : ℕ) : ℝ≥0) / 2 ^ 6 < 1 / 4 := by norm_num
  have h2 : ((1 : ℕ) : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ 1 / ((11 : ℕ) : ℝ≥0)) / 2) ≤
      1 / 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using
      div_le_div_of_nonneg_right hsqrt (by norm_num : (0 : ℝ≥0) ≤ 2)
  exact lt_trans (add_lt_add_of_lt_of_le h1 h2) (by norm_num)

/-- Single-query `IsOraclePPT` image-scan distinguisher witnessing sharpness of the Leftover Hash
Lemma `2 ^ outLen / qMin` requirement on fixed small-order descriptors `d0`: it queries
`0^{inLen n}` and checks whether the returned `outLen n`-bit string belongs to the
`F.order d0`-element image of `F.linearHashKDF` on `d0` (scanning `O(F.order d0)` elements, which is
`O(1)` in `n` because `d0` is fixed). -/
noncomputable def nrImageScanDistinguisher (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) : OracleDistinguisher :=
  fun n dsEnc => do
    let seed := dsEnc.drop (delimit (F.encDesc d0)).length
    let y ← List.take (outLen n) <$> ProbOracleComp.query ((), List.replicate (inLen n) false)
    let image := (List.range (F.order d0)).map fun j =>
      F.linearHashKDF (fun _ => outLen n) bound ((d0, seed), F.encode d0 (j • F.generator d0))
    pure (image.contains y)

/-- `nrImageScanDistinguisher` makes at most `1` oracle query on every input `aux`. -/
theorem isQueryBounded_nrImageScanDistinguisher (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (d0 : F.Desc) (n : ℕ) (aux : List Bool) :
    (F.nrImageScanDistinguisher inLen outLen bound d0 n aux).IsQueryBounded 1 := by
  dsimp only [nrImageScanDistinguisher]
  rw [map_eq_bind_pure_comp, bind_assoc]
  simpa only [Nat.add_zero, Function.comp_def, pure_bind] using
    (ProbOracleComp.IsQueryBounded.query ((), List.replicate (inLen n) false)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem computableInPolyTime_linearHashKDF_constList (F : PrimeOrderGroupFamily)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (bound : F.Desc → ℕ) (d0 : F.Desc) :
    ∀ elems : List (F.Carrier d0),
      ComputableInPolyTime
        (fun p : ℕ × List Bool => elems.map fun x =>
          F.linearHashKDF (fun _ => outLen p.1) bound ((d0, p.2), F.encode d0 x))
        (encProd encUnary encBits) (encList encBits) := by
  intro elems
  have _ := houtLen
  induction elems with
  | nil => simp only [List.map_nil]; fun_prop
  | cons x xs ih =>
    have hhead : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          F.linearHashKDF (fun _ => outLen p.1) bound ((d0, p.2), F.encode d0 x))
        (encProd encUnary encBits) encBits := by
      have hpad := ComputableInPolyTime.bitsPadWord
        (by fun_prop : ComputableInPolyTime (fun _ : ℕ × List Bool => bound d0)
          (encProd encUnary encBits) encUnary)
        (by fun_prop : ComputableInPolyTime (fun _ : ℕ × List Bool => F.encode d0 x)
          (encProd encUnary encBits) encBits)
      exact (BitString.LinearHash.computableInPolyTime_wordHash
        (by fun_prop) (by fun_prop) hpad).of_enc_eq fun _ => rfl
    have _ := hhead; have _ := ih
    simp only [List.map_cons]
    realize_ppt

/-- Uniform strict `IsOraclePPT` realization of `nrImageScanDistinguisher` for fixed `d0`
(`O(F.order d0)` scan is `O(1)` in `n`). -/
theorem isOraclePPT_nrImageScanDistinguisher {inLen outLen : ℕ → ℕ} (bound : F.Desc → ℕ)
    (d0 : F.Desc)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPT encBool (F.nrImageScanDistinguisher inLen outLen bound d0) := by
  let elems := (List.range (F.order d0)).map (fun j => j • F.generator d0)
  have _ := hinLen; have _ := houtLen
  have hdrop : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, p.2.drop (delimit (F.encDesc d0)).length))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.bitsDropWithInput (.snd _ _) (by fun_prop))
  have himg : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen p.1) bound
            ((d0, p.2.drop (delimit (F.encDesc d0)).length), F.encode d0 (j • F.generator d0)))
      (encProd encUnary encBits) (encList encBits) := by
    simpa only [elems, List.map_map, Function.comp_def] using
      (computableInPolyTime_linearHashKDF_constList F houtLen bound d0 elems).comp hdrop
  have _ := himg
  realize_ppt [nrImageScanDistinguisher]

private theorem mem_image_of_smul (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (seed : List Bool) (n : ℕ) (z : ZMod (F.order d0)) :
    F.linearHashKDF (fun _ => outLen n) bound ((d0, seed), F.encode d0 (z • F.generator d0)) ∈
      (List.range (F.order d0)).map fun j =>
        F.linearHashKDF (fun _ => outLen n) bound
          ((d0, seed), F.encode d0 (j • F.generator d0)) := by
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  refine List.mem_map.mpr ⟨z.val, List.mem_range.mpr (ZMod.val_lt z), ?_⟩
  have hsmul : z.val • F.generator d0 = z • F.generator d0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order d0)), ZMod.natCast_zmod_val]
  rw [hsmul]

private theorem eval_naorReingoldHashedRealGame_imageScan (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound
        (F.nrImageScanDistinguisher inLen outLen bound d0) n = PMF.pure true := by
  simp only [naorReingoldHashedRealGame, seededSetup, linearHashSeedLen, naorReingoldEval,
    nrImageScanDistinguisher, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
    List.length_replicate, ↓reduceIte, List.contains_eq_mem, withSeed, encProd_apply,
    encBits_apply, List.drop_left]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun α₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
  rw [List.take_of_length_le (by simp)]
  simp only [F.mem_image_of_smul outLen bound d0 s n, decide_true]

private theorem prob_uniform_mem_list_le {m : ℕ} (L : List (List Bool)) :
    ((PMF.uniformOfFintype (BitString m)).bind fun y =>
      PMF.pure (L.contains (List.ofFn y))) true ≤ (L.length : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) := by
  classical
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, List.contains_eq_mem]
  rw [tsum_fintype, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp_rw [@eq_comm Bool true (decide _), decide_eq_true_eq]
  rw [Finset.sum_boole]
  exact_mod_cast (Finset.card_le_card_of_injOn List.ofFn
    (fun y hy => List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2)
    fun y₁ _ y₂ _ h => List.ofFn_injective h).trans (List.toFinset_card_le L)

private theorem eval_naorReingoldHashedIdealGame_imageScan_le (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    F.naorReingoldHashedIdealGame (fun _ => PMF.pure d0) inLen outLen bound
        (F.nrImageScanDistinguisher inLen outLen bound d0) n true ≤
      ((F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) : ℝ≥0) := by
  simp only [naorReingoldHashedIdealGame, seededSetup, linearHashSeedLen,
    nrImageScanDistinguisher, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, List.length_replicate,
    ↓reduceIte, withSeed, encProd_apply, encBits_apply, List.drop_left]
  let x0 := BitString.ofList (inLen n) (List.replicate (inLen n) false)
  have h1 : ∀ s : List Bool,
      ((PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
        PMF.pure (((List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen n) bound
            ((d0, s), F.encode d0 (j • F.generator d0))).contains
            ((List.ofFn (f x0)).take (outLen n)))) true ≤
        (((F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) : ℝ≥0) : ℝ≥0∞) := by
    intro s
    have htake : ∀ y : BitString (outLen n), (List.ofFn y).take (outLen n) = List.ofFn y :=
      fun y => List.take_of_length_le (by simp)
    have hmap : ((PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
        PMF.pure (((List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen n) bound
            ((d0, s), F.encode d0 (j • F.generator d0))).contains (List.ofFn (f x0)))) =
        (PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
          PMF.pure (((List.range (F.order d0)).map fun j =>
            F.linearHashKDF (fun _ => outLen n) bound
              ((d0, s), F.encode d0 (j • F.generator d0))).contains (List.ofFn y)) := by
      rw [← Probability.PMF.uniformOfFintype_pi_map_eval (ι := BitString (inLen n))
        (π := fun _ => BitString (outLen n)) x0, PMF.bind_map]
      rfl
    simp_rw [htake]; rw [hmap]
    refine (prob_uniform_mem_list_le _).trans ?_
    simp only [List.length_map, List.length_range]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_ofNat, ← ENNReal.coe_pow,
      ← ENNReal.coe_div (pow_ne_zero _ (by norm_num))]
  rw [PMF.bind_apply]
  refine (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left (h1 s) (by positivity)).trans_eq ?_
  rw [ENNReal.tsum_mul_right, (BitString.uniformList _).tsum_coe, one_mul]

/-- Concrete `1`-query advantage lower bound for `nrImageScanDistinguisher`, proving sharpness of
the `2 ^ outLen / qMin` LHL hypothesis. -/
theorem advantage_naorReingoldHashedGame_imageScan_ge (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    1 - (F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) ≤
      Game.advantage
        (F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound
          (F.nrImageScanDistinguisher inLen outLen bound d0) n)
        (F.naorReingoldHashedIdealGame (fun _ => PMF.pure d0) inLen outLen bound
          (F.nrImageScanDistinguisher inLen outLen bound d0) n) := by
  have hreal := F.eval_naorReingoldHashedRealGame_imageScan inLen outLen bound d0 n
  have hideal := F.eval_naorReingoldHashedIdealGame_imageScan_le inLen outLen bound d0 n
  ennreal_to_nnreal at hideal
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability]
  exact tsub_le_tsub_left hideal 1

/-- Query-only (unbounded-time) refutation of concrete hashed Naor–Reingold security against
`Game.WithinAllQueries` whenever `ε n 1 < 1 - F.order d0 / 2 ^ (outLen n)`. -/
theorem not_indistinguishableWithin_naorReingoldHashed_of_small_order (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) {ε : ℕ → ℕ → NNReal} (n : ℕ)
    (hlt : ε n 1 < 1 - (F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n)) :
    ¬ Game.IndistinguishableWithin
        (F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound)
        (F.naorReingoldHashedIdealGame (fun _ => PMF.pure d0) inLen outLen bound)
        Game.WithinAllQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n 1 (F.nrImageScanDistinguisher inLen outLen bound d0)
    (F.isQueryBounded_nrImageScanDistinguisher inLen outLen bound d0 n)
    (hlt.trans_le (F.advantage_naorReingoldHashedGame_imageScan_ge inLen outLen bound d0 n))

private noncomputable def nrGroupWordCap (d0 : F.Desc) : ℕ :=
  (Finset.range (F.order d0)).sup fun j => (F.encode d0 (j • F.generator d0)).length

private theorem length_encode_smul_le_nrGroupWordCap (d0 : F.Desc) (z : ZMod (F.order d0)) :
    (F.encode d0 (z • F.generator d0)).length ≤ F.nrGroupWordCap d0 := by
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  have hsm : z.val • F.generator d0 = z • F.generator d0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order d0)), ZMod.natCast_zmod_val]
  exact hsm ▸ Finset.le_sup (f := fun j => (F.encode d0 (j • F.generator d0)).length)
    (Finset.mem_range.mpr (ZMod.val_lt z))

/-- Four-query `IsOraclePPT` DDH-tuple distinguisher for `F` on fixed descriptor `d0`: queries
the `2`-bit prefix inputs `00, 10, 01, 11` (padded with `false`) and checks the DDH exponent
product identity modulo `F.order d0` (scanning `O(F.order d0)` elements, which is `O(1)` in `n`
because `d0` is fixed). -/
noncomputable def nrDDHTupleDistinguisher (inLen : ℕ → ℕ) (d0 : F.Desc) :
    OracleDistinguisher :=
  fun n _ => do
    let m := inLen n
    if 2 ≤ m then do
      let pad := List.replicate (m - 2) false
      let w₀₀ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), false :: false :: pad)
      let w₁₀ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), true :: false :: pad)
      let w₀₁ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), false :: true :: pad)
      let w₁₁ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), true :: true :: pad)
      let q := F.order d0
      let z₀₀ := ofBits (F.findExpAux d0 w₀₀ (q - 1))
      let z₁₀ := ofBits (F.findExpAux d0 w₁₀ (q - 1))
      let z₀₁ := ofBits (F.findExpAux d0 w₀₁ (q - 1))
      let z₁₁ := ofBits (F.findExpAux d0 w₁₁ (q - 1))
      pure (if z₀₀ = 0 then (z₁₀ == 0 && z₀₁ == 0 && z₁₁ == 0)
            else ((z₀₀ * z₁₁) % q == (z₁₀ * z₀₁) % q))
    else pure false

/-- `nrDDHTupleDistinguisher` makes at most `4` oracle queries on every input `aux`. -/
theorem isQueryBounded_nrDDHTupleDistinguisher (inLen : ℕ → ℕ) (d0 : F.Desc)
    (n : ℕ) (aux : List Bool) :
    (F.nrDDHTupleDistinguisher inLen d0 n aux).IsQueryBounded 4 := by
  by_cases hm : 2 ≤ inLen n
  · simp only [nrDDHTupleDistinguisher, hm, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_def, pure_bind]
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  · simp only [nrDDHTupleDistinguisher, hm, ↓reduceIte]
    exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le 4)

/-- Uniform strict `IsOraclePPT` realization of `nrDDHTupleDistinguisher` for fixed `d0`
(`O(F.order d0)` discrete-log lookup is `O(1)` in `n`). -/
theorem isOraclePPT_nrDDHTupleDistinguisher {inLen : ℕ → ℕ} (d0 : F.Desc)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    IsOraclePPT encBool (F.nrDDHTupleDistinguisher inLen d0) := by
  have _ := hinLen
  have _ := F.computableInPolyTime_findExpAux (F.order d0 - 1)
  realize_ppt [nrDDHTupleDistinguisher]

private theorem ofBits_findExpAux_order_sub_one_eq (F : PrimeOrderGroupFamily) (d0 : F.Desc)
    (z : ZMod (F.order d0)) :
    ofBits (F.findExpAux d0 (F.encode d0 (z • F.generator d0)) (F.order d0 - 1)) = z.val := by
  have hle : ∀ k w, ofBits (F.findExpAux d0 w k) ≤ k := fun k w => by
    induction k with
    | zero => simp [PrimeOrderGroupFamily.findExpAux, ofBits]
    | succ k ih =>
      dsimp only [PrimeOrderGroupFamily.findExpAux]
      split_ifs
      · simp [ofBits, Nat.foldr_bit_bits]
      · omega
  have hlt : ofBits (F.findExpAux d0 (F.encode d0 (z • F.generator d0)) (F.order d0 - 1)) <
      F.order d0 :=
    lt_of_le_of_lt (hle _ _) (Nat.sub_lt (F.prime_order d0).pos Nat.one_pos)
  have hcast := F.ofBits_findExpAux_eq d0 z (F.order d0 - 1)
    (Nat.le_sub_one_of_lt (ZMod.val_lt z))
  simpa [ZMod.val_natCast_of_lt hlt] using congrArg ZMod.val hcast

private theorem naorReingoldExp_pairPrefix (F : PrimeOrderGroupFamily) (d0 : F.Desc) {m : ℕ}
    (hm : 2 ≤ m) (α₀ : ZMod (F.order d0)) (α : Fin m → ZMod (F.order d0))
    (b₀ b₁ : Bool) :
    F.naorReingoldExp d0 α₀ α (BitString.ofList m (b₀ :: b₁ :: List.replicate (m - 2) false)) =
      α₀ * (if b₀ = true then α ⟨0, by omega⟩ else 1) *
        (if b₁ = true then α ⟨1, by omega⟩ else 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp [naorReingoldExp, Fin.prod_univ_succ, BitString.ofList, mul_assoc]

private theorem eval_naorReingoldWordRealGame_ddhTuple (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
        (F.nrDDHTupleDistinguisher inLen d0) n = PMF.pure true := by
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  simp only [naorReingoldWordRealGame, naorReingoldFunctionOracle, nrDDHTupleDistinguisher,
    ProbOracleComp.query, hm, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_map,
    OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
    PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.pure_map, List.length_cons, List.length_replicate,
    show inLen n - 2 + 1 + 1 = inLen n by omega]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun α₀ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
  simp only [naorReingoldEval, F.naorReingoldExp_pairPrefix d0 hm,
    List.take_of_length_le (F.length_encode_smul_le_nrGroupWordCap d0 _),
    F.ofBits_findExpAux_order_sub_one_eq d0, Bool.false_eq_true, ↓reduceIte, mul_one]
  by_cases h0 : α₀.val = 0
  · have hz : α₀ = 0 := ZMod.val_injective _ (by simpa using h0); simp [hz]
  · simp only [h0, ↓reduceIte]
    have hv' : (α₀.val * (α₀ * α ⟨0, by omega⟩ * α ⟨1, by omega⟩).val) % F.order d0 =
        ((α₀ * α ⟨0, by omega⟩).val * (α₀ * α ⟨1, by omega⟩).val) % F.order d0 := by
      rw [← ZMod.val_mul, ← ZMod.val_mul]; exact congrArg ZMod.val (by ring)
    simp [hv']

private theorem idealQuad_count_le (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun p : Fin 4 → ZMod q =>
      if (p 0).val = 0 then (p 1).val = 0 ∧ (p 2).val = 0 ∧ (p 3).val = 0
      else ((p 0).val * (p 3).val) % q = ((p 1).val * (p 2).val) % q).card ≤ q ^ 3 := by
  classical
  refine (Finset.card_le_card_of_injOn (fun p => (p 0, p 1, p 2))
      (fun _ _ => Finset.mem_univ _) ?_).trans_eq (by simp [Fintype.card_prod, ZMod.card]; ring)
  rintro p hp p' hp' heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨h0, h1, h2⟩
  have h3 : p 3 = p' 3 := by
    by_cases ha0 : (p 0).val = 0
    · have ha0' : (p' 0).val = 0 := h0 ▸ ha0
      simp only [ha0, ha0', ↓reduceIte] at hp hp'
      exact ZMod.val_injective q (hp.2.2.trans hp'.2.2.symm)
    · have ha0' : (p' 0).val ≠ 0 := h0 ▸ ha0
      simp only [ha0, ha0', ↓reduceIte, ← ZMod.val_mul] at hp hp'
      exact mul_left_cancel₀ (fun hz => ha0 (by simp [hz]))
        ((ZMod.val_injective q hp).trans (by rw [h0, h1, h2, ← ZMod.val_injective q hp']))
  ext i; fin_cases i <;> assumption

private theorem eval_naorReingoldWordIdealGame_ddhTuple_le (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
        (F.nrDDHTupleDistinguisher inLen d0) n true ≤ (((1 : ℝ≥0) / (F.order d0 : ℝ≥0) : ℝ≥0)) := by
  classical
  have hp : Fact (F.order d0).Prime := ⟨F.prime_order d0⟩
  let m := inLen n; let pad := List.replicate (m - 2) false
  let emb : Fin 4 ↪ BitString m := ⟨![BitString.ofList m (false :: false :: pad),
      BitString.ofList m (true :: false :: pad), BitString.ofList m (false :: true :: pad),
      BitString.ofList m (true :: true :: pad)], fun i j hij => by
    have h0 := congrFun hij ⟨0, by omega⟩; have h1 := congrFun hij ⟨1, by omega⟩
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [BitString.ofList] at h0 h1)⟩
  let test4 (p : Fin 4 → ZMod (F.order d0)) : Bool :=
    if (p 0).val = 0 then ((p 1).val == 0 && (p 2).val == 0 && (p 3).val == 0)
    else (((p 0).val * (p 3).val) % F.order d0 == ((p 1).val * (p 2).val) % F.order d0)
  have heval : F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n =
      (PMF.uniformOfFintype (Fin 4 → ZMod (F.order d0))).bind (fun p => PMF.pure (test4 p)) := by
    simp only [naorReingoldWordIdealGame, naorReingoldFunctionOracle, nrDDHTupleDistinguisher,
      ProbOracleComp.query, hm, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.pure_map, List.length_cons, List.length_replicate,
      show inLen n - 2 + 1 + 1 = inLen n by omega]
    have htake_log : ∀ x : BitString m, ∀ B : BitString m → ZMod (F.order d0),
        ofBits (F.findExpAux d0 (List.take (F.nrGroupWordCap d0)
          (F.encode d0 (B x • F.generator d0))) (F.order d0 - 1)) = (B x).val := fun x B => by
      rw [List.take_of_length_le (F.length_encode_smul_le_nrGroupWordCap d0 (B x)),
        F.ofBits_findExpAux_order_sub_one_eq d0]
    change (PMF.uniformOfFintype (BitString m → ZMod (F.order d0))).bind (fun B => PMF.pure (
      if ofBits (F.findExpAux d0 (List.take _ (F.encode d0 (B (emb 0) • F.generator d0)))
          (F.order d0 - 1)) = 0
      then _
      else _)) = _
    simp_rw [htake_log]
    rw [← Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb, PMF.bind_map]; rfl
  rw [heval]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, tsum_fintype, ← Finset.mul_sum]
  simp_rw [@eq_comm Bool true (test4 _)]
  rw [Finset.sum_boole, mul_comm]
  have hcard : ((Finset.univ.filter fun p : Fin 4 → ZMod (F.order d0) =>
      test4 p = true).card : ℝ≥0∞) ≤ ((F.order d0 : ℝ≥0) : ℝ≥0∞) ^ 3 := by
    exact_mod_cast (le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun p _ => by
      simp only [test4]; split_ifs <;> simp [Bool.and_eq_true, beq_iff_eq, and_assoc]))
      (idealQuad_count_le (F.order d0)))
  have hle_nn : ((F.order d0 : ℝ≥0) ^ 3) * ((F.order d0 : ℝ≥0) ^ 4)⁻¹ ≤ 1 / (F.order d0 : ℝ≥0) := by
    have hne0 : (F.order d0 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; ring_nf; rfl
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  simpa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv (pow_ne_zero 4
    (Nat.cast_ne_zero.mpr hp.out.ne_zero))] using ENNReal.coe_le_coe.mpr hle_nn

/-- Concrete `4`-query advantage lower bound for `nrDDHTupleDistinguisher`, proving DDH necessity
at the sharp input-length threshold `2 ≤ inLen n`. -/
theorem advantage_naorReingoldWordGame_ddhTuple_ge (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    1 - 1 / (F.order d0 : ℝ≥0) ≤
      Game.advantage
        (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n)
        (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n) := by
  have hreal := F.eval_naorReingoldWordRealGame_ddhTuple inLen d0 n hm
  have hideal := F.eval_naorReingoldWordIdealGame_ddhTuple_le inLen d0 n hm
  ennreal_to_nnreal at hideal
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability]
  exact tsub_le_tsub_left hideal 1

/-- Query-only (unbounded-time) refutation of concrete group-PRF security against
`Game.WithinAllQueries` below `1 - 1 / F.order d0` without a DDH assumption. -/
theorem not_indistinguishableWithin_naorReingoldWordGame_const (inLen : ℕ → ℕ) (d0 : F.Desc)
    {ε : ℕ → ℕ → NNReal} (n : ℕ) (hm : 2 ≤ inLen n)
    (hlt : ε n 4 < 1 - 1 / (F.order d0 : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
        (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen)
        (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen)
        Game.WithinAllQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n 4 (F.nrDDHTupleDistinguisher inLen d0)
    (F.isQueryBounded_nrDDHTupleDistinguisher inLen d0 n)
    (hlt.trans_le (F.advantage_naorReingoldWordGame_ddhTuple_ge inLen d0 n hm))

end Witnesses

end Cslib.Crypto.PrimeOrderGroupFamily
