/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Game
public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Reduction
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Closeness
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive ROM unforgeability of BFKW09 linearly homomorphic signatures from co-CDH

Formalizes adaptive random-oracle unforgeability (`LHSSecure`) for the word-level BFKW09 `NCS_1`
linearly homomorphic signature scheme (`Scheme.lean`) over a `DecodablePairingGroupFamily` and
reduces it tightly via a uniform strict-PPT co-CDH adversary (`lhsToCoCDHAdversary`) to the
existing `PrimeOrderGroupFamily.CoCDH` assumption ([BonehShoup2023]) without introducing new
hardness assumptions.

* `lhsUnforgeabilityGame` / `LHSSecure`: formalizes [BonehFreemanKatzWaters2009] (`netcode.pdf`,
  §3.1 Definition 4 and §4 `NCS_1`) adaptive ROM unforgeability (Type 1 on unsigned identifiers
  and Type 2 on signed identifiers when `w ≠ ∑ j, α j • basis j`, including mismatched-tag
  forgeries).
* `succProbability_lhsUnforgeabilityGame_le`, `CoCDH.lhsSecure`,
  `CoCDH.lhsSecure_of_description`: [BonehFreemanKatzWaters2009] (`netcode.pdf`, §4 `NCS_1`,
  Theorem 6, p. 11; registered in `CslibFrontierResults.Entries.PairingSignaturesBFKWBGLS`)
  adapted to explicit finite-precision `DecodablePairingGroupFamily` and uniform strict-PPT
  `CoCDH`, adding explicit `(1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n) / 2 ^ n`
  simulation/sampling and `2 * Q.choose 2 / 2 ^ idLen n` identifier-collision statistical losses.
  The internal game-hop, extraction, and PPT simulation lemmas in the companion submodules are
  local proof decomposition for this result rather than separately numbered source statements.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSAdversary`: word-level adaptive ROM adversary.
* `Cslib.Crypto.LinearHomomorphicSig.lhsUnforgeabilityGame`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSecure`: adaptive ROM unforgeability game and security
  predicate.
* `Cslib.Crypto.LinearHomomorphicSig.lhsToCoCDHAdversary`: uniform strict-PPT co-CDH reduction.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.isPPT_lhsToCoCDHAdversary`: uniform strict-PPT certificate
  for `lhsToCoCDHAdversary`.
* `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsUnforgeabilityGame_le`: concrete security
  bound.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure_of_description`: asymptotic adaptive
  unforgeability under `PrimeOrderGroupFamily.CoCDH`.

## Implementation notes

The proof is organized across six companion submodules under
`CslibFrontier/Crypto/Computational/LinearHomomorphicSig/Security/` and re-exported here:

* `Security.Game`: adaptive ROM unforgeability game, Hop 1 (uniform key generation), Hop 2
  (collision-free oracle via `IdenticalUntilBad`), and real-game invariants.
* `Security.Reduction`: word-level simulator oracle, Type-1/Type-2 extraction postprocessor,
  `lhsToCoCDHAdversary`, and its word-level PPT certificate `isPPTOn_lhsToCoCDHWord`.
* `Security.Simulation`: observable-state reversal invariance and exact real-to-simulator coupling.
* `Security.Extraction`: modular arithmetic helpers, reindexed callers, hash isolation, and
  algebraic Type-1/Type-2 witness extraction.
* `Security.ExtractionBound`: exact co-CDH game reindexing and Hop 3 factor-2 extraction bound.
* `Security.Closeness`: Hop 4 statistical closeness between finite-precision `sampleExp` draws and
  the exact-sampling reduction game.

## References

* [D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*][BonehFreemanKatzWaters2009], authors' full version `netcode.pdf` (§3.1
  Definition 4, §4 `NCS_1`, Theorem 6, p. 11).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (co-CDH problem).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-- **Uniform strict-PPT certificate for `lhsToCoCDHAdversary`**. -/
theorem isPPT_lhsToCoCDHAdversary (P : DecodablePairingGroupFamily)
    {dataDim tagDim idLen : ℕ → ℕ}
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    {adversary : LHSAdversary} (hadv : IsOraclePPT encLHSWordForgery adversary) :
    (lhsToCoCDHAdversary P dataDim tagDim idLen adversary).IsPPT := by
  refine (isPPTOn_lhsToCoCDHWord P hd hm hidLen hadv).congr fun x => ?_
  dsimp only [lhsToCoCDHAdversary]
  simp only [pmf_norm, DecodablePairingGroupFamily.elem₀OrZero_eq_encode]

private theorem succProbability_bind_le_mul_add {α : Type*} (μ : PMF α) (g₁ g₂ : α → Game)
    (k : ℕ) (ε : ℝ≥0)
    (h : ∀ a ∈ μ.support, (Game.succProbability (g₁ a) : ℝ) ≤
      (k : ℝ) * Game.succProbability (g₂ a) + (ε : ℝ)) :
    (Game.succProbability (μ.bind g₁) : ℝ) ≤
      (k : ℝ) * Game.succProbability (μ.bind g₂) + (ε : ℝ) := by
  have he : (μ.bind g₁) true ≤ (k : ℝ≥0∞) * (μ.bind g₂) true + (ε : ℝ≥0∞) := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left,
      ← mul_one (ε : ℝ≥0∞), ← μ.tsum_coe, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ μ.support
    · have ha' : Game.succProbability (g₁ a) ≤ k * Game.succProbability (g₂ a) + ε := by
        exact_mod_cast h a ha
      have hae := ENNReal.coe_le_coe.mpr ha'
      simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
        Game.coe_succProbability_ennreal] at hae
      calc
        μ a * g₁ a true ≤ μ a * ((k : ℝ≥0∞) * g₂ a true + ε) := by gcongr
        _ = (k : ℝ≥0∞) * (μ a * g₂ a true) + (ε : ℝ≥0∞) * μ a := by ring
    · simp [(PMF.apply_eq_zero_iff μ a).mpr ha]
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add] at he
  exact_mod_cast ENNReal.coe_le_coe.mp he

private theorem succProbability_lhsUnforgeabilityDesc_le (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n Q : ℕ) (desc : P.G₀.Desc)
    (hQ : ∀ pk : LHSWordPublicKey P.G₀,
      pk.groupParameters = desc →
      pk.dataGenerators.length = dataDim n →
      (∀ g ∈ pk.dataGenerators, ∃ x : P.G₀.Carrier desc, g = P.G₀.encode desc x) →
      (∃ y : P.G₁.Carrier desc, pk.pkElement = P.G₁.encode desc y) →
      (adversary n (encLHSWordPublicKey P.G₀ pk)).IsQueryBounded Q) :
    (Game.succProbability
        (lhsUnforgeabilityDescGame P dataDim tagDim idLen adversary n desc) : ℝ) ≤
      2 * Game.succProbability (ProbComp.eval (coCdhExperiment (P.G₀.order desc)
        (P.G₀.generator desc) (P.G₁.generator desc)
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc))) +
      ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ) / 2 ^ n +
      2 * ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen n := by
  let d := dataDim n
  let m := tagDim n
  -- Combine Hops 1–4: uniform keygen, collision elimination, factor-2 extraction, sample closeness.
  have h1 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (advantage_lhsUnforgeabilityDescGame_uniform_le P dataDim tagDim idLen adversary n desc))
  let ε2 : ℝ≥0 := 2 * ((Q.choose 2 : ℕ) : ℝ≥0) / 2 ^ idLen n
  have h2 :
      (Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
            lhsRealBody P desc d m (idLen n) adversary n sk ys) : ℝ) ≤
        Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
            lhsCleanBody P desc d m (idLen n) adversary n sk ys) + (ε2 : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using
      succProbability_bind_le_mul_add _ _ _ 1 ε2 fun sk _ => by
        simpa only [Nat.cast_one, one_mul] using
          succProbability_bind_le_mul_add _ _ _ 1 ε2 fun ys _ => by
            simpa only [Nat.cast_one, one_mul, ε2, NNReal.coe_div, NNReal.coe_mul,
              NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_pow] using
              succProbability_lhsRealBody_le_clean P desc m (idLen n) adversary n ys
                (hQ (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk) rfl
                  (by simp [d, lhsUniformPK]) (fun g hg => by
                    simp only [lhsUniformPK, List.mem_ofFn] at hg
                    rcases hg with ⟨i, rfl⟩
                    exact ⟨_, rfl⟩)
                  ⟨_, rfl⟩)
  have h3 := succProbability_lhsClean_le_twice_coCdhExact P dataDim tagDim idLen adversary n desc
  have h4 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (advantage_lhsCoCDHExactDesc_coCdhExperiment_le P dataDim tagDim idLen adversary n desc
      fun α β aVec bVec =>
        hQ ⟨desc, (lhsExactCaller P n desc (dataDim n) α β aVec bVec).gensEnc,
            (lhsExactCaller P n desc (dataDim n) α β aVec bVec).u₁Word⟩
          rfl (by simp [lhsExactCaller])
          (fun g hg => by
            simp only [lhsExactCaller, List.mem_ofFn] at hg
            rcases hg with ⟨i, rfl⟩
            exact ⟨_, rfl⟩)
          ⟨_, rfl⟩))
  have h3' : (Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
        lhsCleanBody P desc d m (idLen n) adversary n sk ys) : ℝ) ≤
      2 * Game.succProbability (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc) := by
    exact_mod_cast h3
  dsimp only [d, m, ε2] at h2 h3'
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_mul, Game.coe_succProbability] at h1 h2 h3' h4 ⊢
  have hsum : ((1 + dataDim n : ℕ) : ℝ) / 2 ^ n +
      2 * (((2 * dataDim n + Q * (2 + tagDim n) + 2 * tagDim n : ℕ) : ℝ) / 2 ^ n) =
      ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ) / 2 ^ n := by
    push_cast
    ring
  linarith [h1, h2, h3', h4, hsum]

/-- Concrete adaptive ROM unforgeability bound for the word-level `NCS_1` scheme
([BonehFreemanKatzWaters2009], `netcode.pdf`, §4, Theorem 6, p. 11) over an explicit
finite-precision `DecodablePairingGroupFamily` and uniform strict-PPT
`PrimeOrderGroupFamily.CoCDH` ([BonehShoup2023]): given a query budget `Q` valid on every
well-formed encoded public key for every description `desc` in `(setup n).support`, the word-level
`NCS_1` unforgeability success probability at security parameter `n` is bounded by twice the
co-CDH success probability of `lhsToCoCDHAdversary` plus
`(1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n) / 2 ^ n` simulation/sampling and
`2 * Q.choose 2 / 2 ^ idLen n` birthday-collision losses. -/
theorem succProbability_lhsUnforgeabilityGame_le (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (dataDim tagDim idLen : ℕ → ℕ)
    (adversary : LHSAdversary) (n Q : ℕ)
    (hQ : ∀ desc ∈ (setup n).support, ∀ pk : LHSWordPublicKey P.G₀,
      pk.groupParameters = desc →
      pk.dataGenerators.length = dataDim n →
      (∀ g ∈ pk.dataGenerators, ∃ x : P.G₀.Carrier desc, g = P.G₀.encode desc x) →
      (∃ y : P.G₁.Carrier desc, pk.pkElement = P.G₁.encode desc y) →
      (adversary n (encLHSWordPublicKey P.G₀ pk)).IsQueryBounded Q) :
    (Game.succProbability (lhsUnforgeabilityGame P setup dataDim tagDim idLen adversary n) : ℝ) ≤
      2 * Game.succProbability (P.G₀.coCdhGame P.G₁ setup
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary) n) +
      ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ) / 2 ^ n +
      2 * ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen n := by
  let err : ℝ≥0 :=
    ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ≥0) / 2 ^ n +
    2 * ((Q.choose 2 : ℕ) : ℝ≥0) / 2 ^ idLen n
  have hbind := succProbability_bind_le_mul_add (setup n)
    (lhsUnforgeabilityDescGame P dataDim tagDim idLen adversary n)
    (fun desc => ProbComp.eval (coCdhExperiment (P.G₀.order desc) (P.G₀.generator desc)
      (P.G₁.generator desc) (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc)))
    2 err fun desc hdesc => by
      have hdesc' := succProbability_lhsUnforgeabilityDesc_le P dataDim tagDim idLen adversary n Q
        desc (hQ desc hdesc)
      simpa only [err, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_ofNat, ← add_assoc] using hdesc'
  simpa only [lhsUnforgeabilityGame, PrimeOrderGroupFamily.coCdhGame, Game.withSetup, err,
    NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.cast_ofNat, ← add_assoc] using hbind

end Cslib.Crypto.LinearHomomorphicSig

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal
open Cslib.Crypto LinearHomomorphicSig

private theorem length_encLHSWordPublicKey_le (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (gs : List (List Bool)) (pkElem : List Bool) (d L₀ L₁ : ℕ)
    (hlen : gs.length = d) (hgs : ∀ g ∈ gs, g.length ≤ L₀) (hpk : pkElem.length ≤ L₁) :
    (encLHSWordPublicKey P.G₀ ⟨desc, gs, pkElem⟩).length ≤
      2 * (P.G₀.encDesc desc).length + 2 * (d * (2 * L₀ + 1)) + L₁ + 3 := by
  have hlist : (encList encBits gs).length ≤ d * (2 * L₀ + 1) := by
    rw [← hlen]
    exact Turing.MultiTapeTM.length_encList_le encBits gs fun g hg => by
      simpa only [encBits_apply] using hgs g hg
  enc_len [encLHSWordPublicKey_apply]

private theorem exists_queryBound_lhsPK (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (dataDim : ℕ → ℕ) (adversary : LHSAdversary)
    (hadv : IsOraclePPT encLHSWordForgery adversary)
    (hsetup : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n, ∀ desc ∈ (setup n).support, (P.G₀.encDesc desc).length ≤ p n)
    (hd : PolynomiallyBounded dataDim) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ n, ∀ desc ∈ (setup n).support, ∀ pk : LHSWordPublicKey P.G₀,
        pk.groupParameters = desc →
        pk.dataGenerators.length = dataDim n →
        (∀ g ∈ pk.dataGenerators, ∃ x : P.G₀.Carrier desc, g = P.G₀.encode desc x) →
        (∃ y : P.G₁.Carrier desc, pk.pkElement = P.G₁.encode desc y) →
        (adversary n (encLHSWordPublicKey P.G₀ pk)).IsQueryBounded (Q n) := by
  obtain ⟨p, hp, hdesc⟩ := hsetup
  obtain ⟨c₀, k₀, hlen₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  let pkLen : ℕ → ℕ := fun n =>
    2 * p n + 2 * (dataDim n * (2 * (c₀ * (p n + 1) ^ k₀) + 1)) + c₁ * (p n + 1) ^ k₁ + 3
  obtain ⟨Q, -, hQPoly, hQ⟩ := hadv.on.exists_computable_queryBound Prod.fst
    (maxLen := fun n => 2 * n + 1 + pkLen n) (by
      dsimp only [pkLen]
      fun_prop)
  refine ⟨Q, hQPoly, fun n desc hdMem pk hpar hlen hgs hpk => ?_⟩
  have hdl := hdesc n desc hdMem
  have hgsLen : ∀ g ∈ pk.dataGenerators, g.length ≤ c₀ * (p n + 1) ^ k₀ := fun g hg => by
    obtain ⟨x, rfl⟩ := hgs g hg
    exact (hlen₀ desc x).trans
      (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₀))
  have hpkLen : pk.pkElement.length ≤ c₁ * (p n + 1) ^ k₁ := by
    obtain ⟨y, hy⟩ := hpk
    rw [hy]
    exact (hlen₁ desc y).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₁))
  have hwordLen : (encLHSWordPublicKey P.G₀ pk).length ≤ pkLen n := by
    rcases pk with ⟨desc', gs', pkElem'⟩
    dsimp only at hpar hlen
    rw [hpar]
    refine (length_encLHSWordPublicKey_le P desc gs' pkElem' (dataDim n)
      (c₀ * (p n + 1) ^ k₀) (c₁ * (p n + 1) ^ k₁) hlen
      (by simpa only [hpar] using hgsLen) hpkLen).trans ?_
    dsimp only [pkLen]
    omega
  refine (hQ (n, encLHSWordPublicKey P.G₀ pk) ?_).1
  enc_len

/-- Adaptive ROM unforgeability (`LHSSecure`) of the word-level `NCS_1` linearly homomorphic
signature scheme ([BonehFreemanKatzWaters2009], `netcode.pdf`, §4, Theorem 6, p. 11) under the
co-CDH assumption `P.G₀.CoCDH P.G₁ setup` ([BonehShoup2023]): holds for polynomial-time parameter
schedules where `1 / 2 ^ idLen n` is negligible and every description in `(setup n).support` has
encoding length bounded by a fixed polynomial in `n`. -/
theorem CoCDH.lhsSecure (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {dataDim tagDim idLen : ℕ → ℕ}
    (hcoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n, ∀ desc ∈ (setup n).support, (P.G₀.encDesc desc).length ≤ p n)
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (hidNeg : Negligible fun n => (1 / 2 ^ idLen n : ℝ≥0)) :
    LHSSecure P setup dataDim tagDim idLen := by
  intro adversary hadv
  obtain ⟨Q, hQPoly, hQ⟩ := exists_queryBound_lhsPK P setup dataDim adversary hadv hsetup
    hd.polynomiallyBounded
  have hco := hcoCDH _ (isPPT_lhsToCoCDHAdversary P hd hm hidLen hadv)
  negligible using fun n =>
    succProbability_lhsUnforgeabilityGame_le P setup dataDim tagDim idLen adversary n (Q n) (hQ n)

/-- Adaptive ROM unforgeability (`LHSSecure`) of the word-level `NCS_1` scheme
([BonehFreemanKatzWaters2009], `netcode.pdf`, §4, Theorem 6, p. 11; [BonehShoup2023]) for a
deterministic family of group descriptions `description : ℕ → P.G₀.Desc` whose encoded length is
polynomially bounded in `n`. -/
theorem CoCDH.lhsSecure_of_description (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {dataDim tagDim idLen : ℕ → ℕ}
    (hcoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (hidNeg : Negligible fun n => (1 / 2 ^ idLen n : ℝ≥0)) :
    LHSSecure P (fun n => PMF.pure (description n)) dataDim tagDim idLen :=
  CoCDH.lhsSecure P _ hcoCDH
    ⟨_, hdescription, fun n desc hmem => by
      supp_cases hmem
      exact le_rfl⟩
    hd hm hidLen hidNeg

end Cslib.Crypto.PrimeOrderGroupFamily
