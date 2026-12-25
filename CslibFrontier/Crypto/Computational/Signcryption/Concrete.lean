/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.Signcryption.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security and sharpness witnesses for word-level Zheng signcryption

This module complements `CslibFrontier.Crypto.Computational.Signcryption.Security` with:

* **Normalized `ℝ≥0` concrete bounds (`signcryptConcreteError`):** finite-`n` word-level CDH
  (`advantage_signcryptROMGame_cdhWord_le_nnreal`) and DDH
  (`advantage_signcryptROMGame_ddh_le_nnreal`) advantage bounds for `signcryptROMGame` (using
  `PrimeOrderGroupFamily.succProbability_cdhGame_le_advantage_ddh_add_inv_order` for DDH).
* **Unconditional `0`-query and empty-message boundaries (`advantage_signcryptROMGame_zeroQuery`,
  `advantage_signcryptROMGame_msgLen_zero`):** `0`-query adversaries over any
  `PrimeOrderGroupFamily` and adversaries on `msgLen n = 0` both achieve exact advantage `0`.
* **Explicit oracle-machine time-and-query compilation
  (`advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn`):** compiles
  `(t₁, q₁, q₂)` stage bounds into concrete `(Q₁, Q₂)` query budgets without constructing a
  reduction runtime or finite-control bound.
* **Existential per-adversary finite-control unpackings (`WithinWordCDHControl`,
  `WithinDDHControl`):** intermediate steps toward `#4088`, `#5285`, and `#5293`
  (`exists_wordCDHControlBound_signcryptROMGame`, `exists_ddhControlBound_signcryptROMGame`)
  extracting a `setup`/`ε`-independent `ControlProfile` `B` from `A.IsPPT` via
  `exists_withinControlProfile_of_isPPTOn` and `setup`/`ε`-independent query schedules `(Q₁, Q₂)`
  per description envelope `Bdesc`, without an explicit oracle-machine overhead map from adversary
  resources to `B`.
* **Universal `1`-query and insider sharpness witnesses:**
  - `signcryptZeroKeyAdversary`: setup-independent `1`-query `IsPPT` zero-receiver-key adversary
    reading `groupParameters` dynamically; because `signcryptKeyGenProb` samples nonzero exponents,
    it achieves exact distinguishing advantage `0` for every setup
    (`advantage_signcryptROMGame_zeroKey_eq_zero`).
  - `signcryptUnitNonceAdversary`: setup-independent `1`-query `IsPPT` unit-nonce attack querying
    `.kdf` at `yB`, achieving exact advantage
    `(((F.order d - 1 : ℕ) : ℝ≥0) / F.order d) *`
    `(ProbComp.eval (F.sampleNonzeroExp n d) 1).toNNReal` on `PMF.pure d`
    (`advantage_signcryptROMGame_unitNonce_eq`) and advantage at least
    `(∑' d, setup n d * (F.order d)⁻¹).toNNReal - 1 / 2 ^ n` for arbitrary `setup`
    (`inv_order_sub_le_advantage_signcryptROMGame_unitNonce`), refuting `SigncryptROMOneTimeINDCPA`
    on every constant group setup whenever `msgLen` is computable in unary polynomial time and
    `1 ≤ msgLen n` frequently (`not_signcryptROMOneTimeINDCPA_constSetup`).
  - `signcryptInsiderROMGame`, `signcryptInsiderAdversary`: `1`-query `IsPPT` honest-key
    sender-exposure attack achieving advantage at least
    `1 - (∑' d, setup n d * (F.order d)⁻¹).toNNReal` for both `SDSS1` and `SDSS2` across all
    prime-order groups whenever `1 ≤ msgLen n` (`advantage_signcryptInsiderROMGame_ge`), refuting
    `SigncryptInsiderROMOneTimeINDCPA` whenever `msgLen` is computable in unary polynomial time and
    `1 ≤ msgLen n` frequently (`not_signcryptInsiderROMOneTimeINDCPA`).

## Main definitions

* `Cslib.Crypto.Signcryption.signcryptConcreteError`: normalized `ℝ≥0` concrete security error
  surface.
* `Cslib.Crypto.Signcryption.signcryptZeroKeyAdversary`: universal `1`-query zero-key outsider
  adversary (neutralized by nonzero key generation).
* `Cslib.Crypto.Signcryption.signcryptUnitNonceAdversary`: universal `1`-query unit-nonce outsider
  adversary.
* `Cslib.Crypto.Signcryption.WordSigncryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.WordSigncryptInsiderAdversary.IsPPT`,
  `Cslib.Crypto.Signcryption.signcryptInsiderROMGame`,
  `Cslib.Crypto.Signcryption.SigncryptInsiderROMOneTimeINDCPA`,
  `Cslib.Crypto.Signcryption.signcryptInsiderAdversary`: insider confidentiality experiment and
  `1`-query attack exposing sender key `xA`.

## Main results

* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_cdhWord_le_nnreal`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_ddh_le_nnreal`: `ℝ≥0` concrete bounds.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_zeroQuery`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_msgLen_zero`: `0`-query and `msgLen = 0`
  exact `0` advantage boundaries.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn`:
  explicit `(t, q)` compilation bound.
* `Cslib.Crypto.Signcryption.exists_wordCDHControlBound_signcryptROMGame`,
  `Cslib.Crypto.Signcryption.exists_ddhControlBound_signcryptROMGame`: existential per-adversary
  finite-control unpackings.
* `Cslib.Crypto.Signcryption.isPPT_signcryptZeroKeyAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptZeroKeyAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_zeroKey_eq_zero`: zero-key adversary
  neutralization.
* `Cslib.Crypto.Signcryption.isPPT_signcryptUnitNonceAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptUnitNonceAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_unitNonce_eq`,
  `Cslib.Crypto.Signcryption.inv_order_sub_le_advantage_signcryptROMGame_unitNonce`,
  `Cslib.Crypto.Signcryption.not_signcryptROMOneTimeINDCPA_constSetup`: universal unit-nonce
  refutations.
* `Cslib.Crypto.Signcryption.isPPT_signcryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptInsiderROMGame_ge`,
  `Cslib.Crypto.Signcryption.not_signcryptInsiderROMOneTimeINDCPA`: insider sender-key break.

## References

* Original extensions toward `#5293` and `#4088` building on Zheng (1997) `SDSS1`/`SDSS2` from
  `CslibFrontier.Crypto.Computational.Signcryption.Scheme`; these concrete bounds, finite-control
  unpackings, and sharpness/insider witnesses are not registered entries in `manual/sources.md` or
  `references.bib`.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Normalized `ℝ≥0` concrete error surface and pointwise reductions -/

section ConcreteBounds

/-- Normalized `ℝ≥0` concrete security error for one-time outsider ROM Zheng signcryption under
stage query budgets `(q₁, q₂)`, parameter `n`, expected inverse group order `invOrderAvg`, and
CDH success bound `εCDH` (`noncomputable` due to `ℝ≥0` division). -/
@[expose] noncomputable def signcryptConcreteError (q₁ q₂ n : ℕ) (invOrderAvg εCDH : ℝ≥0) :
    ℝ≥0 :=
  ((2 * (q₁ + q₂) : ℕ) : ℝ≥0) * εCDH +
    ((4 * (q₁ + q₂) + 10 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + 10 * invOrderAvg

private theorem coe_signcryptConcreteError (q₁ q₂ n : ℕ) (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (εCDH : ℝ≥0) :
    (signcryptConcreteError q₁ q₂ n (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        εCDH : ℝ≥0∞) =
      (2 * (q₁ + q₂ : ℕ) : ℝ≥0∞) * (εCDH : ℝ≥0∞) +
        ((4 * (q₁ + q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have h2Ne : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [signcryptConcreteError, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div h2Ne,
    ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_pow,
    ENNReal.coe_toNNReal (F.expected_inv_order_ne_top (setup n))]
  push_cast
  rfl

/-- Concrete `ℝ≥0` word-CDH bound for `signcryptROMGame` in terms of `signcryptConcreteError`. -/
theorem advantage_signcryptROMGame_cdhWord_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) := by
  have hword := advantage_signcryptROMGame_cdhWord_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂
  rw [← Game.coe_succProbability_ennreal] at hword
  rw [← coe_signcryptConcreteError Q₁ Q₂ n F.toPrimeOrderGroupFamily setup] at hword
  exact ENNReal.coe_le_coe.mp hword

/-- Concrete `ℝ≥0` DDH-backed advantage bound for `signcryptROMGame`, combining
`advantage_signcryptROMGame_le` with `succProbability_cdhGame_le_advantage_ddh_add_inv_order`. -/
theorem advantage_signcryptROMGame_ddh_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    let invAvg := (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
    let D := F.toPrimeOrderGroupFamily.cdhToDDHDistinguisher
      (signcryptToCDHAdversary F v msgLen A)
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n invAvg
        (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup D n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup D n) + invAvg) := by
  intro invAvg D
  have hconc :
      Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
          (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
        signcryptConcreteError Q₁ Q₂ n invAvg
          (Game.succProbability (F.toPrimeOrderGroupFamily.cdhGame setup
            (signcryptToCDHAdversary F v msgLen A) n)) := by
    have hcdh := advantage_signcryptROMGame_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂
    rw [← coe_signcryptConcreteError Q₁ Q₂ n F.toPrimeOrderGroupFamily setup] at hcdh
    exact ENNReal.coe_le_coe.mp hcdh
  have hddh := F.toPrimeOrderGroupFamily.succProbability_cdhGame_le_advantage_ddh_add_inv_order
    setup (signcryptToCDHAdversary F v msgLen A) n
  exact hconc.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hddh zero_le) le_rfl) le_rfl)

end ConcreteBounds

/-! ### 2. Unconditional `0`-query and empty-message boundaries -/

section ZeroQueryAndEmptyMsg

private theorem runWith_signcryptOracleProb_empty (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) {kpA kpB : SigncryptKeyPair}
    (hkpA : kpA ∈ (ProbComp.eval (signcryptKeyGenProb F n d)).support)
    (hkpB : kpB ∈ (ProbComp.eval (signcryptKeyGenProb F n d)).support) (mBit : List Bool) :
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) (fun _ => none) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun k =>
        (BitString.uniformList (msgLen n)).bind fun pad =>
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun r₀ =>
            (if signcryptDen F v d r₀.val kpA.secretKey = 0 then none
             else some ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val,
                signcryptScalar F v d k r₀.val kpA.secretKey⟩,
             Function.update
               (Function.update (fun _ => (none : Option (List Bool)))
                 (.kdf, F.smul (d, k, kpB.publicKey)) (some pad))
               (.hash, encSigncryptHashQuery ⟨F.smul (d, k, kpB.publicKey), mBit⟩)
               (some (encNat r₀.val))) := by
  obtain ⟨hA1, hA2, _, _⟩ := mem_support_signcryptKeyGenProb hkpA
  obtain ⟨_, _, _, hyBne⟩ := mem_support_signcryptKeyGenProb hkpB
  have hxA : kpA.secretKey % F.order d ≠ 0 := by
    rw [Nat.mod_eq_of_lt hA2]
    exact Nat.ne_of_gt hA1
  have houter : ((kpB.publicKey != F.encode d 0) && (kpA.secretKey % F.order d != 0)) = true := by
    simp [hyBne, hxA]
  simp only [signcryptOracleProb, ite_eq_left houter, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := F.mem_support_sampleNonzeroExp n d hk
  have hkNe : k % F.order d ≠ 0 := by
    rw [Nat.mod_eq_of_lt hk2]
    exact Nat.ne_of_gt hk1
  have hinner : ((kpB.publicKey != F.encode d 0) && (kpA.secretKey % F.order d != 0) &&
      (k % F.order d != 0)) = true := by
    simp [hyBne, hxA, hkNe]
  simp only [signcryptOracleWithNonce, ite_eq_left hinner, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    RandomOracle.answer, romDist, BitString.eval_sampleList, pmf_norm, Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
  rw [Function.update_of_ne (fun h => by cases h)]
  simp only [pmf_norm, Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
  simp only [List.take_of_length_le (BitString.length_of_mem_support_uniformList hpad).le,
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt r₀).le), ofBits_encNat,
    Nat.mod_eq_of_lt (ZMod.val_lt r₀), signcryptWithCoinsDet]
  by_cases hden : signcryptDen F v d r₀.val kpA.secretKey = 0 <;> simp [hden, hxA, hkNe]

/-- **Unconditional `0`-query exact boundary:** any adversary over any `PrimeOrderGroupFamily`
that makes `0` random-oracle queries in both `choose` and `guess` achieves distinguishing
advantage `0` regardless of computational runtime. -/
theorem advantage_signcryptROMGame_zeroQuery (F : PrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded 0)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded 0) :
    Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n) = 0 := by
  have heq : signcryptROMGame F v setup msgLen A false n =
      signcryptROMGame F v setup msgLen A true n := by
    refine PMF.bind_congr_on_support _ _ _ fun d hd =>
      PMF.bind_congr_on_support _ _ _ fun kpA hkpA =>
      PMF.bind_congr_on_support _ _ _ fun kpB hkpB =>
      PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ hch => ?_
    obtain ⟨_, _, hpkA, _⟩ := mem_support_signcryptKeyGenProb hkpA
    obtain ⟨_, _, hpkB, _⟩ := mem_support_signcryptKeyGenProb hkpB
    have hQ₁' : (A.choose n ⟨d, kpA.publicKey, kpB.publicKey⟩).IsQueryBounded 0 := by
      rw [hpkA, hpkB]
      exact hQ₁ d hd _ _
    have hcache : cache₁ = fun _ => none :=
      ProbOracleComp.snd_eq_of_mem_support_runWith_zero _ hQ₁' _ hch
    subst hcache
    by_cases hlen : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hlen, and_self, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      have hbody (mBit : List Bool) :
          ((ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit)
            (fun _ => none)).bind fun res => res.1.elim (PMF.pure false) fun ct =>
              (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
                (A.guess ⟨n, ⟨d, kpA.publicKey, kpB.publicKey⟩, ct, choice.state⟩)
                res.2).bind fun x => PMF.pure x.1) =
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun k =>
            (BitString.uniformList (msgLen n)).bind fun ctStar =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
                if signcryptDen F v d r₀.val kpA.secretKey = 0 then PMF.pure false
                else (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
                  (A.guess ⟨n, ⟨d, kpA.publicKey, kpB.publicKey⟩,
                    ⟨ctStar, r₀.val, signcryptScalar F v d k r₀.val kpA.secretKey⟩, choice.state⟩)
                  (fun _ => none)).map Prod.fst := by
        rw [runWith_signcryptOracleProb_empty F v d msgLen n hkpA hkpB mBit]
        simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        have hxor : PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
            (BitString.uniformList (msgLen n)) = BitString.uniformList (msgLen n) := by
          simpa only [BitString.listXor_pair_comm (msgLen n) mBit] using
            BitString.uniformList_map_listXor (msgLen n) mBit
        conv_rhs => rw [← hxor, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun pad _ =>
          PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
        by_cases hden : signcryptDen F v d r₀.val kpA.secretKey = 0
        · simp [hden]
        · simp only [hden, ↓reduceIte, Option.elim_some]
          have hQ₂' : (A.guess ⟨n, ⟨d, kpA.publicKey, kpB.publicKey⟩,
              ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val,
                signcryptScalar F v d k r₀.val kpA.secretKey⟩, choice.state⟩).IsQueryBounded 0 := by
            rw [hpkA, hpkB] at hch ⊢
            exact hQ₂ d hd _ _ _ _ _ _ choice (fun _ => none)
              (signcryptScalar_lt F v d k r₀.val kpA.secretKey) (ZMod.val_lt r₀)
              (BitString.length_listXor _ _) hch
          simpa only [PMF.map, Function.comp_def, PMF.bind_pure_comp] using
            ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ hQ₂' _ _
      exact (hbody choice.leftMessage).trans (hbody choice.rightMessage).symm
    · simp only [hlen, ↓reduceIte]
  rw [heq, Game.advantage_self]

/-- **Degenerate `msgLen n = 0` boundary:** when the challenge length is `0`, `m₀ = [] = m₁` on
every accepted pair, so every adversary has exact distinguishing advantage `0`. -/
theorem advantage_signcryptROMGame_msgLen_zero (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} (A : WordSigncryptAdversary F) {n : ℕ}
    (hm0 : msgLen n = 0) :
    Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n) = 0 := by
  have heq : signcryptROMGame F v setup msgLen A false n =
      signcryptROMGame F v setup msgLen A true n := by
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun kpA _ =>
      PMF.bind_congr_on_support _ _ _ fun kpB _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨choice, _⟩ _ => ?_
    dsimp only
    by_cases hlen : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hlen, and_self, ↓reduceIte]
      rcases hlen with ⟨h0, h1⟩
      rw [hm0] at h0 h1
      simp [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp h1]
    · simp only [hlen, ↓reduceIte]
  rw [heq, Game.advantage_self]

end ZeroQueryAndEmptyMsg

/-! ### 3. Explicit `(t, q)` compilation from `ComputesOracleInTimeAndQueriesOn` -/

section TimeAndQueryCompilation

/-- **Explicit `(t, q)` compilation onto `advantage_signcryptROMGame_cdhWord_le_nnreal`:** derives
valid stage query bounds `(Q₁, Q₂)` from `ComputesOracleInTimeAndQueriesOn` on `A.choose` and
query bound `q₂` on `A.guess`, avoiding manual support quantification over `choice` and `oracle`
(this does not produce a runtime or finite-control bound for `signcryptToWordCDHAdversary`). -/
theorem advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    {n descLen elemLen ordLen : ℕ}
    (hbD : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descLen)
    (hbE : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemLen)
    (hbO : ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ ordLen)
    {t₁ q₁ q₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn
      (encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) encSigncryptChoice
      (fun x => t₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => q₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => A.choose x.1 x.2))
    (hGuess : ∀ p : SigncryptGuessInput F.toPrimeOrderGroupFamily,
      (A.guess p).IsQueryBounded (q₂ (encSigncryptGuessInput F.toPrimeOrderGroupFamily p).length)) :
    let L₁ := signcryptChooseInputLen n descLen elemLen
    let Q₁ := stepEnvelope q₁ L₁
    let stLen := stepEnvelope t₁ L₁
    let Q₂ := stepEnvelope q₂ (signcryptGuessInputLen n descLen elemLen ordLen (msgLen n) stLen)
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) := by
  intro L₁ Q₁ stLen Q₂
  refine advantage_signcryptROMGame_cdhWord_le_nnreal F v setup msgLen A n Q₁ Q₂ ?_ ?_
  · intro d hd yA yB
    exact (hChoose.2 (n, ⟨d, F.encode d yA, F.encode d yB⟩)).mono
      (le_stepEnvelope q₁ (length_encChooseInput_le (hbD d hd) (hbE d hd yA) (hbE d hd yB)))
  · intro d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup
    have hout := hChoose.1.length_le (n, ⟨d, F.encode d yA, F.encode d yB⟩)
      oracle (fun _ => none) cache₁ hsup
    have hlen1 := length_encChooseInput_le (n := n) (hbD d hd) (hbE d hd yA) (hbE d hd yB)
    have hst : choice.state.length ≤ stLen :=
      length_state_le_of_encSigncryptChoice_le (hout.trans (le_stepEnvelope t₁ hlen1))
    have hlen2 := length_encGuessInput_le (n := n) (hbD d hd) (hbE d hd yA) (hbE d hd yB)
      (hbO d hd) hr.le hs.le hct.le hst
    exact (hGuess _).mono (le_stepEnvelope q₂ hlen2)

end TimeAndQueryCompilation

/-! ### 4. Existential per-adversary `ControlProfile` unpackings -/

section ControlProfileBounds

/-- **Existential per-adversary finite-control unpacking (word-CDH, intermediate step toward
`#4088`, `#5285`, `#5293`):** given `v`, unary poly-time `msgLen`, and uniform strict oracle-PPT
`A`, `A.IsPPT` unpacks into a `setup`/`εCDH`-independent polynomially bounded `ControlProfile` `B`
via `exists_withinControlProfile_of_isPPTOn`, and every polynomial description envelope `Bdesc`
admits `setup`/`εCDH`-independent polynomial query schedules `(Q₁, Q₂)` such that any
`Game.SuccWithin` bound `εCDH` under `WithinWordCDHControl` transfers to `signcryptROMGame` (no
explicit oracle-machine finite-control overhead map from adversary resources to `B` is constructed;
oracle-budget lifting is left to `#4088`/`#5285`). -/
theorem exists_wordCDHControlBound_signcryptROMGame
    {F : DecodablePrimeOrderGroupFamily} (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {Bdesc : ℕ → ℕ}, PolynomiallyBounded Bdesc →
        ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
          ∀ {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0},
            Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
              (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH →
            (∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n) →
            ∀ n, Game.advantage
                (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
                (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
              signcryptConcreteError (Q₁ n) (Q₂ n) n
                (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal (εCDH n B) := by
  obtain ⟨B, hBprof, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_signcryptToWordCDHAdversary F v hmsgLen hA)
  refine ⟨B, hBprof, fun {Bdesc} hBPoly => ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ :=
    exists_signcryptQueryBounds_of_isPPT F.toPrimeOrderGroupFamily hmsgLen.polynomiallyBounded
      hBPoly hA
  refine ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, fun hCDH hB n => ?_⟩
  have hconc := advantage_signcryptROMGame_cdhWord_le_nnreal F v _ msgLen A n (Q₁ n) (Q₂ n)
    (fun d hd => hq₁ n d (hB n d hd))
    (fun d hd yA yB s r ct o ch c₁ hs hr =>
      hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le)
  have hcdh := hCDH n B (signcryptToWordCDHAdversary F v msgLen A) (hw n)
  exact hconc.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hcdh zero_le) le_rfl) le_rfl)

/-- **Existential per-adversary finite-control unpacking (DDH, intermediate step toward
`#4088`, `#5285`, `#5293`):** given `v`, unary poly-time `msgLen`, and uniform strict oracle-PPT
`A`, `A.IsPPT` unpacks into a `setup`/`εDDH`-independent polynomially bounded `ControlProfile` `B`
via `exists_withinControlProfile_of_isPPTOn`, and every polynomial description envelope `Bdesc`
admits `setup`/`εDDH`-independent polynomial query schedules `(Q₁, Q₂)` such that any
`Game.IndistinguishableWithin` bound `εDDH` under `WithinDDHControl` transfers to `signcryptROMGame`
(no explicit oracle-machine finite-control overhead map from adversary resources to `B` is
constructed; oracle-budget lifting is left to `#4088`/`#5285`). -/
theorem exists_ddhControlBound_signcryptROMGame
    {F : DecodablePrimeOrderGroupFamily} (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {Bdesc : ℕ → ℕ}, PolynomiallyBounded Bdesc →
        ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
          ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
            Game.IndistinguishableWithin (F.toPrimeOrderGroupFamily.ddhRealGame setup)
              (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
              (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
            (∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n) →
            ∀ n,
              let invAvg := (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
              Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
                  (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
                signcryptConcreteError (Q₁ n) (Q₂ n) n invAvg (εDDH n B + invAvg) := by
  obtain ⟨B, hBprof, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (F.toPrimeOrderGroupFamily.isPPT_cdhToDDHDistinguisher
      (isPPT_signcryptToCDHAdversary F v hmsgLen hA))
  refine ⟨B, hBprof, fun {Bdesc} hBPoly => ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ :=
    exists_signcryptQueryBounds_of_isPPT F.toPrimeOrderGroupFamily hmsgLen.polynomiallyBounded
      hBPoly hA
  refine ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, fun {setup} {εDDH} hDDH hB n => ?_⟩
  have hconc := advantage_signcryptROMGame_ddh_le_nnreal F v setup msgLen A n (Q₁ n) (Q₂ n)
    (fun d hd => hq₁ n d (hB n d hd))
    (fun d hd yA yB s r ct o ch c₁ hs hr =>
      hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le)
  have hddh := hDDH n B
    (F.toPrimeOrderGroupFamily.cdhToDDHDistinguisher (signcryptToCDHAdversary F v msgLen A))
    (hw n)
  exact hconc.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hddh le_rfl) zero_le) le_rfl) le_rfl)

end ControlProfileBounds

/-! ### 5. Shared unmasking infrastructure and universal / insider sharpness witnesses -/

section SharpnessWitnesses

private def zeroBits (m : ℕ) : List Bool :=
  List.replicate m false

private def oneBits (m : ℕ) : List Bool :=
  List.replicate m true

@[fun_prop] private theorem computableInPolyTime_zeroBits {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime (fun n => zeroBits (msgLen n)) encUnary encBits := by
  unfold zeroBits
  realize_ppt

@[fun_prop] private theorem computableInPolyTime_oneBits {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime (fun n => oneBits (msgLen n)) encUnary encBits := by
  unfold oneBits
  realize_ppt

private theorem decide_xor_xor_oneBits {m : ℕ} (hm : 1 ≤ m) (bit : Bool) (pad : List Bool) :
    let mBit := if bit then oneBits m else zeroBits m
    decide (BitString.listXor m [BitString.listXor m [mBit, pad], pad] = oneBits m) = bit := by
  intro mBit
  have hmBit : mBit.length = m := by cases bit <;> simp [mBit, zeroBits, oneBits]
  rw [BitString.listXor_pair_comm m _ pad, BitString.listXor_pair_comm m mBit pad,
    BitString.listXor_pair_self_left_of_length pad hmBit]
  cases bit
  · refine decide_eq_false fun h => ?_
    have h0 := congrArg List.head? h
    rcases m, hm with _ | m
    · omega
    · simp [mBit, zeroBits, oneBits, List.replicate_succ] at h0
  · simp [mBit]

private def signcryptDenZMod (v : Variant) {q : ℕ} (xA r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => r + xA
  | .sdss2 => 1 + xA * r

private def signcryptBadHash (v : Variant) {q : ℕ} (xA : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => -xA
  | .sdss2 => -xA⁻¹

private theorem signcryptDenZMod_eq_zero_iff (v : Variant) {q : ℕ} [Fact q.Prime]
    (xA r : ZMod q) :
    signcryptDenZMod v xA r = 0 ↔ (v = .sdss1 ∨ xA ≠ 0) ∧ r = signcryptBadHash v xA := by
  cases v with
  | sdss1 =>
    simpa [signcryptDenZMod, signcryptBadHash] using eq_neg_iff_add_eq_zero.symm
  | sdss2 =>
    by_cases hx : xA = 0
    · simp [signcryptDenZMod, hx]
    · simp only [signcryptDenZMod, signcryptBadHash, reduceCtorEq, hx, ne_eq, not_false_eq_true,
        or_true, true_and]
      refine ⟨fun h => ?_, fun h => by simp [h, mul_neg, mul_inv_cancel₀ hx]⟩
      calc r = xA⁻¹ * (xA * r) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
        _ = -xA⁻¹ := by rw [add_eq_zero_iff_eq_neg'.mp h, mul_neg, mul_one]

open Classical in
private theorem prob_signcryptDen_eq_zero_le (v : Variant) {q : ℕ} [Fact q.Prime] (xA : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      PMF.pure (decide (signcryptDenZMod v xA r = 0))) true ≤ (q : ℝ≥0∞)⁻¹ := by
  simpa only [ZMod.card] using
    Probability.PMF.uniformOfFintype_bind_pure_apply_true_le (α := ZMod q)
      (E := fun r => decide (signcryptDenZMod v xA r = 0)) fun r₁ hr₁ r₂ hr₂ => by
        rw [Set.mem_ofPred_eq, decide_eq_true_eq, signcryptDenZMod_eq_zero_iff] at hr₁ hr₂
        exact hr₁.2.trans hr₂.2.symm

private noncomputable def oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F) :
    FunctionOracleComp SigncryptOp Bool := do
  let m := msgLen input.secParam
  let mask ← List.take m <$> ProbOracleComp.query (.kdf, (guardKey input).2)
  let m' := BitString.listXor m [input.ciphertext.ct, mask]
  return (guardKey input).1 && decide (m' = oneBits m)

private theorem isQueryBounded_oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F) :
    (oneKdfGuess F msgLen guardKey input).IsQueryBounded 1 := by
  dsimp only [oneKdfGuess]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact .liftBind _ _ 0 fun _ => .pure _ 0

private theorem runWith_oneKdfGuess_of_match (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (guardKey : SigncryptGuessInput F → Bool × List Bool)
    (n : ℕ) (pks : SigncryptPublicKeys F) (rVal sVal : ℕ) (bit : Bool) (hm : 1 ≤ msgLen n)
    {pad : List Bool} (hpad : pad.length = msgLen n)
    (cache : RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool)
    (shared : List Bool)
    (hmatch : let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
      guardKey ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩ =
        (true, shared))
    (hcache : cache (.kdf, shared) = some pad) :
    let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (oneKdfGuess F msgLen guardKey
        ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩)
      cache).map Prod.fst = PMF.pure bit := by
  intro mBit
  have hgk : guardKey ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩ =
      (true, shared) := hmatch
  simp only [oneKdfGuess, hgk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, RandomOracle.answer, hcache,
    Bool.true_and, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq,
    List.take_of_length_le hpad.le, PMF.map]
  exact congrArg PMF.pure (decide_xor_xor_oneBits hm bit pad)

private theorem runWith_oneKdfGuess_of_false (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F)
    (cache : RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool)
    (hfalse : (guardKey input).1 = false) :
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (oneKdfGuess F msgLen guardKey input) cache).map Prod.fst = PMF.pure false := by
  simp only [oneKdfGuess, hfalse, Bool.false_and, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

private theorem isOraclePPTOn_oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {α : Type} {enc : α ↪ List Bool} {toGuess : α → SigncryptGuessInput F}
    {ok : α → Bool} {key : α → List Bool}
    (htoGuess : ComputableInPolyTime toGuess enc (encSigncryptGuessInput F))
    (hok : ComputableInPolyTime ok enc encBool)
    (hkey : ComputableInPolyTime key enc encBits) :
    IsOraclePPTOn (Operation := SigncryptOp) enc encBool
      (fun a => oneKdfGuess F msgLen (fun _ => (ok a, key a)) (toGuess a)) := by
  have hlim : ComputableInPolyTime (fun a => msgLen (toGuess a).secParam) enc encUnary := by
    have hsec : ComputableInPolyTime (fun a => (toGuess a).secParam) enc encUnary := by
      fun_prop
    exact hmsgLen.comp hsec
  have hq : IsOraclePPTOn (Operation := SigncryptOp) enc encBits
      (fun a => List.take (msgLen (toGuess a).secParam) <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, key a)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf hkey hlim
  have hpost : ComputableInPolyTime (fun p : α × List Bool =>
      ok p.1 && decide (BitString.listXor (msgLen (toGuess p.1).secParam)
        [(toGuess p.1).ciphertext.ct, p.2] =
          oneBits (msgLen (toGuess p.1).secParam)))
      (encProd enc encBits) encBool := by
    realize_ppt
  exact (hq.map_with (f := fun a pad =>
    ok a && decide (BitString.listXor (msgLen (toGuess a).secParam)
      [(toGuess a).ciphertext.ct, pad] =
        oneBits (msgLen (toGuess a).secParam))) hpost).congr fun a _ _ _ => by
    simp [oneKdfGuess, bind_pure_comp]

private noncomputable def signcryptConstChooseEval (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool)
    (xA xB k : ℕ) (pad : List Bool) (r₀ : ZMod (F.order d)) : Game :=
  if signcryptDen F v d r₀.val xA = 0 then PMF.pure false
  else
    let yAWord := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
    let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
    let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
    let shared := F.smul (d, k, yBWord)
    let cache₂ := Function.update
      (Function.update (fun _ => (none : Option (List Bool))) (.kdf, shared) (some pad))
      (.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
    (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (guessFn ⟨n, ⟨d, yAWord, yBWord⟩,
        ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val,
          signcryptScalar F v d k r₀.val xA⟩, []⟩ xA) cache₂).map Prod.fst

private theorem eval_constChoose_signcryptOracleD (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool) :
    ((ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpA =>
      (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey
            (if bit then oneBits (msgLen n) else zeroBits (msgLen n)))
          (fun _ => none)).bind fun res =>
          res.1.elim (PMF.pure false) fun ct =>
            (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
              (guessFn ⟨n, ⟨d, kpA.publicKey, kpB.publicKey⟩, ct, []⟩ kpA.secretKey)
              res.2).map Prod.fst) =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun xA =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun xB =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun k =>
            (BitString.uniformList (msgLen n)).bind fun pad =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
                signcryptConstChooseEval F v d msgLen n bit guessFn xA xB k pad r₀) := by
  have hmk {x : ℕ} (hx : x ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
      (⟨F.encode d ((x : ZMod (F.order d)) • F.generator d), x⟩ : SigncryptKeyPair) ∈
        (ProbComp.eval (signcryptKeyGenProb F n d)).support := by
    simp only [signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, F.smul_encode]
    exact ⟨x, hx, rfl⟩
  simp only [signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, F.smul_encode, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun xA hxA =>
    PMF.bind_congr_on_support _ _ _ fun xB hxB => ?_
  rw [runWith_signcryptOracleProb_empty F v d msgLen n (hmk hxA) (hmk hxB)]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k _ =>
    PMF.bind_congr_on_support _ _ _ fun pad _ =>
    PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
  by_cases hden : signcryptDen F v d r₀.val xA = 0 <;>
    simp [signcryptConstChooseEval, hden, PMF.map, Function.comp_def]

/-! #### 5a. Neutralized zero-key adversary and universal unit-nonce `1`-query attack -/

/-- Universal `1`-query outsider adversary reading `input.publicKeys.groupParameters` dynamically:
selects `(0^m, 1^m)`, queries `.kdf` at `F.encode d 0`, and attempts to recover `mBit` when
`yB = F.encode d 0` (neutralized to advantage `0` by nonzero key generation). -/
noncomputable def signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ) :
    WordSigncryptAdversary F where
  choose n _ := pure ⟨zeroBits (msgLen n), oneBits (msgLen n), []⟩
  guess := oneKdfGuess F msgLen fun input =>
    let zeroWord := F.encode input.publicKeys.groupParameters 0
    (input.publicKeys.receiverPublicKey == zeroWord, zeroWord)

/-- `signcryptZeroKeyAdversary F msgLen` is uniform strict oracle PPT whenever `msgLen` is
computable in unary polynomial time. -/
theorem isPPT_signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptZeroKeyAdversary F msgLen).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F =>
        (⟨zeroBits (msgLen x.1), oneBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hok : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        inp.publicKeys.receiverPublicKey == F.encode inp.publicKeys.groupParameters 0)
        (encSigncryptGuessInput F) encBool := by
      realize_ppt
    have hkey : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        F.encode inp.publicKeys.groupParameters 0) (encSigncryptGuessInput F) encBits := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen ComputableInPolyTime.id' hok hkey).congr
      fun inp _ _ _ => rfl

/-- `signcryptZeroKeyAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F) :
    ((signcryptZeroKeyAdversary F msgLen).choose n pks).IsQueryBounded 0 ∧
      ((signcryptZeroKeyAdversary F msgLen).guess inp).IsQueryBounded 1 := by
  dsimp only [signcryptZeroKeyAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

/-- Because `signcryptKeyGenProb` only generates nonzero keys (`yB ≠ F.encode d 0`),
`signcryptZeroKeyAdversary` achieves exact distinguishing advantage `0` for every setup and
message length. -/
theorem advantage_signcryptROMGame_zeroKey_eq_zero (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) :
    Game.advantage (signcryptROMGame F v setup msgLen
        (signcryptZeroKeyAdversary F msgLen) false n)
      (signcryptROMGame F v setup msgLen
        (signcryptZeroKeyAdversary F msgLen) true n) = 0 := by
  have hfalse (bit : Bool) : signcryptROMGame F v setup msgLen
      (signcryptZeroKeyAdversary F msgLen) bit n = PMF.pure false := by
    simp only [signcryptROMGame, signcryptZeroKeyAdversary, zeroBits, oneBits,
      List.length_replicate, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbOracleComp.runWith_pure, PMF.pure_bind, and_self, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun d _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun kpA _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun kpB hkpB =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨cStar, cache₂⟩ _ => ?_
    have hyB : kpB.publicKey ≠ F.encode d 0 := (mem_support_signcryptKeyGenProb hkpB).2.2.2
    cases cStar with
    | none => rfl
    | some ct =>
      simpa only [Option.elim_some, PMF.map, Function.comp_def, PMF.bind_pure_comp] using
        runWith_oneKdfGuess_of_false F msgLen (romDist F msgLen n d) _
          ⟨n, ⟨d, kpA.publicKey, kpB.publicKey⟩, ct, []⟩ cache₂
          (by simp [beq_eq_false_iff_ne.mpr hyB])
  rw [hfalse false, hfalse true, Game.advantage_self]

/-- Universal `1`-query outsider adversary selecting `(0^m, 1^m)` and querying `.kdf` at the
receiver public key `yB`, recovering `mBit` whenever the signcryption nonce hits `k = 1`
(`1 • yB = yB`) and the ciphertext is accepted (`signcryptDen ≠ 0`). -/
noncomputable def signcryptUnitNonceAdversary (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ) :
    WordSigncryptAdversary F where
  choose n _ := pure ⟨zeroBits (msgLen n), oneBits (msgLen n), []⟩
  guess := oneKdfGuess F msgLen fun input => (true, input.publicKeys.receiverPublicKey)

/-- `signcryptUnitNonceAdversary F msgLen` is uniform strict oracle PPT whenever `msgLen` is
computable in unary polynomial time. -/
theorem isPPT_signcryptUnitNonceAdversary (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptUnitNonceAdversary F msgLen).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F =>
        (⟨zeroBits (msgLen x.1), oneBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hok : ComputableInPolyTime (fun _ : SigncryptGuessInput F => true)
        (encSigncryptGuessInput F) encBool := by
      realize_ppt
    have hkey : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        inp.publicKeys.receiverPublicKey) (encSigncryptGuessInput F) encBits := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen ComputableInPolyTime.id' hok hkey).congr
      fun inp _ _ _ => rfl

/-- `signcryptUnitNonceAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptUnitNonceAdversary (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F) :
    ((signcryptUnitNonceAdversary F msgLen).choose n pks).IsQueryBounded 0 ∧
      ((signcryptUnitNonceAdversary F msgLen).guess inp).IsQueryBounded 1 := by
  dsimp only [signcryptUnitNonceAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

private theorem signcryptDen_eq_zero_iff (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (xA : ℕ) (r₀ : ZMod (F.order d)) :
    signcryptDen F v d r₀.val xA = 0 ↔ signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0 := by
  have hcast : ((signcryptDen F v d r₀.val xA : ℕ) : ZMod (F.order d)) =
      signcryptDenZMod v (xA : ZMod (F.order d)) r₀ := by
    rw [natCast_signcryptDen, ZMod.natCast_zmod_val]
    cases v <;> rfl
  have hval : ZMod.val (signcryptDenZMod v (xA : ZMod (F.order d)) r₀) =
      signcryptDen F v d r₀.val xA := by
    rw [← hcast, ZMod.val_natCast_of_lt (signcryptDen_lt F v d r₀.val xA)]
  exact ⟨fun h0 => ZMod.val_injective _ (hval.trans (h0.trans ZMod.val_zero.symm)),
    fun h0 => hval.symm.trans ((congrArg ZMod.val h0).trans ZMod.val_zero)⟩

open Classical in
private theorem prob_signcryptDen_ne_zero (v : Variant) {q : ℕ} [Fact q.Prime]
    {xA : ZMod q} (hxA : xA ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      PMF.pure (decide (signcryptDenZMod v xA r ≠ 0))) true =
      ((q - 1 : ℕ) : ℝ≥0∞) / q := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hqT : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hnot : (fun r => decide (signcryptDenZMod v xA r ≠ 0)) =
      fun r => !decide (signcryptBadHash v xA = r) := funext fun r => by
    simp [signcryptDenZMod_eq_zero_iff, hxA, @eq_comm _ (signcryptBadHash v xA)]
  change ((PMF.uniformOfFintype (ZMod q)).map
    fun r => decide (signcryptDenZMod v xA r ≠ 0)) true = _
  rw [hnot, Probability.PMF.map_not_true, ← PMF.bind_pure_comp]
  dsimp only [Function.comp_def]
  rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  refine (ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr hq0) ?_).symm
  rw [div_eq_mul_inv, ← add_one_mul, ← Nat.cast_add_one,
    Nat.sub_add_cancel (Fact.out : q.Prime).pos, ENNReal.mul_inv_cancel hq0 hqT]

open Classical in
private theorem signcryptUnitNonce_setupD_true_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptUnitNonceAdversary F msgLen) true n true =
      signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptUnitNonceAdversary F msgLen) false n true +
        (((F.order d - 1 : ℕ) : ℝ≥0∞) / F.order d) *
          ProbComp.eval (F.sampleNonzeroExp n d) 1 := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let c₀ : ℝ≥0∞ := ((F.order d - 1 : ℕ) : ℝ≥0∞) / F.order d
  let evalBit (b : Bool) := signcryptConstChooseEval F v d msgLen n b
    fun inp _ => (signcryptUnitNonceAdversary F msgLen).guess inp
  let rest (b : Bool) (xA : ℕ) : Game := (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun xB =>
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun k => (BitString.uniformList (msgLen n)).bind
      fun pad => (PMF.uniformOfFintype (ZMod (F.order d))).bind (evalBit b xA xB k pad)
  have hgame (b : Bool) : signcryptROMGame F v (fun _ => PMF.pure d) msgLen
      (signcryptUnitNonceAdversary F msgLen) b n =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind (rest b) := by
    have hev := eval_constChoose_signcryptOracleD F v d msgLen n b
      fun inp _ => (signcryptUnitNonceAdversary F msgLen).guess inp
    simp only [signcryptUnitNonceAdversary, PMF.map, Function.comp_def] at hev
    simpa only [rest, evalBit, signcryptROMGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, signcryptUnitNonceAdversary, ProbOracleComp.runWith_pure, zeroBits, oneBits,
      List.length_replicate, and_self, ↓reduceIte] using hev
  have hconst {α : Type} (μ : PMF α) (f g : α → Game) (c : ℝ≥0∞)
      (hle : ∀ a ∈ μ.support, f a true = g a true + c) :
      (μ.bind f) true = (μ.bind g) true + c := by
    rw [← one_mul c, ← PMF.tsum_coe μ, ← ENNReal.tsum_mul_right, PMF.bind_apply,
      PMF.bind_apply, ← tsum_add]
    exact tsum_congr fun a => if ha : a ∈ μ.support then by rw [hle a ha, mul_add]
      else by simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp ha)]
  rw [hgame true, hgame false]
  refine hconst _ _ _ _ fun xA hxA => hconst _ _ _ _ fun xB hxB => ?_
  rw [show c₀ * ProbComp.eval (F.sampleNonzeroExp n d) 1 =
    ∑' k, ProbComp.eval (F.sampleNonzeroExp n d) k * if k = 1 then c₀ else 0 by
    simp [mul_ite, tsum_ite_eq, mul_comm c₀], PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_congr fun k => if hk : k ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support then ?_
    else by simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hk)]
  rw [← mul_add]
  refine congrArg (_ * ·) (hconst _ _ _ _ fun pad hpad => ?_)
  let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
  by_cases hk1 : k = 1
  · subst hk1
    dsimp only [c₀]
    rw [ite_eq_left rfl,
      ← prob_signcryptDen_ne_zero v (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hxA),
      PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_congr fun r₀ => ?_
    rw [← mul_add]
    by_cases hden : signcryptDen F v d r₀.val xA = 0
    · simp [evalBit, signcryptConstChooseEval, hden,
        (signcryptDen_eq_zero_iff F v d xA r₀).mp hden]
    · have hrun (b : Bool) : evalBit b xA xB 1 pad r₀ = PMF.pure b := by
        dsimp only [evalBit, signcryptConstChooseEval, signcryptUnitNonceAdversary]
        rw [ite_eq_right hden]
        exact runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d) _ n _ r₀.val _ b hm
          (BitString.length_of_mem_support_uniformList hpad) _ yBWord rfl
          (by rw [Function.update_of_ne (fun h => by cases h),
            show F.smul (d, 1, yBWord) = yBWord by simp [yBWord, F.smul_encode],
            Function.update_self])
      simp [hrun true, hrun false, mt (signcryptDen_eq_zero_iff F v d xA r₀).mpr hden]
  · rw [ite_eq_right hk1, add_zero]
    refine congrArg (fun f => ((PMF.uniformOfFintype _).bind f) true) (funext fun r₀ => ?_)
    by_cases hden : signcryptDen F v d r₀.val xA = 0
    · simp [evalBit, signcryptConstChooseEval, hden]
    · have hsharedNe : F.smul (d, k, yBWord) ≠ yBWord := fun h => hk1 <| by
        rw [F.smul_encode, smul_smul] at h
        have hmul := mul_right_cancel₀ (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hxB)
          ((F.smul_generator_injective d (F.encode_injective d h)).trans (one_mul _).symm)
        simpa only [ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hk).2,
          ZMod.val_one] using congrArg ZMod.val hmul
      have hrun (b : Bool) : evalBit b xA xB k pad r₀ =
          (BitString.uniformList (msgLen n)).map fun w => decide (w = oneBits (msgLen n)) := by
        dsimp only [evalBit, signcryptConstChooseEval, signcryptUnitNonceAdversary]
        simp only [hden, ↓reduceIte, oneKdfGuess, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          Bool.true_and, pmf_norm]
        rw [RandomOracle.answer_of_none _ _ _ (by
          rw [Function.update_of_ne (fun h => by cases h),
            Function.update_of_ne (fun h => hsharedNe (Prod.mk.inj h).2.symm)])]
        simp only [romDist, BitString.eval_sampleList, pmf_norm, Prod.map_apply, id_eq]
        let ct :=
          BitString.listXor (msgLen n) [if b then oneBits (msgLen n) else zeroBits (msgLen n), pad]
        have hxor : (BitString.uniformList (msgLen n)).map
            (fun mask => BitString.listXor (msgLen n) [ct, mask]) =
            BitString.uniformList (msgLen n) := by
          simpa only [BitString.listXor_pair_comm (msgLen n) ct] using
            BitString.uniformList_map_listXor (msgLen n) ct
        conv_rhs => rw [← hxor, PMF.map_comp, ← PMF.bind_pure_comp]
        exact PMF.bind_congr_on_support _ _ _ fun mask hmask => by
          simp [ct, List.take_of_length_le (BitString.length_of_mem_support_uniformList hmask).le]
      exact (hrun true).trans (hrun false).symm

/-- Exact distinguishing advantage of `signcryptUnitNonceAdversary F msgLen` on
`setup n = PMF.pure d` whenever `1 ≤ msgLen n`:
`(((F.order d - 1 : ℕ) : ℝ≥0) / F.order d) *`
`(ProbComp.eval (F.sampleNonzeroExp n d) 1).toNNReal`. -/
theorem advantage_signcryptROMGame_unitNonce_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptUnitNonceAdversary F msgLen) false n)
      (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptUnitNonceAdversary F msgLen) true n) =
      (((F.order d - 1 : ℕ) : ℝ≥0) / F.order d) *
        (ProbComp.eval (F.sampleNonzeroExp n d) 1).toNNReal := by
  have heq := signcryptUnitNonce_setupD_true_eq F v d hm
  have hordNe : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  ennreal_to_nnreal at heq
  rw [Game.advantage_comm, Game.advantage_eq_tsub_of_le]
  · exact (congrArg (· - _) heq).trans (add_tsub_cancel_left _ _)
  · exact le_self_add.trans_eq heq.symm

/-- Explicit `(∑' d, setup n d * (F.order d)⁻¹).toNNReal - 1 / 2 ^ n` advantage lower bound for
`signcryptUnitNonceAdversary` across arbitrary `setup` whenever `1 ≤ msgLen n`. -/
theorem inv_order_sub_le_advantage_signcryptROMGame_unitNonce (F : PrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal - 1 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (signcryptROMGame F v setup msgLen
          (signcryptUnitNonceAdversary F msgLen) false n)
        (signcryptROMGame F v setup msgLen
          (signcryptUnitNonceAdversary F msgLen) true n) := by
  have hgap :
      signcryptROMGame F v setup msgLen (signcryptUnitNonceAdversary F msgLen) true n true =
        signcryptROMGame F v setup msgLen (signcryptUnitNonceAdversary F msgLen) false n true +
          ∑' d, setup n d * ((((F.order d - 1 : ℕ) : ℝ≥0∞) / F.order d) *
            ProbComp.eval (F.sampleNonzeroExp n d) 1) := by
    have hfib (b : Bool) : signcryptROMGame F v setup msgLen (signcryptUnitNonceAdversary F msgLen)
        b n = (setup n).bind fun d => signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptUnitNonceAdversary F msgLen) b n := by
      simp only [signcryptROMGame, PMF.pure_bind]
    rw [hfib true, hfib false, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    exact tsum_congr fun d => by rw [signcryptUnitNonce_setupD_true_eq F v d hm, mul_add]
  have hpt (d : F.Desc) : (F.order d : ℝ≥0∞)⁻¹ ≤
      (((F.order d - 1 : ℕ) : ℝ≥0∞) / F.order d) * ProbComp.eval (F.sampleNonzeroExp n d) 1 +
        ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    have hq1 : (F.order d - 1 : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hPrime.out.one_lt
    let g := (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun x : ℕ =>
      PMF.pure (decide ((x : ZMod (F.order d)) = 1))
    let u := (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
      PMF.pure (decide ((x : ZMod (F.order d)) = 1))
    have hle := Game.succProbability_le_add_of_advantage_le (Game.advantage_comm u g ▸
      F.advantage_bind_sampleNonzeroExp_units_le n d fun t => PMF.pure (decide (t = 1)))
    have hg1 : g true = ProbComp.eval (F.sampleNonzeroExp n d) 1 := by
      dsimp only [g]
      rw [congrArg (· true) (PMF.bind_congr_on_support _ _ (fun x => PMF.pure (decide (x = 1)))
        fun x hx => congrArg PMF.pure (decide_eq_decide.mpr ⟨fun h => by
          simpa only [ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hx).2,
            @ZMod.val_one (F.order d) ⟨hPrime.out.one_lt⟩] using congrArg ZMod.val h,
          fun h => h ▸ Nat.cast_one⟩)), Probability.PMF.bind_pure_decide_eq_apply_true']
    have hu1 : Game.succProbability u = ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ := by
      dsimp only [Game.succProbability, u]
      rw [congrArg (· true) (PMF.bind_congr_on_support _
        (fun x : (ZMod (F.order d))ˣ => PMF.pure (decide ((x : ZMod (F.order d)) = 1)))
        (fun x : (ZMod (F.order d))ˣ => PMF.pure (decide ((1 : (ZMod (F.order d))ˣ) = x)))
        fun x _ => congrArg PMF.pure (decide_eq_decide.mpr
          ⟨fun h => (Units.ext h).symm, fun h => by simpa using congrArg Units.val h.symm⟩)),
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]
      simp [ZMod.card_units_eq_totient, Nat.totient_prime hPrime.out]
    rw [hu1, Game.succProbability, hg1] at hle
    have hnn : (F.order d : ℝ≥0)⁻¹ ≤ (((F.order d - 1 : ℕ) : ℝ≥0) / F.order d) *
        (ProbComp.eval (F.sampleNonzeroExp n d) 1).toNNReal + 1 / (2 : ℝ≥0) ^ n := by
      have hmul := mul_le_mul_of_nonneg_left hle
        (zero_le : (0 : ℝ≥0) ≤ ((F.order d - 1 : ℕ) : ℝ≥0) / F.order d)
      rw [mul_add, div_eq_mul_inv, mul_right_comm,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq1 : ((F.order d - 1 : ℕ) : ℝ≥0) ≠ 0), one_mul]
        at hmul
      exact hmul.trans (add_le_add le_rfl (mul_le_of_le_one_left zero_le
        (div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le)))
    simpa only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hPrime.out.ne_zero), ENNReal.coe_add,
      ENNReal.coe_mul, ENNReal.coe_div (Nat.cast_ne_zero.mpr hPrime.out.ne_zero),
      ENNReal.coe_natCast, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using
      ENNReal.coe_le_coe.mpr hnn
  have hsum : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤
      (∑' d, setup n d * ((((F.order d - 1 : ℕ) : ℝ≥0∞) / F.order d) *
        ProbComp.eval (F.sampleNonzeroExp n d) 1)) + ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) :=
    (tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hpt d) zero_le).trans_eq
      (by simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hfin := ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (hgap ▸ le_add_self)
  ennreal_to_nnreal at hgap hsum
  rw [Game.advantage_comm, Game.advantage_eq_tsub_of_le (le_self_add.trans_eq hgap.symm),
    (congrArg (· - _) hgap).trans (add_tsub_cancel_left _ _)]
  exact tsub_le_iff_right.mpr hsum

/-- **Universal constant-setup refutation:** for every `F`, variant `v`, fixed group `d`, and
unary polynomial-time `msgLen` that is frequently `≥ 1`, `SigncryptROMOneTimeINDCPA` fails for
`setup n = PMF.pure d`. -/
theorem not_signcryptROMOneTimeINDCPA_constSetup (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hm : ∃ᶠ n in Filter.atTop, 1 ≤ msgLen n) :
    ¬ SigncryptROMOneTimeINDCPA F v (fun _ => PMF.pure d) msgLen := by
  intro hsec
  have hq0 : (1 / (2 * F.order d : ℝ≥0)) ≠ 0 := by
    have hpos : 0 < F.order d := (F.prime_order d).pos
    positivity
  have hpow : ∀ᶠ n in Filter.atTop,
      (1 / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ 1 / ((2 : ℝ≥0) * F.order d) := by
    refine Filter.eventually_atTop.mpr ⟨2 * F.order d, fun n hn => ?_⟩
    have hge : 2 * F.order d ≤ 2 ^ n :=
      (Nat.lt_pow_self Nat.one_lt_two).le.trans (Nat.pow_le_pow_right (by omega) hn)
    have hpos : (0 : ℝ≥0) < 2 * F.order d := by
      have := (F.prime_order d).pos
      positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hge)
  have hfreq : ∃ᶠ n in Filter.atTop, (1 / (2 * F.order d : ℝ≥0)) ≤
      Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptUnitNonceAdversary F msgLen) false n)
        (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptUnitNonceAdversary F msgLen) true n) := by
    refine (hm.and_eventually hpow).mono fun n ⟨hmn, hnPow⟩ => ?_
    have hadv := inv_order_sub_le_advantage_signcryptROMGame_unitNonce F v
      (fun _ => PMF.pure d) hmn
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hadv
    have hfloor : (1 / (2 * F.order d : ℝ≥0)) ≤ (F.order d : ℝ≥0)⁻¹ - 1 / (2 : ℝ≥0) ^ n := by
      have hpos : (0 : ℝ≥0) < F.order d := by exact_mod_cast (F.prime_order d).pos
      exact le_tsub_of_add_le_right ((add_le_add_right hnPow _).trans (by
        have heq : (1 / ((2 : ℝ≥0) * F.order d)) + (1 / ((2 : ℝ≥0) * F.order d)) =
            (F.order d : ℝ≥0)⁻¹ := by
          field_simp [hpos.ne']
          ring
        exact heq.le))
    exact hfloor.trans hadv
  exact not_negligible_of_frequently_ge hq0 hfreq
    (hsec (signcryptUnitNonceAdversary F msgLen) (isPPT_signcryptUnitNonceAdversary F hmsgLen))

/-! #### 5b. Insider `xA`-exposure `1`-query attack (arbitrary group families) -/

/-- Two-stage word-level ROM adversary for insider one-time signcryption confidentiality (also
receiving the sender's secret scalar `kpA.secretKey`). -/
structure WordSigncryptInsiderAdversary (F : PrimeOrderGroupFamily) where
  /-- Choose two equal-length challenge messages `(m₀, m₁)` and state given `(n, pks, xA)`. -/
  choose : ℕ → SigncryptPublicKeys F → ℕ → FunctionOracleComp SigncryptOp SigncryptChoice
  /-- Distinguish `m₀` from `m₁` given `(n, pks, c*, st)` and sender key `xA`. -/
  guess : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool

/-- Both stages of `WordSigncryptInsiderAdversary` are uniform strict oracle PPT. -/
@[expose] def WordSigncryptInsiderAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : WordSigncryptInsiderAdversary F) : Prop :=
  IsOraclePPTOn (encProd encUnary (encProd (encSigncryptPublicKeys F) encNat)) encSigncryptChoice
    (fun ⟨n, pks, xA⟩ => A.choose n pks xA) ∧
  IsOraclePPTOn (encProd (encSigncryptGuessInput F) encNat) encBool
    (fun ⟨inp, xA⟩ => A.guess inp xA)

/-- Insider one-time ROM IND-CPA experiment for Zheng signcryption exposing `kpA.secretKey` to the
adversary alongside honest sender/receiver public keys and a single challenge ciphertext (weaker
than malicious-sender-key insider security, with no signcryption or unsigncryption oracles). -/
@[expose] noncomputable def signcryptInsiderROMGame (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (A : WordSigncryptInsiderAdversary F)
    (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
    let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
    let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
    let dist := romDist F msgLen n d
    let (choice, cache₁) ← ProbOracleComp.runWith (RandomOracle.answer dist)
      (A.choose n pks kpA.secretKey) (fun _ => none)
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      let mBit := if bit then choice.rightMessage else choice.leftMessage
      let (cStar, cache₂) ← ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
      cStar.elim (PMF.pure false) fun ct => do
        let (guessBit, _) ← ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, ct, choice.state⟩ kpA.secretKey) cache₂
        return guessBit
    else
      PMF.pure false

/-- Insider one-time ROM IND-CPA security for Zheng signcryption (honest-key sender, single
challenge, no signcryption/unsigncryption oracles; false for both `SDSS1` and `SDSS2` whenever
`msgLen` is computable in unary polynomial time and frequently `≥ 1`). -/
@[expose] def SigncryptInsiderROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : WordSigncryptInsiderAdversary F, A.IsPPT →
    Negligible fun n =>
      Game.advantage (signcryptInsiderROMGame F v setup msgLen A false n)
        (signcryptInsiderROMGame F v setup msgLen A true n)

/-- Explicit `(0, 1)`-query insider adversary recovering `k = s * signcryptDen mod q` from `xA`,
guarding on `signcryptDen ≠ 0`, and querying `.kdf` at `k • yB` to decrypt `ct*`. -/
noncomputable def signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) : WordSigncryptInsiderAdversary F where
  choose n _ _ := pure ⟨zeroBits (msgLen n), oneBits (msgLen n), []⟩
  guess inp xA := oneKdfGuess F msgLen (fun i =>
    let d := i.publicKeys.groupParameters
    let den := signcryptDen F v d i.ciphertext.r xA
    (den != 0, F.smul (d, (i.ciphertext.s * den) % F.order d, i.publicKeys.receiverPublicKey)))
    inp

/-- `signcryptInsiderAdversary` is uniform strict oracle PPT whenever `msgLen` is computable in
unary polynomial time. -/
theorem isPPT_signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptInsiderAdversary F v msgLen).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F × ℕ =>
        (⟨zeroBits (msgLen x.1), oneBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encProd (encSigncryptPublicKeys F) encNat)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hok : ComputableInPolyTime (fun p : SigncryptGuessInput F × ℕ =>
        signcryptDen F v p.1.publicKeys.groupParameters p.1.ciphertext.r p.2 != 0)
        (encProd (encSigncryptGuessInput F) encNat) encBool := by
      realize_ppt
    have hkey : ComputableInPolyTime (fun p : SigncryptGuessInput F × ℕ =>
        let d := p.1.publicKeys.groupParameters
        let den := signcryptDen F v d p.1.ciphertext.r p.2
        F.smul (d, (p.1.ciphertext.s * den) % F.order d, p.1.publicKeys.receiverPublicKey))
        (encProd (encSigncryptGuessInput F) encNat) encBits := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen (ComputableInPolyTime.fst _ _) hok hkey).congr
      fun p _ _ _ => by simp [signcryptInsiderAdversary, oneKdfGuess]

/-- `signcryptInsiderAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F)
    (xA : ℕ) :
    ((signcryptInsiderAdversary F v msgLen).choose n pks xA).IsQueryBounded 0 ∧
      ((signcryptInsiderAdversary F v msgLen).guess inp xA).IsQueryBounded 1 := by
  dsimp only [signcryptInsiderAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

private theorem insider_run_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) (bit : Bool) (xA xB k : ℕ)
    (r₀ : ZMod (F.order d)) (pad : List Bool) (hpad : pad.length = msgLen n)
    (hrun : bit = false ∨ signcryptDenZMod v (xA : ZMod (F.order d)) r₀ ≠ 0) :
    signcryptConstChooseEval F v d msgLen n bit (signcryptInsiderAdversary F v msgLen).guess
      xA xB k pad r₀ = PMF.pure bit := by
  by_cases hden : signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0
  · rcases hrun with rfl | hne
    · simp [signcryptConstChooseEval, (signcryptDen_eq_zero_iff F v d xA r₀).mpr hden]
    · exact absurd hden hne
  · have hdenNat := mt (signcryptDen_eq_zero_iff F v d xA r₀).mp hden
    dsimp only [signcryptConstChooseEval, signcryptInsiderAdversary]
    simp only [hdenNat, ↓reduceIte]
    have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let yAWord := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
    let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
    let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
    let shared := F.smul (d, k, yBWord)
    let cache₂ := Function.update
      (Function.update (fun _ => (none : Option (List Bool))) (SigncryptOp.kdf, shared) (some pad))
      (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
    have hne : (SigncryptOp.kdf, shared) ≠
        (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) := fun h => by cases h
    have hkey :
        F.smul (d, (signcryptScalar F v d k r₀.val xA * signcryptDen F v d r₀.val xA) %
          F.order d, yBWord) = shared := by
      dsimp only [yBWord, shared]
      rw [F.smul_encode, F.smul_encode]
      refine congrArg (F.encode d) (congrArg (· • _) ?_)
      rw [ZMod.natCast_mod, Nat.cast_mul, signcryptScalar_cast_eq, natCast_signcryptDen,
        ZMod.natCast_zmod_val]
      cases v <;>
        · dsimp only [signcryptDenZMod] at hden
          simp [mul_assoc, inv_mul_cancel₀ hden]
    exact runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d) _ n ⟨d, yAWord, yBWord⟩
      r₀.val (signcryptScalar F v d k r₀.val xA) bit hm hpad cache₂ shared
      (Prod.ext (bne_iff_ne.mpr hdenNat) hkey)
      (by dsimp only [cache₂]; rw [Function.update_of_ne hne, Function.update_self])

open Classical in
/-- **Insider sender-key-exposure advantage lower bound:** for every `F`, variant `v`, setup
`setup`, and `n` with `1 ≤ msgLen n`, `signcryptInsiderAdversary` breaks `signcryptInsiderROMGame`
with advantage at least `1 - (∑' d, setup n d * (F.order d)⁻¹).toNNReal`. -/
theorem advantage_signcryptInsiderROMGame_ge (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.advantage (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) false n)
        (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) true n) := by
  have hF : signcryptInsiderROMGame F v setup msgLen
      (signcryptInsiderAdversary F v msgLen) false n = PMF.pure false := by
    simp only [signcryptInsiderROMGame, signcryptInsiderAdversary, zeroBits, oneBits,
      List.length_replicate, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbOracleComp.runWith_pure, PMF.pure_bind, and_self, Bool.false_eq_true, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
    have hev := eval_constChoose_signcryptOracleD F v d msgLen n false
      (signcryptInsiderAdversary F v msgLen).guess
    simp only [signcryptInsiderAdversary, zeroBits, Bool.false_eq_true, ↓reduceIte, PMF.map,
      Function.comp_def] at hev
    rw [hev]
    iterate 5 refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    exact insider_run_eq F v d hm false _ _ _ _ _
      (BitString.length_of_mem_support_uniformList (by assumption)) (Or.inl rfl)
  have hstep {α : Type} (p : PMF α) (f : α → Game) (b : Game)
      (h : ∀ a ∈ p.support, (PMF.pure true : Game) true ≤ (f a) true + b true) :
      (PMF.pure true : Game) true ≤ (p.bind f) true + b true := by
    rw [← PMF.bind_const p (PMF.pure true), ← PMF.bind_const p b]
    exact Probability.PMF.bind_apply_le_add_on_support p true h
  have hT : (1 : ℝ≥0∞) ≤
      (signcryptInsiderROMGame F v setup msgLen (signcryptInsiderAdversary F v msgLen) true n)
        true + ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [signcryptInsiderROMGame, signcryptInsiderAdversary, zeroBits, oneBits,
      List.length_replicate, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbOracleComp.runWith_pure, PMF.pure_bind, and_self, ↓reduceIte]
    rw [PMF.bind_apply, ← tsum_add, ← show ∑' d, setup n d * 1 = 1 by simp [PMF.tsum_coe]]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    have hev := eval_constChoose_signcryptOracleD F v d msgLen n true
      (signcryptInsiderAdversary F v msgLen).guess
    simp only [signcryptInsiderAdversary, oneBits, ↓reduceIte, PMF.map, Function.comp_def]
      at hev
    rw [hev, show (1 : ℝ≥0∞) = (((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun _ =>
      PMF.pure true) : Game) true by simp [PMF.bind_const]]
    refine (Probability.PMF.bind_apply_le_add_on_support (ProbComp.eval (F.sampleNonzeroExp n d))
      true fun xA _ => by
        refine hstep _ _ ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide (signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0)))
          fun xB _ => hstep _ _ _ fun k _ => hstep _ _ _ fun pad hp => ?_
        rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) (PMF.pure true)]
        refine Probability.PMF.bind_apply_le_add_on_support _ true fun r₀ _ => ?_
        by_cases hdz : signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0
        · simp [hdz]
        · have hr := insider_run_eq F v d hm true xA xB k r₀ pad
            (BitString.length_of_mem_support_uniformList hp) (Or.inr hdz)
          simp only [signcryptInsiderAdversary] at hr
          simp [hr]).trans
      (add_le_add le_rfl (Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
        prob_signcryptDen_eq_zero_le v _))
  have hnn := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr
    ⟨PMF.apply_ne_top _ _, F.expected_inv_order_ne_top (setup n)⟩) hT
  rw [ENNReal.toNNReal_one, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
    (F.expected_inv_order_ne_top (setup n))] at hnn
  rw [hF, Game.advantage_pure_false_left]
  exact tsub_le_iff_right.mpr hnn

/-- **Insider confidentiality failure (`SDSS1` and `SDSS2`):** exposing sender key `xA` violates
`SigncryptInsiderROMOneTimeINDCPA` on every prime-order group family and setup whenever `msgLen` is
computable in unary polynomial time and frequently `≥ 1` (since `F.order d ≥ 2`, giving advantage
at least `1 / 2` unconditionally). -/
theorem not_signcryptInsiderROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hm : ∃ᶠ n in Filter.atTop, 1 ≤ msgLen n) :
    ¬ SigncryptInsiderROMOneTimeINDCPA F v setup msgLen := by
  intro hsec
  have hfreq : ∃ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.advantage (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) false n)
        (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) true n) := by
    refine hm.mono fun n hmn => ?_
    have hhalf : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / 2 := by
      have hle' : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
        Probability.PMF.tsum_mul_le_of_support (setup n) fun d _ =>
          ENNReal.inv_le_inv.mpr (by exact_mod_cast (F.prime_order d).two_le)
      have hle : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
        hle'.trans_eq (by rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero, one_div])
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe (1 / 2))
    have hfloor : (1 / 2 : ℝ≥0) ≤
        1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
      le_tsub_of_add_le_right
        ((add_le_add_right hhalf (1 / 2)).trans (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 ≤ 1))
    exact hfloor.trans (advantage_signcryptInsiderROMGame_ge F v setup hmn)
  exact not_negligible_of_frequently_ge (by positivity) hfreq
    (hsec (signcryptInsiderAdversary F v msgLen) (isPPT_signcryptInsiderAdversary F v hmsgLen))

end SharpnessWitnesses

end Cslib.Crypto.Signcryption
