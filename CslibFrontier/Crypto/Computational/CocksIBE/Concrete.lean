/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CocksIBE.Security
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, ε)` QR bounds, decryption error, finite-control transfer, and breaks for Cocks PKE

Packages the probabilistic single-identity Cocks encryption scheme and quadratic-residuosity
reduction of `CslibFrontier.Crypto.Computational.CocksIBE.Security` into concrete `(t, ε)` bounds,
finite-control transfers, asymptotic recovery, and concrete factoring/fixed-modulus breaks:

* **Decryption-error games and bitwise `(t, ε)` QR reduction**: `cksDecryptErrorGame` and
  `cksWordDecryptErrorGame` lift the decryption failure inequalities of `CocksIBE.Security` into
  `Game.SuccWithin` (`9 / 2 ^ n` and `maxLen n * (9 / 2 ^ n)`); and `advantage_wordGameOn_le_qr`
  lifts `advantage_game_le_qr` across bounded-length words via
  `Encryption.advantage_bitwiseEncrypt_eq`.
* **Finite-control concrete QR-to-IND-CPA transfer**: `CksQRWrapperOverhead`,
  `exists_withinControlProfile_qrDistinguisher`, `indcpaControlWithin_cocksPKE`,
  `indcpa_cocksPKE_of_controlWithin`, and `wordINDCPA_cocksPKE_of_controlWithin` track explicit
  reduction-independent finite-control overheads for `qrDistinguisher`, transfer concrete
  `WithinQRControl` bounds to concrete `WithinStageControl` IND-CPA bounds, and recover uniform
  strict-PPT `Encryption.INDCPA` and `Encryption.WordINDCPA`.
* **Explicit `0`-query factoring and fixed-modulus breaks**: `factoringAdversary` (and its
  fixed-modulus specialization `fixedModulusAdversary`) runs Blum-root extraction `extractKey` and
  `decrypt` in polynomial time (`isPPT_factoringAdversary`), achieving concrete single-bit and
  multi-bit advantage at least `1 - 18 / 2 ^ n` (`advantage_factoringAdversary_ge`), forcing QR
  advantage at least `(1 - 33 / 2 ^ n) / 2` (`qr_advantage_ge_of_factoringOracle`), refuting
  concrete `Game.IndistinguishableWithin` (`not_indcpaWithin_of_factoringOracle`,
  `not_wordIndcpaWithin_of_factoringOracle`), and refuting asymptotic `Encryption.INDCPA` without
  prime bit-length bounds (`not_indcpa_of_factoringOracle`, via a `1 / 3 - 2 / 2 ^ n` Blum-modulus
  lower bound).

## Scope

* Single-identity public-key Cocks encryption (`keyGen`, `encrypt`, `encryptWord`) only, matching
  `CslibFrontier.Crypto.Computational.CocksIBE.Security`; multi-identity IBE security with
  identity hashing and extraction queries is outside this module's scope.

## Main definitions

* `Cslib.Crypto.CocksIBE.cksDecryptErrorGame`,
  `Cslib.Crypto.CocksIBE.cksWordDecryptErrorGame`: concrete single-bit and multi-bit adaptive
  decryption-error games for `keyGen`.
* `Cslib.Crypto.CocksIBE.CksQRWrapperOverhead`: fixed two-stage wrapper overheads for
  `qrDistinguisher`.
* `Cslib.Crypto.CocksIBE.factoringAdversary`,
  `Cslib.Crypto.CocksIBE.fixedModulusAdversary`: uniform strict-PPT key-extraction adversaries.

## Main results

* `Cslib.Crypto.CocksIBE.succWithin_cksDecryptErrorGame`,
  `Cslib.Crypto.CocksIBE.succWithin_cksWordDecryptErrorGame`: concrete `9 / 2 ^ n` and
  `maxLen n * (9 / 2 ^ n)` decryption-error bounds.
* `Cslib.Crypto.CocksIBE.advantage_wordGameOn_le_qr`: concrete bounded-word QR advantage bound.
* `Cslib.Crypto.CocksIBE.exists_withinControlProfile_qrDistinguisher`,
  `Cslib.Crypto.CocksIBE.indcpaControlWithin_cocksPKE`,
  `Cslib.Crypto.CocksIBE.indcpa_cocksPKE_of_controlWithin`,
  `Cslib.Crypto.CocksIBE.wordINDCPA_cocksPKE_of_controlWithin`: finite-control reduction transfer
  and asymptotic security recovery over `WithinQRControl`.
* `Cslib.Crypto.CocksIBE.advantage_factoringAdversary_ge`,
  `Cslib.Crypto.CocksIBE.not_indcpaWithin_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.not_wordIndcpaWithin_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.qr_advantage_ge_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.not_indcpa_of_factoringOracle`: concrete and asymptotic factoring and
  fixed-modulus breaks.

## References

* [C. Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA 2001] (not yet
  in `references.bib`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Crypto.CocksIBE

open Cslib Cslib.ForMathlib.ZMod Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
  Encryption
open scoped ENNReal NNReal

/-! ### Decryption-error games and bounded-word QR bound -/

/-- Concrete single-bit adaptive decryption-error game for `keyGen gen`:
choose `m ← chooseMsg n pk`, encrypt `m`, and succeed iff `decrypt sk ct ≠ m`. -/
@[expose] noncomputable def cksDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← keyGen gen n
    let m ← chooseMsg n keys.1
    let ct ← encrypt n keys.1 m
    return decrypt keys.2 ct != m

/-- Concrete multi-bit adaptive decryption-error game for `keyGen gen`: choose
`bits ← chooseWord n pk`, encrypt via `encryptWord`, and succeed iff `decryptWord sk ct ≠ bits`. -/
@[expose] noncomputable def cksWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseWord : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← keyGen gen n
    let bits ← chooseWord n keys.1
    let ct ← encryptWord n keys.1 bits
    return decide (decryptWord keys.2 ct ≠ bits)

/-- Concrete single-bit decryption-error bound (`9 / 2 ^ n`) for `keyGen gen` whenever `gen n`
outputs moduli whose prime factors each have at least `n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so
`N = d.p * d.q` has at least `2 * n - 1` bits for `n ≥ 1`), holding uniformly over any resource
predicate `Within`. -/
theorem succWithin_cksDecryptErrorGame {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (cksDecryptErrorGame gen) Within (fun n _ => (9 : ℝ≥0) / 2 ^ n) := by
  intro n _ chooseMsg _
  simp only [cksDecryptErrorGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Game.succProbability_bind_le_of_support _ _ fun keys hkeys =>
    Game.succProbability_bind_le_of_support _ _ fun m _ => ?_
  rw [show ((ProbComp.eval (encrypt n keys.1 m)).bind fun ct =>
      PMF.pure (decrypt keys.2 ct != m)) =
    (ProbComp.eval (encrypt n keys.1 m)).map (fun ct => decrypt keys.2 ct != m) from rfl,
    Game.succProbability_map_le_iff_toOuterMeasure_le]
  simpa [bne_iff_ne] using toOuterMeasure_decrypt_encrypt_keyGen_ne_le (hsize n) hkeys m

/-- Concrete multi-bit decryption-error bound (`maxLen n * (9 / 2 ^ n)`) for `keyGen gen` when
`gen n` outputs moduli whose prime factors each have at least `n` bits
(`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least `2 * n - 1` bits for `n ≥ 1`) and
admissible `chooseWord` runs return words of length at most `maxLen n`. -/
theorem succWithin_cksWordDecryptErrorGame {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Resource : Type*} (maxLen : ℕ → ℕ)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp (List Bool)) → Prop)
    (hlen : ∀ n r chooseWord, Within n r chooseWord →
      ∀ keys ∈ (ProbComp.eval (keyGen gen n)).support,
        ∀ bits ∈ (ProbComp.eval (chooseWord n keys.1)).support, bits.length ≤ maxLen n) :
    Game.SuccWithin (cksWordDecryptErrorGame gen) Within
      (fun n _ => (maxLen n : ℝ≥0) * ((9 : ℝ≥0) / 2 ^ n)) := by
  intro n r chooseWord hw
  simp only [cksWordDecryptErrorGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Game.succProbability_bind_le_of_support _ _ fun keys hkeys =>
    Game.succProbability_bind_le_of_support _ _ fun bits hbits => ?_
  rw [show ((ProbComp.eval (encryptWord n keys.1 bits)).bind fun ct =>
      PMF.pure (decide (decryptWord keys.2 ct ≠ bits))) =
    (ProbComp.eval (encryptWord n keys.1 bits)).map
      (fun ct => decide (decryptWord keys.2 ct ≠ bits)) from rfl,
    Game.succProbability_map_le_iff_toOuterMeasure_le]
  simp only [decide_eq_true_eq]
  refine (toOuterMeasure_decryptWord_encryptWord_keyGen_ne_le (hsize n) hkeys bits).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hlen n r chooseWord hw keys hkeys bits hbits)) (by positivity)

/-- **Concrete bounded-word QR reduction bound**: whenever `gen n` outputs Blum moduli whose prime
factors each have at least `n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least
`2 * n - 1` bits for `n ≥ 1`) and `valid` caps challenge word pairs at `maxLen n` equal-length bits
on supported keys, the bitwise IND-CPA advantage of `adversary` is at most
`dyadicSize (maxLen n) * (2 * QR_adv + 15 / 2 ^ n)` for
`qrDistinguisher (Encryption.bitwiseToSingle valid encrypt maxLen adversary)`. -/
theorem advantage_wordGameOn_le_qr {gen : ℕ → ProbComp ModulusDesc}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {maxLen : ℕ → ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hlen : ∀ keys ∈ (ProbComp.eval (keyGen gen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n)
    (adversary : Encryption.WordAdversary) :
    Encryption.advantage (Encryption.gameOn valid (keyGen gen) encryptWord adversary) n ≤
      (dyadicSize (maxLen n) : ℝ≥0) *
        (2 * Game.advantage
          (qrRealGame (fun k => ProbComp.eval (gen k))
            (qrDistinguisher (Encryption.bitwiseToSingle valid encrypt maxLen adversary)) n)
          (qrIdealGame (fun k => ProbComp.eval (gen k))
            (qrDistinguisher (Encryption.bitwiseToSingle valid encrypt maxLen adversary)) n) +
          15 / 2 ^ n) := by
  change Encryption.advantage
      (Encryption.gameOn valid (keyGen gen) (Encryption.bitwiseEncrypt encrypt) adversary) n ≤ _
  rw [Encryption.advantage_bitwiseEncrypt_eq valid (keyGen gen) encrypt maxLen adversary n hlen]
  exact mul_le_mul_of_nonneg_left
    (advantage_game_le_qr hblum hsize (Encryption.bitwiseToSingle valid encrypt maxLen adversary))
    (by positivity)

/-! ### Finite-control concrete QR-to-IND-CPA transfers -/

/-- Fixed finite-control wrapper overheads for `qrDistinguisher`, separating the outer
`ProbComp.uniform Bool` branch coin flip from the internal two-stage `Adversary` wrapper. -/
structure CksQRWrapperOverhead where
  /-- Additional work tapes used by the two-stage wrapper. -/
  kStage : ℕ
  /-- Additional control states used by the two-stage wrapper. -/
  sStage : ℕ
  /-- Polynomial glue coefficient for the two-stage wrapper. -/
  cStage : ℕ
  /-- Polynomial glue degree for the two-stage wrapper. -/
  dStage : ℕ
  /-- Additional work tapes used by the leading `usePos` coin sampler. -/
  kSample : ℕ
  /-- Additional control states used by the leading `usePos` coin sampler. -/
  sSample : ℕ
  /-- Polynomial glue coefficient for the leading `usePos` coin sampler. -/
  cSample : ℕ
  /-- Polynomial glue degree for the leading `usePos` coin sampler. -/
  dSample : ℕ

/-- Combined `ControlProfile` achieved by `qrDistinguisher adversary` on input stage profile `B`. -/
@[expose] def CksQRWrapperOverhead.controlProfile (ov : CksQRWrapperOverhead)
    (B : StageControlProfile) : ControlProfile :=
  samplePrepareControlProfile ov.kSample ov.sSample ov.cSample ov.dSample
    (twoStageWrapperControlProfile ov.kStage ov.sStage ov.cStage ov.dStage B)

/-- Polynomial closure of `ov.controlProfile B` whenever `B.choose.profile` and `B.guess.profile`
are polynomially bounded. -/
theorem CksQRWrapperOverhead.polynomiallyBounded_profile (ov : CksQRWrapperOverhead)
    {B : StageControlProfile} (hc : PolynomiallyBounded B.choose.profile)
    (hg : PolynomiallyBounded B.guess.profile) :
    PolynomiallyBounded (ov.controlProfile B).profile :=
  polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_twoStageWrapperSteps hc hg)

section ConcreteTiming

private def cksPrepChoose : (ℕ × ℕ × ℕ) × Bool → ℕ × List Bool
  | ⟨⟨n, N, y⟩, usePos⟩ => (n, publicKey N (if usePos then y else (N - y % N) % N))

private noncomputable def cksGlue :
    ((ℕ × ℕ × ℕ) × Bool) × ChoiceOut Bool → ProbComp (Bool × List Bool)
  | ⟨⟨⟨n, N, y⟩, usePos⟩, choice⟩ => do
    let bit ← ProbComp.uniform Bool
    let m := if bit then choice.msg₁ else choice.msg₀
    let negY := (N - y % N) % N
    let t₁ ← sampleJacobiSign m n N
    let t₂ ← sampleJacobiSign false n N
    let cY := encryptBitNat N y (unitOrOne N t₁)
    let cNegY := encryptBitNat N negY (unitOrOne N t₂)
    return (bit, encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY)))

private def cksPrepGuess :
    (((ℕ × ℕ × ℕ) × Bool) × ChoiceOut Bool) × (Bool × List Bool) → ℕ × List Bool × List Bool
  | ⟨⟨⟨⟨n, _, _⟩, _⟩, choice⟩, ⟨_, ct⟩⟩ => (n, choice.state, ct)

end ConcreteTiming

private def cksPostXor :
    ((((ℕ × ℕ × ℕ) × Bool) × ChoiceOut Bool) × (Bool × List Bool)) × Bool → Bool
  | ⟨⟨_, ⟨bit, _⟩⟩, guess⟩ => guess ^^ bit

private noncomputable def qrDistinguisherSigned (adversary : Encryption.Adversary) :
    (ℕ × ℕ × ℕ) × Bool → ProbComp Bool
  | ⟨⟨n, N, y⟩, usePos⟩ => do
    let negY := (N - y % N) % N
    let a := if usePos then y else negY
    let choice ← adversary.choose n (publicKey N a)
    let bit ← ProbComp.uniform Bool
    let m := if bit then choice.msg₁ else choice.msg₀
    let negY' := (N - y % N) % N
    let t₁ ← sampleJacobiSign m n N
    let t₂ ← sampleJacobiSign false n N
    let cY := encryptBitNat N y (unitOrOne N t₁)
    let cNegY := encryptBitNat N negY' (unitOrOne N t₂)
    let ct := encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY))
    let guess ← adversary.guess n choice.state ct
    return guess ^^ bit

attribute [local fun_prop] computableInPolyTime_encryptBitNat
  computableInPolyTime_unitOrOne isPPTOn_sampleJacobiSign

private theorem cksGlue_isPPT :
    IsPPTOn (encProd (encProd encQRInput encBool) (encChoiceOut encBool)) (encProd encBool encBits)
      cksGlue := by
  realize_ppt [cksGlue]

/-- Explicit finite-control overhead certificate for `qrDistinguisher adversary`: fixed wrapper
overheads `ov : CksQRWrapperOverhead` independent of `adversary` and `n` lift any
`WithinStageControl` adversary to `WithinQRControl`. -/
theorem exists_withinControlProfile_qrDistinguisher :
    ∃ ov : CksQRWrapperOverhead,
      ∀ (n : ℕ) (adversary : Encryption.Adversary) (B : StageControlProfile),
        WithinStageControl encBool n B adversary →
        WithinQRControl n (ov.controlProfile B) (qrDistinguisher adversary) := by
  obtain ⟨k₁, s₁, c₁, d₁, -, -, hwrap⟩ := exists_twoStageWrapper_controlTime
    (encX := encProd encQRInput encBool) (encΓ := encProd encBool encBits) (encOut := encBool)
    (encMsg := encBool) (prepChoose := cksPrepChoose) (glue := cksGlue)
    (prepGuess := cksPrepGuess) (post := cksPostXor)
    (by realize_ppt [cksPrepChoose, publicKey]) cksGlue_isPPT
    (by realize_ppt [cksPrepGuess]) (by realize_ppt [cksPostXor])
  obtain ⟨k₂, s₂, c₂, d₂, -, -, hsamp⟩ := exists_withinControlProfile_samplePrepare
    (input := encQRInput) (middle := encBool) (target := encProd encQRInput encBool)
    (output := encBool) (samp := fun _ => ProbComp.uniform Bool) (prep := id)
    (by realize_ppt) (ComputableInPolyTime.of_eq fun _ => rfl)
  refine ⟨⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂⟩, fun n adversary B hB => ?_⟩
  have h1 := hsamp n (twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B)
    (qrDistinguisherSigned adversary) ((hwrap n adversary B hB).congr fun x => by
      rcases x with ⟨⟨k, N, y⟩, usePos⟩
      simp only [qrDistinguisherSigned, cksPrepChoose, cksGlue, cksPrepGuess, cksPostXor,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind])
  exact h1.congr fun x => by
    rcases x with ⟨k, N, y⟩
    rw [eval_qrDistinguisher]
    simp only [qrDistinguisherSigned, id_eq, ProbComp.eval_bind]

/-- **Finite-control concrete IND-CPA transfer for Cocks encryption**: transfers any concrete
`WithinQRControl` QR bound `hQR` to a concrete `WithinStageControl` IND-CPA bound with factor-`2` QR
loss and `15 / 2 ^ n` statistical slack. -/
theorem indcpaControlWithin_cocksPKE {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε) :
    ∃ ov : CksQRWrapperOverhead, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game (keyGen gen) encrypt adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game (keyGen gen) encrypt adversary true n))
      (WithinStageControl encBool)
      fun n B => 2 * ε n (ov.controlProfile B) + 15 / 2 ^ n := by
  obtain ⟨ov, htime⟩ := exists_withinControlProfile_qrDistinguisher
  refine ⟨ov, fun n B adversary hA => (advantage_game_le_qr (hblum n) (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _ (htime n adversary B hA)) zero_le)
    le_rfl

/-- Recover asymptotic `Encryption.INDCPA (keyGen gen) encrypt` directly from concrete
`WithinQRControl` bounds that are negligible along every polynomially bounded profile. -/
theorem indcpa_cocksPKE_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    Encryption.INDCPA (keyGen gen) encrypt := by
  obtain ⟨ov, hconc⟩ := indcpaControlWithin_cocksPKE hblum hsize hQR
  intro adversary hA
  obtain ⟨B, hc, hg, hw⟩ := hA.exists_withinStageControl
  have hqrNeg := hneg (ov.controlProfile B) (ov.polynomiallyBounded_profile hc hg)
  negligible using fun n => hconc n B adversary (hw n)

/-- Recover asymptotic `Encryption.WordINDCPA (keyGen gen) encryptWord` directly from concrete
`WithinQRControl` bounds when supported prime bit lengths are bounded by `sizeBound`. -/
theorem wordINDCPA_cocksPKE_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    Encryption.WordINDCPA (keyGen gen) encryptWord :=
  wordINDCPA_cocksPKE hbound hblum hsize hupper (quadraticResiduosityHard_of_controlWithin hQR hneg)

/-! ### Factoring and fixed-modulus breaks for single-bit and multi-bit Cocks encryption -/

/-- A `0`-query single-bit chosen-plaintext adversary parameterized by a prime-factor extractor
`factorN : ℕ → ℕ × ℕ`: submits `(false, true)`, saves `pk`, and decrypts `ct` with
`extractKey (encProd encNat encNat (factorN N)) a`. -/
@[expose] def factoringAdversary (factorN : ℕ → ℕ × ℕ) : Encryption.Adversary where
  choose _ pk := pure { msg₀ := false, msg₁ := true, state := pk }
  guess _ pk ct :=
    let N := ofBits (undelimit pk)
    let a := ofBits (dropDelimited pk)
    pure (decrypt (extractKey (encProd encNat encNat (factorN N)) a) ct)

/-- Fixed-modulus specialization of `factoringAdversary` against `d : ModulusDesc`. -/
abbrev fixedModulusAdversary (d : ModulusDesc) : Encryption.Adversary :=
  factoringAdversary fun _ => (d.p, d.q)

/-- `factoringAdversary factorN` is uniform strict PPT whenever `factorN` is computable in
polynomial time. -/
theorem isPPT_factoringAdversary {factorN : ℕ → ℕ × ℕ}
    (hfac : ComputableInPolyTime factorN encNat (encProd encNat encNat)) :
    (factoringAdversary factorN).IsPPT where
  choose := by realize_ppt [factoringAdversary]
  guess := by
    have _ := computableInPolyTime_extractKey
    have _ := computableInPolyTime_decrypt
    realize_ppt [factoringAdversary]

/-- `fixedModulusAdversary d` is always uniform strict PPT. -/
theorem isPPT_fixedModulusAdversary (d : ModulusDesc) :
    (fixedModulusAdversary d).IsPPT :=
  isPPT_factoringAdversary (ComputableInPolyTime.const (d.p, d.q))

private theorem exists_factoringAdversary_key {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ (usePos' : Bool)
      (aUnit rUnit' : (ZMod (d.p * d.q))ˣ),
      keys.1 = publicKey (d.p * d.q) aUnit.val.val ∧
      (rUnit' : ZMod (d.p * d.q)) ^ 2 =
        (if usePos' then (aUnit : ZMod (d.p * d.q)) else -aUnit) ∧
      ∀ ct, decrypt
        (extractKey (encProd encNat encNat (factorN (ofBits (undelimit keys.1))))
          (ofBits (dropDelimited keys.1))) ct =
        decrypt (secretKey (d.p * d.q) usePos' rUnit'.val.val) ct := by
  obtain ⟨d, hd, usePos, rUnit, aUnit, haEq, -, rfl⟩ := exists_keyGen_support hkeys
  have haMem : aUnit ∈ jacobiPosSet d.p d.q := by
    have hsq : rUnit ^ 2 ∈ quadResidueSet d.p d.q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rUnit, pow_two rUnit⟩⟩
    rw [haEq]
    cases usePos
    · exact (jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ Finset.mem_union_right _
        (neg_mem_positiveNonresidues_of_mem_quadResidueSet d.p d.q (hblum d hd) hsq)
    · exact (jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ Finset.mem_union_left _ hsq
  obtain ⟨hrVal, hrSq⟩ := extractKeyNat_correct d (hblum d hd) haMem
  refine ⟨d, hd, (extractKeyNat d.p d.q aUnit.val.val).1, aUnit,
    (if (extractKeyNat d.p d.q aUnit.val.val).1 then blumSqrt d.p d.q aUnit
      else blumSqrt d.p d.q (-aUnit)), rfl, ?_, fun ct => ?_⟩
  · have hval := congrArg Units.val hrSq
    cases h : (extractKeyNat d.p d.q aUnit.val.val).1 <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true, Units.val_pow_eq_pow_val,
        Units.val_neg] at hval ⊢ <;>
      exact hval
  · obtain ⟨h1, h2, hmul⟩ := hfac d hd
    have hcomm : extractKeyNat d.q d.p aUnit.val.val = extractKeyNat d.p d.q aUnit.val.val := by
      have hqr : isQuadResidueNat d.q d.p aUnit.val.val =
          isQuadResidueNat d.p d.q aUnit.val.val := Bool.and_comm _ _
      simp only [extractKeyNat, hqr, mul_comm d.q d.p, mul_comm (d.q - 1) (d.p - 1)]
    simp only [publicKey, extractKey, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]
    rcases mul_eq_mul_primes_cases d.prime_p d.prime_q h1 h2 hmul with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · simp only [show factorN (d.p * d.q) = (d.p, d.q) from Prod.ext hp hq,
        undelimit_encProd, dropDelimited_encProd, ofBits_encNat, hrVal]
    · simp only [show factorN (d.p * d.q) = (d.q, d.p) from Prod.ext hp hq,
        undelimit_encProd, dropDelimited_encProd, ofBits_encNat, mul_comm d.q d.p, hcomm, hrVal]

private theorem one_le_succ_add_adv_add_fail (g : Bool → Game) :
    1 ≤ Game.succProbability (g false) + Game.advantage (g false) (g true) +
      Game.failProbability (g true) := by
  rw [← Game.advantage_pure_of_ne Bool.false_ne_true, ← Game.advantage_pure_false_left (g false),
    ← Game.advantage_pure_true (g true)]
  game_trans [g false, g true] <;> exact le_rfl

private theorem one_sub_le_advantage_factoringAdversary_of {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ} {ε₀ ε₁ : ℝ≥0}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q)
    (h : ∀ (bit : Bool), ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ (usePos : Bool)
      (a r : (ZMod (d.p * d.q))ˣ),
      (r : ZMod (d.p * d.q)) ^ 2 = (if usePos then (a : ZMod (d.p * d.q)) else -a) →
      (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) bit)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val.val) ct ≠ bit} ≤
        ((if bit then ε₁ else ε₀ : ℝ≥0) : ℝ≥0∞)) :
    1 ≤ ε₀ + Encryption.advantage
      (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n + ε₁ := by
  let g (b : Bool) :=
    ProbComp.eval (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN) b n)
  have hbit (bit : Bool) : Game.succProbability ((g bit).map (· != bit)) ≤
      if bit then ε₁ else ε₀ := by
    simp only [g, Encryption.game, Encryption.gameOn, factoringAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte, PMF.map_bind, PMF.pure_map]
    refine Game.succProbability_bind_le_of_support _ _ fun keys hkeys => ?_
    obtain ⟨d, hd, usePos', aUnit, rUnit', hpk, hrSq, hdec⟩ :=
      exists_factoringAdversary_key hblum hfac hkeys
    rw [show (if bit = true then true else false) = bit by cases bit <;> rfl]
    simp only [hdec]
    rw [hpk, show ((ProbComp.eval (encrypt n (publicKey (d.p * d.q) aUnit.val.val) bit)).bind
          fun ct => PMF.pure (decrypt (secretKey (d.p * d.q) usePos' rUnit'.val.val) ct != bit)) =
        (ProbComp.eval (encrypt n (publicKey (d.p * d.q) aUnit.val.val) bit)).map
          (fun ct => decrypt (secretKey (d.p * d.q) usePos' rUnit'.val.val) ct != bit) from rfl,
      Game.succProbability_map_le_iff_toOuterMeasure_le]
    simpa [bne_iff_ne] using h bit d hd usePos' aUnit rUnit' hrSq
  have hp0 : Game.succProbability (g false) ≤ ε₀ := by
    simpa only [Bool.bne_false, Bool.false_eq_true, ↓reduceIte,
      show PMF.map (fun x : Bool => x) (g false) = g false from PMF.map_id _] using hbit false
  have hp1 : Game.failProbability (g true) ≤ ε₁ := by
    rw [← Game.succProbability_not]
    simpa [Bool.bne_true] using hbit true
  exact (one_le_succ_add_adv_add_fail g).trans (add_le_add (add_le_add hp0 le_rfl) hp1)

/-- Concrete single-bit advantage lower bound (`1 - 18 / 2 ^ n`) for `factoringAdversary factorN`
against `keyGen gen` whenever `gen n` outputs Blum moduli whose prime factors each have at least
`n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least `2 * n - 1` bits for
`n ≥ 1`) factored nontrivially by `factorN`. -/
theorem advantage_factoringAdversary_ge {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q) :
    (1 : ℝ≥0) - (18 : ℝ≥0) / 2 ^ n ≤
      Encryption.advantage
        (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n :=
  tsub_le_iff_right.mpr <| (one_sub_le_advantage_factoringAdversary_of hblum hfac
    (ε₀ := (9 : ℝ≥0) / 2 ^ n) (ε₁ := (9 : ℝ≥0) / 2 ^ n) fun bit d hd usePos _ _ hrSq => by
      simpa only [ite_self] using toOuterMeasure_decrypt_encrypt_ne_le d usePos hrSq bit n
        (hsize d hd)).trans_eq (by ring)

/-- Any concrete resource predicate `Within` admitting `factoringAdversary factorN` at `(n, r)`
cannot satisfy single-bit `Game.IndistinguishableWithin` below `1 - 18 / 2 ^ n`. -/
theorem not_indcpaWithin_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {Resource : Type*}
    {Within : ℕ → Resource → Encryption.Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r (factoringAdversary factorN))
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q)
    (hε : ε n r < 1 - (18 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.game (keyGen gen) encrypt A false k))
      (fun A k => ProbComp.eval (Encryption.game (keyGen gen) encrypt A true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (factoringAdversary factorN) hW
    (hε.trans_le (advantage_factoringAdversary_ge hblum hsize hfac))

/-- Any concrete resource predicate `Within` on `Encryption.WordAdversary` admitting
`Encryption.singleToWordAdversary (factoringAdversary factorN)` at `(n, r)` cannot satisfy
bounded-word `Game.IndistinguishableWithin` below `1 - 18 / 2 ^ n` when `valid` accepts
`1`-bit challenge pairs. -/
theorem not_wordIndcpaWithin_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {factorN : ℕ → ℕ × ℕ}
    {Resource : Type*} {Within : ℕ → Resource → Encryption.WordAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r (Encryption.singleToWordAdversary (factoringAdversary factorN)))
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen gen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true)
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q)
    (hε : ε n r < 1 - (18 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.gameOn valid (keyGen gen) encryptWord A false k))
      (fun A k => ProbComp.eval (Encryption.gameOn valid (keyGen gen) encryptWord A true k))
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r
    (Encryption.singleToWordAdversary (factoringAdversary factorN)) hW ?_
  have heq (bit : Bool) :
      ProbComp.eval (Encryption.gameOn valid (keyGen gen) encryptWord
        (Encryption.singleToWordAdversary (factoringAdversary factorN)) bit n) =
      ProbComp.eval (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN) bit n) :=
    Encryption.eval_gameOn_singleToWordAdversary valid (keyGen gen) encrypt
      (factoringAdversary factorN) bit n h1
  refine hε.trans_le ?_
  simpa only [Game.advantage, heq] using advantage_factoringAdversary_ge hblum hsize hfac

/-- Quantitative QR advantage lower bound (`(1 - 33 / 2 ^ n) / 2`) forced on
`qrDistinguisher (factoringAdversary factorN)` via `advantage_game_le_qr`. -/
theorem qr_advantage_ge_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q) :
    ((1 : ℝ≥0) - (33 : ℝ≥0) / 2 ^ n) / 2 ≤
      Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n) := by
  have h1 := advantage_factoringAdversary_ge hblum hsize hfac
  have h2 := advantage_game_le_qr hblum hsize (factoringAdversary factorN)
  have hle : (1 : ℝ≥0) ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n) +
        (33 : ℝ≥0) / 2 ^ n := by
    calc (1 : ℝ≥0)
        ≤ Encryption.advantage
            (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n +
            (18 : ℝ≥0) / 2 ^ n := tsub_le_iff_right.mp h1
      _ ≤ (2 * Game.advantage
            (qrRealGame (fun k => ProbComp.eval (gen k))
              (qrDistinguisher (factoringAdversary factorN)) n)
            (qrIdealGame (fun k => ProbComp.eval (gen k))
              (qrDistinguisher (factoringAdversary factorN)) n) +
            15 / 2 ^ n) + (18 : ℝ≥0) / 2 ^ n := add_le_add h2 le_rfl
      _ = _ := by ring
  rw [div_le_iff₀ (by norm_num), tsub_le_iff_right]
  simpa only [mul_comm _ (2 : ℝ≥0)] using hle

open Classical in
private theorem card_filter_eq_neg_diff_le {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq2 : 2 < q) (c : ZMod p) :
    (Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ =>
      (uv.1 : ZMod p) = -c ∧ (IsSquare uv.2 ↔ ¬ IsSquare uv.1)).card ≤ (q - 1) / 2 := by
  have hs := two_mul_card_squares_units q hq2
  have hns := card_nonsquares_units q hq2
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out] at hs
  refine (Finset.card_le_card_of_injOn Prod.snd
    (t := Finset.univ.filter fun v : (ZMod q)ˣ => IsSquare v ↔ ¬ IsSquare (-c))
    (fun ⟨u, v⟩ huv => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      obtain ⟨hu, hiff⟩ := (Finset.mem_filter.mp huv).2
      rwa [← Units.isSquare_coe_iff (a := u), hu] at hiff⟩))
    (fun _ hx _ hy h => Prod.ext (Units.ext
      ((Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm)) h)).trans ?_
  by_cases h : IsSquare (-c) <;>
    simp only [h, not_true_eq_false, iff_false, not_false_eq_true, iff_true] <;> omega

private theorem card_nonunit_jacobiNeg_le (d : ModulusDesc) (r : ZMod (d.p * d.q)) :
    (jacobiNegSet d.p d.q |>.filter fun t : (ZMod (d.p * d.q))ˣ =>
      ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))).card ≤
      (d.p - 1) / 2 + (d.q - 1) / 2 := by
  classical
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let hc := ZMod.chineseRemainder hcop
  let e := unitsChineseRemainder hcop
  let badP := Finset.univ.filter fun uv : (ZMod d.p)ˣ × (ZMod d.q)ˣ =>
    (uv.1 : ZMod d.p) = -(hc r).1 ∧ (IsSquare uv.2 ↔ ¬ IsSquare uv.1)
  let badQ := Finset.univ.filter fun uv : (ZMod d.p)ˣ × (ZMod d.q)ˣ =>
    (uv.2 : ZMod d.q) = -(hc r).2 ∧ (IsSquare uv.1 ↔ ¬ IsSquare uv.2)
  have hsub : Finset.image e (jacobiNegSet d.p d.q |>.filter fun t : (ZMod (d.p * d.q))ˣ =>
      ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) ⊆ badP ∪ badQ :=
    Finset.image_subset_iff.mpr fun t ht => by
      obtain ⟨htNeg, htNu⟩ := Finset.mem_filter.mp ht
      have hjac : jacobiSymbol d.p d.q t = -1 := (Finset.mem_filter.mp htNeg).2
      have hdiff : IsSquare (e t).2 ↔ ¬ IsSquare (e t).1 :=
        ⟨fun h2 h1 => by
          linarith [jacobiSymbol_eq_one_of_isSquare d.p d.q
            ((isSquare_iff_unitsChineseRemainder hcop t).mpr ⟨h1, h2⟩)],
         fun hn1 => by_contra fun hn2 => by
          linarith [(Finset.mem_filter.mp ((mem_positiveNonresidues_iff_unitsChineseRemainder
            d.p d.q hcop d.two_lt_p d.two_lt_q t).mpr ⟨hn1, hn2⟩)).2.2]⟩
      simp only [Finset.mem_union, badP, badQ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (crt_not_isUnit_one_add_mul_inv d r t htNu).imp (⟨·, hdiff⟩) (⟨·, hdiff.symm.not_right⟩)
  have hbadP : badP.card ≤ (d.q - 1) / 2 := card_filter_eq_neg_diff_le d.two_lt_q (hc r).1
  have hbadQ : badQ.card ≤ (d.p - 1) / 2 :=
    (Finset.card_le_card_of_injOn Prod.swap (fun _ h => by simpa [badQ] using h)
      Prod.swap_injective.injOn).trans (card_filter_eq_neg_diff_le d.two_lt_p (hc r).2)
  finset_card [hsub, hbadP, hbadQ, e.injective]

private theorem toOuterMeasure_decrypt_idealEncryptPair_false_eq_zero (d : ModulusDesc)
    (usePos : Bool) {a r : ZMod (d.p * d.q)} (hr : r ^ 2 = if usePos then a else -a) :
    ((idealEncryptPair d a false).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ false} = 0 := by
  refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun ct hct hmem => ?_
  supp_cases hct [idealEncryptPair, idealEncryptBit] with
    ⟨_, ⟨_, ⟨t₁, rfl⟩, _, ⟨t₂, rfl⟩, rfl⟩, rfl⟩
  let t := if usePos then t₁ else t₂
  have hsel : (if ([usePos] == [true]) then (encryptBit a t₁.val).val
      else (encryptBit (-a) t₂.val).val) =
      (encryptBit (if usePos then a else -a) t.val).val := by cases usePos <;> rfl
  simp only [Set.mem_ofPred_eq, ne_eq, Bool.not_eq_false, decrypt, secretKey, encSecretKey,
    undelimit_encProd, dropDelimited_encProd, ofBits_encNat, encBool_apply, decide_eq_true_eq,
    hsel] at hmem
  have heq : ((((encryptBit (if usePos then a else -a) t.val).val + 2 * r.val) %
      (d.p * d.q) : ℕ) : ℤ) ≡ (t.val.val.val : ℤ) *
      ((1 + r * (t.val⁻¹ : (ZMod (d.p * d.q))ˣ)).val : ℤ) ^ 2 [ZMOD ((d.p * d.q : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    exact encryptBit_add_two_mul hr
  rw [jacobiSym.mod_left _ (d.p * d.q), heq, ← jacobiSym.mod_left _ (d.p * d.q),
    jacobiSym.mul_left, (mem_jacobiSignSet_iff d.p d.q false t.val).mp t.property,
    show expectedSign false = 1 from rfl, one_mul, jacobiSym.pow_left] at hmem
  linarith [sq_nonneg (jacobiSym ((1 + r * (t.val⁻¹ : (ZMod (d.p * d.q))ˣ)).val : ℤ) (d.p * d.q))]

private theorem toOuterMeasure_decrypt_idealEncryptPair_true_ne_le_two_thirds (d : ModulusDesc)
    (hblum : IsBlumModulus d.p d.q) (usePos : Bool) {a r : ZMod (d.p * d.q)}
    (hr : r ^ 2 = if usePos then a else -a) :
    ((idealEncryptPair d a true).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ true} ≤
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine toOuterMeasure_decrypt_idealEncryptPair_ne_le_of_bad_le d usePos hr true ?_
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_coe]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr
    ((Finset.card_le_card_of_injOn Subtype.val
      (fun t ht => Finset.mem_filter.mpr ⟨t.property, (Finset.mem_filter.mp ht).2⟩)
      Subtype.val_injective.injOn).trans (card_nonunit_jacobiNeg_le d r))) _).trans ?_
  rcases hblum with ⟨⟨_, hp4⟩, ⟨_, hq4⟩, hne⟩
  have hcard := two_mul_card_jacobiSignSet d true
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_ofNat, ENNReal.coe_ofNat,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨_, (Nonempty.some inferInstance : jacobiSignSet d.p d.q true).property⟩).ne')
      (ENNReal.natCast_ne_top _), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hge : 2 * ((d.p - 1) / 2) = d.p - 1 ∧ 2 * ((d.q - 1) / 2) = d.q - 1 ∧
      ((3 ≤ (d.p - 1) / 2 ∧ 1 ≤ (d.q - 1) / 2) ∨
        (1 ≤ (d.p - 1) / 2 ∧ 3 ≤ (d.q - 1) / 2)) := by omega
  exact_mod_cast (by rcases hge.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith :
    ((d.p - 1) / 2 + (d.q - 1) / 2) * 3 ≤ 2 * (jacobiSignSet d.p d.q true).card)

/-- Any polynomial-time factoring oracle returning nontrivial factors of `d.p * d.q` across
`(gen n).support` refutes `Encryption.INDCPA` for `(keyGen gen, encrypt)` whenever `gen n` is
supported on Blum moduli (without prime bit-length lower bounds). -/
theorem not_indcpa_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat))
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hfac : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q) :
    ¬ Encryption.INDCPA (keyGen gen) encrypt := by
  intro hIND
  refine not_negligible_const (c := (1 : ℝ≥0) / 3) (by positivity) ?_
  refine negligible_of_le ((hIND (factoringAdversary factorN)
    (isPPT_factoringAdversary hfacPoly)).add (negligible_const_div_two_pow 2)) fun n => ?_
  have hle := one_sub_le_advantage_factoringAdversary_of (hblum n) (hfac n)
    (ε₀ := (1 : ℝ≥0) / 2 ^ n) (ε₁ := (2 : ℝ≥0) / 3 + 1 / 2 ^ n) fun bit d hd usePos a _ hrSq => by
      cases bit
      · exact (closeTo_encrypt_idealEncrypt d a false n _).trans_eq <| by
          rw [toOuterMeasure_decrypt_idealEncryptPair_false_eq_zero d usePos hrSq, zero_add]
          rfl
      · exact (closeTo_encrypt_idealEncrypt d a true n _).trans
          ((add_le_add (toOuterMeasure_decrypt_idealEncryptPair_true_ne_le_two_thirds d
            (hblum n d hd) usePos hrSq) le_rfl).trans_eq
            (by simp only [↓reduceIte, ENNReal.coe_add]))
  refine le_of_add_le_add_left (a := (2 : ℝ≥0) / 3) <|
    (by norm_num : (2 : ℝ≥0) / 3 + 1 / 3 = 1).trans_le (hle.trans_eq ?_)
  simp only [Pi.add_apply, Nat.cast_ofNat, Encryption.advantage, Encryption.game]
  ring

end Cslib.Crypto.CocksIBE
