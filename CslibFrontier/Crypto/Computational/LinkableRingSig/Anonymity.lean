/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Defs
import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.IdealGame
import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.MultiDDH
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Computational signer anonymity of word-level LSAG signatures under DDH

This file formalizes an **unregistered intermediate step** toward the signer-anonymity theorem of
Liu, Wei, and Wong (*Linkable Spontaneous Anonymous Group Signature for Ad Hoc Groups*, ACISP 2004,
tracked in `#5293`, `#640`) for the word-level LSAG scheme of
`CslibFrontier/Crypto/Computational/LinkableRingSig/Scheme.lean`, proved under the Decisional
Diffie–Hellman assumption `PrimeOrderGroupFamily.DDH` in the fixed-tag-base, no-`Corrupt` model.

## Module layout

* `CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Defs`: challenge, two-stage
  adversary, admissibility predicate, `lsagAnonGame`, and `LSAGFixedBaseNoCorruptAnonSecure`.
* `CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.Sim` (internal): shared
  two-stage continuations, `lsagAnonIdealGame`, the single-secret Multi-DDH distinguisher
  `lsagAnonToMultiDDH`, and its uniform strict-PPT certificate `isPPT_lsagAnonToMultiDDH`.
* `CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.IdealGame` (internal):
  four-hop real-to-ideal advantage bound (`advantage_lsagAnonGame_ideal_split`).
* `CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.MultiDDH` (internal): real
  Multi-DDH advantage (`advantage_multiDDHReal_lsagAnonToMultiDDH_ideal`) and random Multi-DDH
  bit-invariance (`singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq`).

## Main definitions

* `Cslib.Crypto.WordLSAGAnonChallenge`, `Cslib.Crypto.encWordLSAGAnonChallenge`:
  challenge data for word-level LSAG signer anonymity (re-exported from `Anonymity.Defs`).
* `Cslib.Crypto.WordLSAGAnonAdversary`, `Cslib.Crypto.WordLSAGAnonAdversary.IsPPT`:
  two-stage adaptive word-ROM anonymity adversary and its uniform strict-PPT predicate.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonChallengeValid`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGFixedBaseNoCorruptAnonSecure`:
  word-level LSAG signer anonymity game and fixed-base, no-`Corrupt` asymptotic security.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.lsagFixedBaseNoCorruptAnonSecure`: word-level LSAG signer
  anonymity in the fixed-tag-base, no-`Corrupt` shared random-oracle model under
  `PrimeOrderGroupFamily.DDH` (toward Liu–Wei–Wong, ACISP 2004, `#5293`, `#640`).

## References

This formalization provides an intermediate asymptotic word-level signer anonymity theorem toward
Liu, Wei, and Wong (ACISP 2004, tracked in `#5293`, `#640`) in the fixed setup tag-base (`h` vs.
`H₂(ring)`), no-`Corrupt` model under `PrimeOrderGroupFamily.DDH`, without registering additional
assumptions or bibliographic entries. Because `DDH` implies `Negligible` expected inverse group
order (`DDH.negligible_expected_inv_order`), this asymptotic theorem requires a growing-order
`DecodablePrimeOrderGroupFamily` (such as `schnorrDecodableGroups`); `DDH` is refuted on any
fixed-order curve (`ristretto255`, `P-256`, `P-384`), where signer anonymity requires a
non-asymptotic concrete security model rather than `Negligible` bounds.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace DecodablePrimeOrderGroupFamily

private theorem lsagAnon_realToDDHReal_bound (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (adv : WordLSAGAnonAdversary F) (hPPT : adv.IsPPT) (bit : Bool) :
    ∃ A B : ℕ → ℕ, PolynomiallyBounded A ∧ PolynomiallyBounded B ∧
      ∀ n, Game.advantage (F.lsagAnonGame setup ringSize chalBits adv bit n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv bit) n) ≤
        ((A n : ℝ≥0) / 2 ^ n) +
          (B n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  obtain ⟨A₀, B, hA₀, hB, hGame⟩ :=
    F.advantage_lsagAnonGame_ideal_split setup hring hchal hdesc adv hPPT bit
  obtain ⟨num, hnum, hDDH⟩ :=
    F.advantage_multiDDHReal_lsagAnonToMultiDDH_ideal setup hring hchal hdesc adv hPPT bit
  refine ⟨fun n => A₀ n + num n, B, by fun_prop, hB, fun n => ?_⟩
  have h2 : Game.advantage (F.lsagAnonGame setup ringSize chalBits adv bit n)
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv bit) n) ≤
      ((A₀ n : ℝ≥0) / 2 ^ n +
        (B n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) +
      ((num n : ℝ≥0) / 2 ^ n) := by
    have hDDH' : Game.advantage (F.lsagAnonIdealGame setup ringSize chalBits adv bit n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv bit) n) ≤ (num n : ℝ≥0) / 2 ^ n :=
      Game.advantage_comm _ _ ▸ hDDH n
    game_trans [F.lsagAnonIdealGame setup ringSize chalBits adv bit n] using [hGame n, hDDH']
  refine h2.trans_eq ?_
  push_cast
  ring

end DecodablePrimeOrderGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePrimeOrderGroupFamily

/-- **Intermediate step toward Liu-Wei-Wong (ACISP 2004, `#5293`, `#640`): asymptotic word-level
LSAG signer anonymity under `DDH`** in the fixed-tag-base (`h` vs. `H₂(ring)`), no-`Corrupt` shared
random-oracle model. Any uniform strict oracle-PPT two-stage adversary making adaptive `Hash` and
`Sign` queries (without an adaptive `Corrupt` oracle) wins `lsagAnonGame` with negligible
distinguishing advantage between `bit = false` and `bit = true`.

Requires a growing-order `DecodablePrimeOrderGroupFamily` because `DDH` implies negligible expected
inverse group order (`DDH.negligible_expected_inv_order`), refuting `DDH` on any fixed-order curve
(`ristretto255`, `P-256`, `P-384`); fixed-curve signer anonymity requires a non-asymptotic concrete
security model. -/
theorem DDH.lsagFixedBaseNoCorruptAnonSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseNoCorruptAnonSecure setup ringSize chalBits := by
  intro adv hPPT
  obtain ⟨A0, B0, hA0, hB0, hg0⟩ :=
    F.lsagAnon_realToDDHReal_bound setup hring hchal hdesc adv hPPT false
  obtain ⟨A1, B1, hA1, hB1, hg1⟩ :=
    F.lsagAnon_realToDDHReal_bound setup hring hchal hdesc adv hPPT true
  have hMSDDH := hDDH.singleSecretMultiDDH hring
  have hd0 := hMSDDH _ (F.isPPT_lsagAnonToMultiDDH hchal hPPT false)
  have hd1 := hMSDDH _ (F.isPPT_lsagAnonToMultiDDH hchal hPPT true)
  have hinv := DDH.negligible_expected_inv_order hDDH
  have hle : ∀ n, Game.advantage (F.lsagAnonGame setup ringSize chalBits adv false n)
      (F.lsagAnonGame setup ringSize chalBits adv true n) ≤
      ((A0 n : ℝ≥0) / 2 ^ n +
        (B0 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv false) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv false) n) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n) +
      ((A1 n : ℝ≥0) / 2 ^ n +
        (B1 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := fun n => by
    have heq := F.singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq setup ringSize chalBits adv n
    have h01 := Game.advantage_comm
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv true) n)
      (F.lsagAnonGame setup ringSize chalBits adv true n)
    game_trans
      [F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv false) n,
       F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv false) n,
       F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv true) n]
      using [hg0 n, le_rfl, le_of_eq (by rw [heq, Game.advantage_comm]), h01 ▸ hg1 n]
  negligible using hle

end PrimeOrderGroupFamily
end Cslib.Crypto
