/-
Copyright (c) 2026 Samuel Schlesinger, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA.Concrete
import CslibFrontier.Computability.Probabilistic.CoinTape

/-!
# KEM–DEM Hybrid Encryption and CCA Composition Tests

Consolidated concrete, counterexample, and CCA composition regression tests for KEM–DEM
hybrid public-key encryption and encrypted-key KEM constructions.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.HybridEncryption

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- A simple key generator sampling a uniform `n`-bit key as both public and secret key. -/
noncomputable def toyKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  return (k, k)

/-- Deliberately insecure encapsulation that copies the public key as both encapsulated key and
ciphertext, and prefixes `true` so the encapsulated key is non-empty even at `n = 0`. This is the
length-boundary fixture: the leaked key has length `n + 1`, so it never equals an ideal `n`-bit
key. `sameLengthLeakingEncaps` below removes the length difference. -/
def leakingEncaps (_ : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure (true :: pk, true :: pk)

/-- Deterministic decapsulation returning the encapsulation ciphertext directly. -/
def leakingDecaps (_ : ℕ) (_ ctKem : List Bool) : Option (List Bool) := some ctKem

theorem toyKeyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) toyKeyGen := by
  unfold toyKeyGen
  ppt

theorem leakingEncaps_ppt :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => leakingEncaps p.1 p.2) := by
  unfold leakingEncaps
  ppt

theorem leakingDecaps_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => leakingDecaps p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  unfold leakingDecaps
  fun_prop

/-- A uniform KEM distinguisher testing whether the encapsulated key equals the encapsulation
ciphertext `ctKem`. -/
def eqKemDistinguisher : Distinguisher := fun _ challenge =>
  let rest := dropDelimited challenge
  let k := undelimit rest
  let ctKem := dropDelimited rest
  pure (decide (k = ctKem))

theorem eqKemDistinguisher_ppt : IsPPT encBool eqKemDistinguisher := by
  have hk : ComputableInPolyTime
      (fun challenge : List Bool => undelimit (dropDelimited challenge)) encBits encBits :=
    ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited
  have hct : ComputableInPolyTime
      (fun challenge : List Bool => dropDelimited (dropDelimited challenge)) encBits encBits :=
    ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited
  unfold eqKemDistinguisher
  exact (hk.decide_eq' hct).isPPTOn.preprocess (ComputableInPolyTime.snd encUnary encBits)

-- Native runtime checks for `kemRealGame`, `kemIdealGame`, `demGame`, `hybridEncrypt`,
-- and `hybridDecrypt`.

-- Canonical pair equality is exactly component equality; reuse the embedding's injectivity.
example (k₀ k₁ c₀ c₁ : List Bool) :
    encProd encBits encBits (k₀, c₀) = encProd encBits encBits (k₁, c₁) ↔
      k₀ = k₁ ∧ c₀ = c₁ := by
  simp only [(encProd encBits encBits).injective.eq_iff, Prod.mk.injEq]

-- Total frame projections alone admit noncanonical aliases, including a nonempty first component.
example : undelimit [true, true] = undelimit [true, true, false] ∧
    dropDelimited [true, true] = dropDelimited [true, true, false] ∧
    ([true, true] : List Bool) ≠ [true, true, false] := by decide

example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some [])
    0 [] [true, true] = (none : Option (List Bool)) := rfl

example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some [])
    0 [] [true, true, false] = some ([] : List Bool) := rfl

example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some [])
    0 [] [] = (none : Option (List Bool)) := rfl

example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some [])
    0 [] [true] = (none : Option (List Bool)) := rfl

-- The canonical empty pair is accepted, so an empty key/message is not a rejection.
example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some [])
    0 [] [false] = some ([] : List Bool) := rfl

example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => none) (fun _ _ _ => some [])
    0 [] [false] = (none : Option (List Bool)) := rfl

example : hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => none)
    0 [] [false] = (none : Option (List Bool)) := rfl

-- Out-of-space KEM projections reject even when raw `decaps` accepts them; an in-space
-- ciphertext decapsulating to `some []` is accepted and preserved.
example :
    let ctSpace : ℕ → List Bool → Bool := fun _ ct => !ct.isEmpty && !ct.headD true
    let rawDecaps : ℕ → List Bool → List Bool → Option (List Bool) :=
      fun _ _ ct => if ct.headD false then some [true] else some []
    rawDecaps 0 [] [true] = some [true] ∧
    hybridDecrypt ctSpace rawDecaps (fun _ k _ => some k)
      0 [] (encProd encBits encBits ([true], [])) = none ∧
    hybridDecrypt ctSpace rawDecaps (fun _ k _ => some k)
      0 [] (encProd encBits encBits ([false], [])) = some [] := by
  decide

-- Actual CCA replies distinguish accepted empty plaintext from a malformed alias and the challenge.
example : cca2Phase2Oracle encBits
    (hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some []))
    0 [] [false] ((), [true, true, false]) () = pure ([true], ()) := rfl

example : cca2Phase2Oracle encBits
    (hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some []))
    0 [] [false] ((), []) () = pure ([], ()) := rfl

example : cca2Phase2Oracle encBits
    (hybridDecrypt (fun _ _ => true) (fun _ _ _ => some []) (fun _ _ _ => some []))
    0 [] [false] ((), [false]) () = pure ([], ()) := rfl

/-- Every ciphertext produced by `hybridEncrypt leakingEncaps otpEncrypt` decrypts to the original
plaintext bit under
`hybridDecrypt (fun _ _ => true) leakingDecaps (fun n k ct => some (otpDecrypt n k ct))`. -/
example (n : ℕ) (pk sk ct : List Bool) (bit : Bool)
    (hct : ct ∈ (ProbComp.eval (hybridEncrypt leakingEncaps otpEncrypt n pk bit)).support) :
    hybridDecrypt (fun _ _ => true) leakingDecaps
      (fun n k ct => some (otpDecrypt n k ct)) n sk ct = some bit := by
  refine hybridDecrypt_hybridEncrypt (fun _ _ _ => rfl) ?_ ?_ hct
  · intro k ctKem hsupp
    simp only [leakingEncaps, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨rfl, rfl⟩
    rfl
  · intro k ctDem _ hdemSupp
    simp only [otpEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hdemSupp
    subst hdemSupp
    exact congrArg some (otpDecrypt_otpEncrypt n k bit)

/-- Concrete round-trip evaluation of `hybridDecrypt` on an encoded `(ctKem, ctDem)` pair. -/
example (bit : Bool) :
    hybridDecrypt (fun _ _ => true) leakingDecaps (fun n k ct => some (otpDecrypt n k ct)) 4 []
      (encProd encBits encBits ([true, false], [true ^^ bit])) = some bit := by
  rw [hybridDecrypt_encProd]
  simp [leakingDecaps, otpDecrypt]

/-- In `kemRealGame`, `eqKemDistinguisher` always outputs `true` on `leakingEncaps`. -/
theorem eval_kemRealGame_leaking (n : ℕ) :
    ProbComp.eval (kemRealGame toyKeyGen leakingEncaps eqKemDistinguisher n) =
      PMF.pure true := by
  simp only [kemRealGame, kemRealGameWith,
    toyKeyGen, leakingEncaps, eqKemDistinguisher, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
    decide_true, PMF.bind_const]

/-- In `kemIdealGame`, `eqKemDistinguisher` always outputs `false` on `leakingEncaps` because the
ideal key `kIdeal` has length `n` while `ctKem = true :: pk` has length `n + 1`. -/
theorem eval_kemIdealGame_leaking (n : ℕ) :
    ProbComp.eval (kemIdealGame (fun n => n) toyKeyGen leakingEncaps eqKemDistinguisher n) =
      PMF.pure false := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith,
    toyKeyGen, leakingEncaps, eqKemDistinguisher, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  trans (BitString.uniformList n).bind (fun _ => PMF.pure false)
  · refine PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_
    trans (BitString.uniformList n).bind (fun _ => PMF.pure false)
    · refine PMF.bind_congr_on_support _ _ _ fun kIdeal hkIdeal => ?_
      have hlenPk := BitString.length_of_mem_support_uniformList hpk
      have hlenIdeal := BitString.length_of_mem_support_uniformList hkIdeal
      have hne : kIdeal ≠ true :: pk := by
        intro heq
        have := congrArg List.length heq
        simp [hlenPk, hlenIdeal] at this
      simp [hne]
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

/-- The leaking KEM is not IND-CPA secure: `eqKemDistinguisher` achieves advantage `1` at every
security parameter. -/
theorem not_kemINDCPA_leaking : ¬ KEMINDCPA (fun n => n) toyKeyGen leakingEncaps := by
  intro hsecure
  have hneg := hsecure eqKemDistinguisher eqKemDistinguisher_ppt
  simp only [eval_kemRealGame_leaking, eval_kemIdealGame_leaking] at hneg
  have hone : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

/- ### A leaking KEM of the right length -/

/-- Deliberately insecure encapsulation that copies the public key as both encapsulated key and
ciphertext. Under `toyKeyGen` the leaked key is a uniform `n`-bit word, the same length as the
ideal key, so a length test cannot detect it. -/
def sameLengthLeakingEncaps (_ : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure (pk, pk)

theorem sameLengthLeakingEncaps_ppt :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => sameLengthLeakingEncaps p.1 p.2) := by
  unfold sameLengthLeakingEncaps
  ppt

/-- A uniform `n`-bit word equals a fixed `n`-bit word with probability `2⁻ⁿ`. -/
theorem uniformList_bind_decide_eq_apply_true {n : ℕ} {w : List Bool} (hw : w.length = n) :
    ((BitString.uniformList n).bind fun k => PMF.pure (decide (k = w))) true = (2 ^ n)⁻¹ := by
  rw [show (fun k => PMF.pure (decide (k = w))) = PMF.pure ∘ fun k => decide (k = w) from rfl,
    PMF.bind_pure_comp, BitString.uniformList_map_apply]
  subst hw
  have hcard : (Finset.univ.filter fun r : Fin w.length → Bool =>
      decide (List.ofFn r = w) = true).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨w.get, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_singleton]
    constructor
    · intro h
      exact List.ofFn_injective (h.trans (List.ofFn_get w).symm)
    · rintro rfl
      exact List.ofFn_get w
  rw [hcard, Nat.cast_one, one_div]

/-- In `kemRealGame`, `eqKemDistinguisher` always outputs `true` on `sameLengthLeakingEncaps`. -/
theorem eval_kemRealGame_sameLengthLeaking (n : ℕ) :
    ProbComp.eval (kemRealGame toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher n) =
      PMF.pure true := by
  simp only [kemRealGame, kemRealGameWith,
    toyKeyGen, sameLengthLeakingEncaps, eqKemDistinguisher, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
    decide_true, PMF.bind_const]

/-- In `kemIdealGame`, `eqKemDistinguisher` outputs `true` on `sameLengthLeakingEncaps` exactly
when the independent ideal key equals the public key, which has probability `2⁻ⁿ`. -/
theorem eval_kemIdealGame_sameLengthLeaking_true (n : ℕ) :
    ProbComp.eval (kemIdealGame (fun n => n) toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher n) true =
      (2 ^ n)⁻¹ := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith,
    toyKeyGen, sameLengthLeakingEncaps, eqKemDistinguisher, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply]
  calc
    _ = ∑' pk, BitString.uniformList n pk * (2 ^ n)⁻¹ := by
      refine tsum_congr fun pk => ?_
      by_cases hpk : pk ∈ (BitString.uniformList n).support
      · rw [uniformList_bind_decide_eq_apply_true
          (BitString.length_of_mem_support_uniformList hpk)]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hpk, zero_mul, zero_mul]
    _ = (2 ^ n)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- `eqKemDistinguisher` distinguishes `sameLengthLeakingEncaps` with advantage exactly
`1 - 2⁻ⁿ`: it accepts with probability `1` in the real game and `2⁻ⁿ` in the ideal game. -/
theorem advantage_kem_sameLengthLeaking (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemRealGame toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher n))
        (ProbComp.eval (kemIdealGame (fun n => n) toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher n)) =
      1 - (2 ^ n)⁻¹ := by
  have hle : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [Game.advantage, Game.succProbability, Game.succProbability,
    eval_kemRealGame_sameLengthLeaking, eval_kemIdealGame_sameLengthLeaking_true,
    PMF.pure_apply_self, ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_ofNat, NNReal.nnDist_eq, tsub_eq_zero_of_le hle, max_eq_left zero_le]

/-- At `n = 1` the advantage is `1 / 2`. -/
example :
    Game.advantage
        (ProbComp.eval (kemRealGame toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher 1))
        (ProbComp.eval (kemIdealGame (fun n => n) toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher 1)) =
      1 / 2 := by
  rw [advantage_kem_sameLengthLeaking,
    tsub_eq_iff_eq_add_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
  norm_num

/-- At `n = 2` the advantage is `3 / 4`. -/
example :
    Game.advantage
        (ProbComp.eval (kemRealGame toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher 2))
        (ProbComp.eval (kemIdealGame (fun n => n) toyKeyGen sameLengthLeakingEncaps
          eqKemDistinguisher 2)) =
      3 / 4 := by
  rw [advantage_kem_sameLengthLeaking,
    tsub_eq_iff_eq_add_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
  norm_num

/-- The same-length leaking KEM is not IND-CPA secure: the advantage `1 - 2⁻ⁿ` of
`eqKemDistinguisher` plus the negligible `2⁻ⁿ` is the constant `1`. -/
theorem not_kemINDCPA_sameLengthLeaking :
    ¬ KEMINDCPA (fun n => n) toyKeyGen sameLengthLeakingEncaps := by
  intro hsecure
  have hneg := hsecure eqKemDistinguisher eqKemDistinguisher_ppt
  simp only [advantage_kem_sameLengthLeaking] at hneg
  have hsum := hneg.add_fun (negligible_geometric (ratio := 2⁻¹) (by norm_num))
  refine not_negligible_const one_ne_zero (?_ : Negligible fun _ => (1 : ℝ≥0))
  convert hsum using 2 with n
  rw [inv_pow, tsub_add_cancel_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]

/-- For `1 ≤ n`, specializing `advantage_hybridGame_le_two_mul` to `otpEncrypt` eliminates the
DEM advantage term via `advantage_demGame_otpEncrypt_eq_zero`. -/
example (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (adversary : Adversary) {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (game keyGen (hybridEncrypt encaps otpEncrypt) adversary false n))
      (ProbComp.eval (game keyGen (hybridEncrypt encaps otpEncrypt) adversary true n)) ≤
      2 * Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMHiddenBitDistinguisher otpEncrypt adversary) n))
        (ProbComp.eval
          (kemIdealGame (fun n => n) keyGen encaps
            (hybridToKEMHiddenBitDistinguisher otpEncrypt adversary) n)) := by
  have h := advantage_hybridGame_le_two_mul (fun n => n) keyGen encaps otpEncrypt adversary n
  rwa [advantage_demGame_otpEncrypt_eq_zero hn, add_zero] at h

/-- For `1 ≤ n`, specializing `advantage_hybridGame_le` to `otpEncrypt` eliminates the DEM
advantage term via `advantage_demGame_otpEncrypt_eq_zero`. -/
example (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (adversary : Adversary) {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (game keyGen (hybridEncrypt encaps otpEncrypt) adversary false n))
      (ProbComp.eval (game keyGen (hybridEncrypt encaps otpEncrypt) adversary true n)) ≤
      Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher otpEncrypt adversary false) n))
        (ProbComp.eval
          (kemIdealGame (fun n => n) keyGen encaps
            (hybridToKEMDistinguisher otpEncrypt adversary false) n)) +
      Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher otpEncrypt adversary true) n))
        (ProbComp.eval
          (kemIdealGame (fun n => n) keyGen encaps
            (hybridToKEMDistinguisher otpEncrypt adversary true) n)) := by
  have h := advantage_hybridGame_le (fun n => n) keyGen encaps otpEncrypt adversary n
  rwa [advantage_demGame_otpEncrypt_eq_zero hn, add_zero] at h

/-- Undecryptable security-game test fixture that draws a uniform `keyLen n`-bit key, discards any
recovery information, and emits `[]`, making `kemRealGame` and `kemIdealGame` distributionally
identical. No `decaps` can recover the encapsulated key on every supported output when
`1 ≤ keyLen n`; this
fixture exercises the `KEMINDCPA` security predicate and reduction only. -/
noncomputable def idealEncaps (keyLen : ℕ → ℕ) (n : ℕ) (_ : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList (keyLen n)
  return (k, [])

theorem idealEncaps_ppt {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => idealEncaps keyLen p.1 p.2) := by
  have hk : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => BitString.sampleList (keyLen p.1)) :=
    (hkeyLen.comp' (ComputableInPolyTime.fst _ _)).sampleList
  have hret : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (p.2, ([] : List Bool)))
      (encProd (encProd encUnary encBits) encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const [])
  unfold idealEncaps
  exact hk.bind_with hret.isPPTOn

theorem eval_kemRealGame_idealEncaps_eq_ideal (keyLen : ℕ → ℕ) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (kemRealGame toyKeyGen (idealEncaps keyLen) D n) =
      ProbComp.eval (kemIdealGame keyLen toyKeyGen (idealEncaps keyLen) D n) := by
  simp only [kemRealGame, kemRealGameWith,
    kemIdealGame, kemIdealGameWith, idealEncaps, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

theorem kemINDCPA_idealEncaps (keyLen : ℕ → ℕ) :
    KEMINDCPA keyLen toyKeyGen (idealEncaps keyLen) := by
  intro D _
  simpa only [eval_kemRealGame_idealEncaps_eq_ideal, Game.advantage_self] using negligible_zero

/-- Instantiation of the security reduction `KEMINDCPA.hybrid_otpEncrypt_indcpa` on the
undecryptable security-game fixture `idealEncaps` and `otpEncrypt` (security predicate only). -/
theorem indcpa_hybridEncrypt_idealEncaps_otpEncrypt :
    INDCPA toyKeyGen (hybridEncrypt (idealEncaps (fun n => n)) otpEncrypt) :=
  (kemINDCPA_idealEncaps (fun n => n)).hybrid_otpEncrypt_indcpa
    toyKeyGen_ppt (idealEncaps_ppt (by fun_prop))

/-- Concrete 3-bit word one-time pad encryption and decryption round-trip on
`k = [true, false, true]` and `m = [true, true, false]`. -/
example :
    otpWordDecrypt 3 [true, false, true]
      (BitString.listXor 3 [[true, false, true], [true, true, false]]) =
      [true, true, false] := by decide

example :
    ProbComp.eval (otpWordEncrypt 3 [true, false, true] [true, true, false]) [false, true, true] =
      1 := by
  have h : [false, true, true] =
      BitString.listXor 3 [[true, false, true], [true, true, false]] := by decide
  rw [otpWordEncrypt, otpKeyWordEncrypt, ProbComp.eval_pure, h, PMF.pure_apply_self]

/-- Instantiation of the word-message security reduction `KEMINDCPA.hybrid_otpWordEncrypt_indcpa`
on `idealEncaps` and `otpWordEncrypt`. -/
theorem indcpa_hybridEncrypt_idealEncaps_otpWordEncrypt :
    WordINDCPA toyKeyGen (hybridEncrypt (idealEncaps (fun n => n)) otpWordEncrypt) :=
  (kemINDCPA_idealEncaps (fun n => n)).hybrid_otpWordEncrypt_indcpa
    toyKeyGen_ppt (idealEncaps_ppt (by fun_prop))

/- ### Key length is independent of the security parameter -/

/-- The existing security-only fixture also works with twice the security parameter in key bits.
This checks the generalized composition, not decapsulation of the fixture's discarded key. -/
theorem indcpaOf_hybridEncrypt_doubleKey_otp :
    INDCPAOf encBits toyKeyGen
      (hybridEncrypt (idealEncaps (fun n => 2 * n)) (otpKeyWordEncrypt (fun n => 2 * n))) :=
  (kemINDCPA_idealEncaps (fun n => 2 * n)).hybrid_indcpa
    (demOneTimeKeyINDCPA_otpKeyWordEncrypt _) toyKeyGen_ppt
    (idealEncaps_ppt (by fun_prop)) (isPPTOn_otpKeyWordEncrypt (by fun_prop))

/-- Supported keys have exactly the chosen length, including the zero-length case. -/
example (keyLen : ℕ → ℕ) (n : ℕ) (pk k ct : List Bool)
    (h : (k, ct) ∈ (ProbComp.eval (idealEncaps keyLen n pk)).support) :
    k.length = keyLen n ∧ ct = [] := by
  simp only [idealEncaps, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨k', hk, heq⟩ := h
  cases heq
  exact ⟨BitString.length_of_mem_support_uniformList hk, rfl⟩

/-- The generic correctness theorem is independent of the key schedule. Here it recovers every
`2 * n`-bit message using the deliberately insecure, but correctly decryptable, leaking KEM. -/
example (n : ℕ) (pk sk ct m : List Bool) (hm : m.length = 2 * n)
    (hct : ct ∈ (ProbComp.eval
      (hybridEncrypt sameLengthLeakingEncaps (otpKeyWordEncrypt (fun n => 2 * n))
        n pk m)).support) :
    hybridDecrypt (fun _ _ => true) leakingDecaps
      (fun n k ct => some (otpKeyWordDecrypt (fun n => 2 * n) n k ct)) n sk ct = some m := by
  refine hybridDecrypt_hybridEncrypt (fun _ _ _ => rfl) ?_ ?_ hct
  · intro k ctKem hsupp
    simp only [sameLengthLeakingEncaps, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨rfl, rfl⟩
    rfl
  · intro k ctDem _ hdemSupp
    simp only [otpKeyWordEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hdemSupp
    subst ctDem
    exact congrArg some (otpKeyWordDecrypt_otpKeyWordEncrypt (fun n => 2 * n) n k hm)

/-- Zero key length is permitted by the security predicate; correctness of this zero-width pad
is restricted to the empty message. -/
example : KEMINDCPA (fun _ => 0) toyKeyGen (idealEncaps (fun _ => 0)) :=
  kemINDCPA_idealEncaps _

example (n : ℕ) (pk : List Bool) :
    ProbComp.eval (idealEncaps (fun _ => 0) n pk) = PMF.pure ([], []) := by
  simp [idealEncaps, BitString.sampleList]

/- ### The equal-length rule has force -/

/-- A toy length-only word encryption: the ciphertext of `m` is `List.replicate m.length false`,
so it reveals the length of `m` and nothing else. -/
def lengthOnlyEncrypt (_ : ℕ) (_ m : List Bool) : ProbComp (List Bool) :=
  pure (List.replicate m.length false)

/-- The length-only scheme satisfies `WordINDCPA`: an equal-length pair gives the same ciphertext
in both experiments, and an unequal-length pair is inadmissible. -/
theorem wordINDCPA_lengthOnly : WordINDCPA toyKeyGen lengthOnlyEncrypt := by
  intro adversary _ c
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with n
  have heq :
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen
        lengthOnlyEncrypt adversary false n) =
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen
        lengthOnlyEncrypt adversary true n) := by
    simp only [gameOn, toyKeyGen, lengthOnlyEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, apply_ite ProbComp.eval]
    congr 1 with keys : 1
    congr 1 with choice : 1
    by_cases hlen : choice.msg₀.length = choice.msg₁.length <;> simp [hlen]
  simp [heq]

/-- A word adversary that submits the pair `([], [false])` of unequal lengths and guesses whether
the ciphertext is `[false]`. -/
def lengthAdversary : WordAdversary where
  choose _ _ := pure { msg₀ := [], msg₁ := [false], state := [] }
  guess _ _ ct := pure (decide (ct = [false]))

/-- `lengthAdversary` is uniform strict PPT. -/
theorem lengthAdversary_isPPT : lengthAdversary.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by
    have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits := by fun_prop
    exact (ComputableInPolyTime.decide_eq' (encB := encBits) hct
      (ComputableInPolyTime.const [false])).isPPTOn

/-- Without the equal-length rule the length-only scheme is insecure: `lengthAdversary` wins the
unrestricted game with advantage `1`, so `lengthOnlyEncrypt` does not satisfy
`INDCPAOf encBits`. Together with `wordINDCPA_lengthOnly`, this shows that `WordINDCPA` is strictly
weaker than the unrestricted notion. -/
theorem not_indcpaOf_lengthOnly : ¬ INDCPAOf encBits toyKeyGen lengthOnlyEncrypt := by
  intro hsecure
  have hneg := hsecure lengthAdversary lengthAdversary_isPPT
  have hfalse (n : ℕ) :
      ProbComp.eval (game toyKeyGen lengthOnlyEncrypt lengthAdversary false n) =
        PMF.pure false := by
    simp only [gameOn, toyKeyGen, lengthOnlyEncrypt, lengthAdversary, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      PMF.bind_const]
    rfl
  have htrue (n : ℕ) :
      ProbComp.eval (game toyKeyGen lengthOnlyEncrypt lengthAdversary true n) =
        PMF.pure true := by
    simp only [gameOn, toyKeyGen, lengthOnlyEncrypt, lengthAdversary, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      PMF.bind_const]
    rfl
  simp only [hfalse, htrue] at hneg
  have hone : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

end CslibFrontierTests.Crypto.HybridEncryption

end

section

namespace CslibFrontierTests.Crypto.KEMFromPKE

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.HybridEncryption
open scoped NNReal

/-- The existing length-only encryption fixture has a native certificate. -/
theorem lengthOnlyEncrypt_ppt :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => lengthOnlyEncrypt p.1 p.2.1 p.2.2) := by
  unfold lengthOnlyEncrypt
  ppt

/-- Instantiation of the actual encrypted-key constructor at doubled key length. This is a
security-game fixture: the underlying length-only encryption has no correct decryptor. -/
theorem kemINDCPA_doubleKey_lengthOnly :
    KEMINDCPA (fun n => 2 * n) toyKeyGen
      (encryptKeyEncaps (fun n => 2 * n) lengthOnlyEncrypt) :=
  wordINDCPA_lengthOnly.kemINDCPA_encryptKeyEncaps (by fun_prop)

example : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => encryptKeyEncaps (fun n => 2 * n) lengthOnlyEncrypt p.1 p.2) :=
  isPPTOn_encryptKeyEncaps (by fun_prop) lengthOnlyEncrypt_ppt

example : (kemToPKEAdversary (fun n => 2 * n) eqKemDistinguisher).IsPPT :=
  isPPT_kemToPKEAdversary (by fun_prop) eqKemDistinguisher_ppt

/-- PKE → KEM → hybrid PKE, using the existing arbitrary-key-length one-time pad DEM. -/
theorem indcpaOf_hybrid_doubleKey_lengthOnly :
    INDCPAOf encBits toyKeyGen
      (hybridEncrypt (encryptKeyEncaps (fun n => 2 * n) lengthOnlyEncrypt)
        (otpKeyWordEncrypt (fun n => 2 * n))) :=
  kemINDCPA_doubleKey_lengthOnly.hybrid_indcpa
    (demOneTimeKeyINDCPA_otpKeyWordEncrypt _) toyKeyGen_ppt
    (isPPTOn_encryptKeyEncaps (by fun_prop) lengthOnlyEncrypt_ppt)
    (isPPTOn_otpKeyWordEncrypt (by fun_prop))

/-- The original word decryptor serves directly as the KEM decryptor. This identity-encryption
fixture is correctly decryptable but insecure. -/
example (keyLen : ℕ → ℕ) (n : ℕ) (pk k ct : List Bool)
    (h : (k, ct) ∈ (ProbComp.eval
      (encryptKeyEncaps keyLen (fun _ _ m => pure m) n pk)).support) :
    ct = k := by
  exact decrypt_encryptKeyEncaps (fun _ _ c => c)
    (sk := []) (fun _ _ _ hc => by simpa using hc) h

/-- Zero-length encapsulation encrypts exactly the empty word, with no random key bits. -/
example (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (n : ℕ) (pk : List Bool) :
    ProbComp.eval (encryptKeyEncaps (fun _ => 0) encrypt n pk) =
      (ProbComp.eval (encrypt n pk [])).map (fun ct => ([], ct)) := by
  simp [encryptKeyEncaps, BitString.sampleList]

example : KEMINDCPA (fun _ => 0) toyKeyGen
    (encryptKeyEncaps (fun _ => 0) lengthOnlyEncrypt) :=
  wordINDCPA_lengthOnly.kemINDCPA_encryptKeyEncaps (by fun_prop)

/-- Revealing the sampled key gives positive distinguishing advantage even at key length one.
The ideal experiment guesses the independent key correctly with probability one half. -/
theorem advantage_encryptKeyEncaps_revealing (n : ℕ) :
    Game.advantage
      (ProbComp.eval (kemRealGame (fun _ => pure ([], []))
        (encryptKeyEncaps (fun _ => 1) (fun _ _ m => pure m)) eqKemDistinguisher n))
      (ProbComp.eval (kemIdealGame (fun _ => 1) (fun _ => pure ([], []))
        (encryptKeyEncaps (fun _ => 1) (fun _ _ m => pure m)) eqKemDistinguisher n)) =
      (1 : ℝ≥0) / 2 := by
  simp only [kemRealGame, kemRealGameWith,
    kemIdealGame, kemIdealGameWith, encryptKeyEncaps, eqKemDistinguisher,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    BitString.uniformList_succ, BitString.uniformList_zero, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, PMF.bind_bind, PMF.pure_bind,
    decide_true, PMF.bind_const, Game.advantage, Game.succProbability, PMF.bind_apply,
    PMF.uniformOfFintype_apply,
    Fintype.card_bool, tsum_bool]
  norm_num [NNReal.nnDist_eq]
  rw [ENNReal.toNNReal_add] <;>
    norm_num [ENNReal.toNNReal_add, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat, ENNReal.mul_eq_top, ENNReal.inv_eq_top]
  norm_num [NNReal.sub_def, Real.toNNReal_div]
  rw [Real.toNNReal_of_nonpos (by norm_num)]
  positivity

/-- The canonical KEM predicate rejects identity encryption: one uniform distinguisher has
constant advantage one half at every security parameter. -/
theorem not_kemINDCPA_encryptKeyEncaps_revealing :
    ¬ KEMINDCPA (fun _ => 1) (fun _ => pure ([], []))
      (encryptKeyEncaps (fun _ => 1) (fun _ _ m => pure m)) := by
  intro hsecure
  have hneg := hsecure eqKemDistinguisher eqKemDistinguisher_ppt
  simp only [advantage_encryptKeyEncaps_revealing] at hneg
  exact not_negligible_const (by positivity) hneg

end CslibFrontierTests.Crypto.KEMFromPKE

end

section

namespace CslibFrontierTests.Crypto.HybridDEMCCA

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM

private noncomputable def echoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

private theorem echoCipher_ctLen : ∀ n, echoCipher.CiphertextLength n n := by
  intro n _ _ msg hmsg c hc
  change c ∈ (ProbComp.eval (pure msg)).support at hc
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  exact hmsg

def fixedKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])
def fixedEncaps (_ : ℕ) (_ : List Bool) : ProbComp (List Bool × List Bool) := pure ([], [])
def identityDecaps (_ : ℕ) (_ ct : List Bool) : Option (List Bool) := some ct

theorem fixedKeyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) fixedKeyGen := by
  unfold fixedKeyGen
  ppt

theorem fixedEncaps_ppt : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => fixedEncaps p.1 p.2) := by
  unfold fixedEncaps
  ppt

theorem identityDecaps_polyTime : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool => identityDecaps p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  unfold identityDecaps
  fun_prop

/-- The actual Encrypt-then-MAC key is a framed `n`-bit encryption key and a `2*n`-bit MAC key.
Its encoded length is `4*n+1`; it is not a uniform word of that length. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (n : ℕ) (k : List Bool)
    (hk : k ∈ (ProbComp.eval
      ((prfEncryptThenMAC family hprf.polyTime hprf.length_eq).keyGen n)).support) :
    (undelimit k).length = n ∧ (dropDelimited k).length = 2 * n ∧ k.length = 4 * n + 1 := by
  change k ∈ (ProbComp.eval (do
    let ke ← BitString.sampleList n
    let km ← BitString.sampleList (2 * n)
    return encProd encBits encBits (ke, km))).support at hk
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨ke, hke, km, hkm, rfl⟩ := hk
  have he := BitString.length_of_mem_support_uniformList hke
  have hm := BitString.length_of_mem_support_uniformList hkm
  simp [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, he,
    hm]
  omega

def headAdversary : WordCCA2Adversary where
  choose n _ := pure { msg₀ := List.replicate n false, msg₁ := List.replicate n true, state := [] }
  guess _ _ ct := pure ((dropDelimited ct).headD false)

theorem headAdversary_ppt : headAdversary.IsPPT := by
  constructor
  · exact ((by fun_prop : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ({ msg₀ := List.replicate p.1 false, msg₁ := List.replicate p.1 true, state := [] } :
          ChoiceOut (List Bool)))
      (encProd encUnary encBits) (encChoiceOut encBits)).isOraclePPTOn).isOraclePPT
  · exact (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (dropDelimited p.2.2).headD false)
      (encProd encUnary (encProd encBits encBits)) encBool).isOraclePPTOn

theorem eval_headAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (hybridDEMGame echoCipher (fun _ _ => true)
      fixedKeyGen fixedEncaps identityDecaps headAdversary bit (n + 1)) = PMF.pure bit := by
  cases bit <;> simp [hybridDEMGame, fixedKeyGen, fixedEncaps, echoCipher, cca2GameOn,
    headAdversary, encProd_apply, encBits_apply, dropDelimited_delimit_append, List.replicate_succ]

/-- There is no unconditional security conclusion: the middle game of the echo cipher exposes
the challenge bit at every positive security parameter. -/
example (n : ℕ) : Game.advantage
    (ProbComp.eval (hybridDEMGame echoCipher (fun _ _ => true)
      fixedKeyGen fixedEncaps identityDecaps headAdversary false (n + 1)))
    (ProbComp.eval (hybridDEMGame echoCipher (fun _ _ => true)
      fixedKeyGen fixedEncaps identityDecaps headAdversary true (n + 1))) = 1 := by
  simp [eval_headAdversary, Game.advantage, Game.succProbability]

/-- A prechallenge query on the distinguished component, followed by the challenge itself
and a different KEM component carrying the same DEM word. -/
def phaseAdversary : WordCCA2Adversary where
  choose _ _ := do
    let reply ← List.take 1 <$> ProbOracleComp.query ((), encProd encBits encBits ([], []))
    return { msg₀ := [], msg₁ := [], state := reply }
  guess _ saved ct := do
    let rejected ← List.take 1 <$> ProbOracleComp.query ((), ct)
    let changed ← List.take 1 <$> ProbOracleComp.query
      ((), encProd encBits encBits ([true], dropDelimited ct))
    return saved == [true] && rejected == [] && changed == [true]

theorem phaseAdversary_ppt : phaseAdversary.IsPPT := by
  constructor
  · have hq := IsOraclePPTOn.query_take ()
      (ComputableInPolyTime.const (encProd encBits encBits ([], []))
        (encIn := encProd encUnary encBits))
      (ComputableInPolyTime.const 1)
    have hout : ComputableInPolyTime
        (fun reply : List Bool => ({ msg₀ := [], msg₁ := [], state := reply } :
          ChoiceOut (List Bool)))
        encBits (encChoiceOut encBits) := by fun_prop
    simpa only [phaseAdversary, bind_pure_comp] using (hq.map hout).isOraclePPT
  · let I := encProd encUnary (encProd encBits encBits)
    have hfirst := IsOraclePPTOn.query_take ()
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) I encBits)
      (ComputableInPolyTime.const 1)
    have hrequest : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool =>
          encProd encBits encBits ([true], dropDelimited p.1.2.2)) (encProd I encBits) encBits := by
      polytime
    have hsecond := IsOraclePPTOn.query_take () hrequest (ComputableInPolyTime.const 1)
    have hout : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List Bool) × List Bool =>
          p.1.1.2.1 == [true] && p.1.2 == [] && p.2 == [true])
        (encProd (encProd I encBits) encBits) encBool := by polytime
    simpa only [phaseAdversary, bind_pure_comp] using hfirst.bind_with (hsecond.map_with hout)

theorem eval_phaseAdversary_zero (bit : Bool) :
    ProbComp.eval (hybridDEMGame echoCipher (fun _ _ => true)
      fixedKeyGen fixedEncaps identityDecaps phaseAdversary bit 0) = PMF.pure true := by
  cases bit <;> rfl

/-- The actual symmetric experiment of the reduction has the same trace at width zero.
The encryption query returns `[]`, while accepted empty plaintext replies are `[true]`. -/
example (bit : Bool) : ProbComp.eval (echoCipher.ccaOneTimeGame
    (hybridToOneTimeCCAAdversary echoCipher (fun _ _ => true)
      fixedKeyGen fixedEncaps identityDecaps
      id (fun _ ct => ct.length + 1) phaseAdversary) bit 0) = PMF.pure true := by
  rw [← eval_hybridDEMGame echoCipher (fun _ _ => true) fixedKeyGen fixedEncaps identityDecaps id
    (fun _ ct => ct.length + 1) phaseAdversary bit 0]
  · exact eval_phaseAdversary_zero bit
  · intro k hk msg hmsg ct hct
    exact (echoCipher_ctLen 0 k hk msg hmsg ct hct).le
  · intro k _ ct
    simp [echoCipher, encSilentOption_some, encBits_apply]

/-- Reject a noncanonical alias with a nonempty KEM projection before making an external call. -/
example : hybridDEMHandler echoCipher (fun _ _ => true)
    identityDecaps (fun _ ct => ct.length + 1) 0 [] [true] ((), [true, true]) = pure [] := rfl

/-- Reject a canonical pair whose KEM projection lies outside `ctSpace` before querying. -/
example : hybridDEMHandler echoCipher (fun _ ct => !ct.isEmpty && !ct.headD true)
    identityDecaps (fun _ ct => ct.length + 1)
    0 [] [true] ((), encProd encBits encBits ([true], [])) = pure [] := rfl

/-- A failure of local decapsulation remains rejection, not an accepted empty plaintext. -/
example : hybridDEMHandler echoCipher (fun _ _ => true)
    (fun _ _ _ => none) (fun _ ct => ct.length + 1)
    0 [] [] ((), encProd encBits encBits ([true], [])) = pure [] := rfl

/-- At width zero the real PRF Encrypt-then-MAC sampler returns the frame delimiter. A uniform
one-bit sampler also permits `[true]`, so replacing the real sampler would change the experiment. -/
theorem eval_prfKeyGen_zero {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    ProbComp.eval ((prfEncryptThenMAC family hprf.polyTime hprf.length_eq).keyGen 0) =
      PMF.pure [false] := by
  change ProbComp.eval (do
    let ke ← BitString.sampleList 0
    let km ← BitString.sampleList 0
    return encProd encBits encBits (ke, km)) = _
  simp [BitString.sampleList, encProd_apply, encBits_apply, delimit]

example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    [true] ∈ (ProbComp.eval (BitString.sampleList 1)).support ∧
      [true] ∉ (ProbComp.eval
        ((prfEncryptThenMAC family hprf.polyTime hprf.length_eq).keyGen 0)).support := by
  constructor
  · rw [BitString.eval_sampleList]
    exact BitString.mem_support_uniformList_iff.mpr rfl
  · rw [eval_prfKeyGen_zero hprf]
    simp

/-- Supported challenge encryption still recovers the message under the override, even if the
original decapsulator rejects the selected KEM component. -/
example (E : SymmetricCipher) (n : ℕ) (k ctK sk msg ct : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) (hm : msg.length = n)
    (hc : ct ∈ (ProbComp.eval (E.encrypt n k msg)).support) :
    hybridDecrypt (fun _ _ => true) (fun _ _ q => if q == ctK then some k else none)
      E.decrypt n sk (encProd encBits encBits (ctK, ct)) = some msg := by
  rw [hybridDecrypt_encProd]
  simpa using E.decrypt_encrypt n k hk msg hm ct hc

end CslibFrontierTests.Crypto.HybridDEMCCA

end

section

namespace CslibFrontierTests.Crypto.KEMFromPKECCA

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.HybridEncryption
open scoped NNReal

/-- The nonidentity schedule uses the actual CCA assumption and existing security predicates. -/
example (ctSpace : ℕ → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (hsecure : WordINDCCA2 keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none)) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps (fun n => 2 * n) encrypt) decrypt D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace (fun n => 2 * n) keyGen
        (encryptKeyEncaps (fun n => 2 * n) encrypt) decrypt D n)) (IsOraclePPT encBool) :=
  hsecure.indistinguishable_encryptKeyEncaps (by fun_prop)

/-- The negative fixture needs no secret key. -/
def tagKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

theorem tagKeyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) tagKeyGen :=
  (ComputableInPolyTime.const ([], [])).isPPTOn

/-- A redundant tag is prepended to the ciphertext. This fixture is correct but insecure. -/
def tagEncrypt (_ : ℕ) (_ : List Bool) (m : List Bool) : ProbComp (List Bool) :=
  pure (false :: m)

/-- Either tag decodes the same message; an empty ciphertext is rejected. -/
def tagDecrypt (_ : ℕ) (_ : List Bool) (ct : List Bool) : Option (List Bool) :=
  if ct.isEmpty then none else some ct.tail

/-- Query the flipped tag and compare its bounded reply to the shown key. Reading at most
`shownKey.length + 1` bits gives a strict oracle-PPT adversary even for arbitrarily long replies. -/
def tagDistinguisher : OracleDistinguisher := fun _ input => do
  let key := undelimit (dropDelimited input)
  let ct := dropDelimited (dropDelimited input)
  let reply ← List.take (key.length + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), true :: ct.tail)
  return reply == true :: key

theorem tagDistinguisher_ppt : IsOraclePPT encBool tagDistinguisher := by
  have hquery : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take ((undelimit (dropDelimited p.2)).length + 1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: (dropDelimited (dropDelimited p.2)).tail)) :=
    IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
  exact (hquery.map_with (f := fun p reply => reply == true :: undelimit (dropDelimited p.2))
    (by fun_prop)).isOraclePPT

/-- The second query is chosen only after observing rejection of the first, challenge query. -/
def adaptiveTagDistinguisher : OracleDistinguisher := fun n input => do
  let reply ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), dropDelimited (dropDelimited input))
  if reply.isEmpty then tagDistinguisher n input else pure false

theorem adaptiveTagDistinguisher_ppt : IsOraclePPT encBool adaptiveTagDistinguisher := by
  have hfirst : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), dropDelimited (dropDelimited p.2))) :=
    IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
  apply IsOraclePPTOn.isOraclePPT
  exact hfirst.bind_with (IsOraclePPTOn.cond (by fun_prop)
    (tagDistinguisher_ppt.on.preprocess (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn)

private theorem eval_adaptiveContinuation (n : ℕ) (sk pk k ct : List Bool) :
    ProbComp.eval
      (kemCCAContinuation (fun _ _ => true) tagDecrypt adaptiveTagDistinguisher n sk pk k ct) =
      ProbComp.eval
        (kemCCAContinuation (fun _ _ => true) tagDecrypt tagDistinguisher n sk pk k ct) := by
  simp only [kemCCAContinuation, adaptiveTagDistinguisher, encProd_apply, encBits_apply,
    dropDelimited_delimit_append]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map]
  simp [StateT.run, cca2Phase2Oracle]

theorem tagEncrypt_ppt : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
    (fun p => tagEncrypt p.1 p.2.1 p.2.2) := by
  unfold tagEncrypt
  ppt

theorem tagDecrypt_polytime : ComputableInPolyTime
    (fun p => tagDecrypt p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  unfold tagDecrypt
  fun_prop

example : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => encryptKeyEncaps (fun n => 2 * n) tagEncrypt p.1 p.2) :=
  isPPTOn_encryptKeyEncaps (by fun_prop) tagEncrypt_ppt

example : (kemToCCAAdversary (fun n => 2 * n) tagDistinguisher).IsPPT encBits :=
  isPPT_kemToCCAAdversary (by fun_prop) tagDistinguisher_ppt

example : IsPPTOn encUnary encBool
      (kemCCARealGame (fun _ _ => true) tagKeyGen (encryptKeyEncaps (fun n => 2 * n) tagEncrypt)
        tagDecrypt tagDistinguisher) ∧
    IsPPTOn encUnary encBool
      (kemCCAIdealGame (fun _ _ => true) (fun n => 2 * n) tagKeyGen
        (encryptKeyEncaps (fun n => 2 * n) tagEncrypt) tagDecrypt tagDistinguisher) :=
  isPPTOn_kemCCAGames_encryptKeyEncaps (ComputableInPolyTime.const true) (by fun_prop)
    tagKeyGen_ppt tagEncrypt_ppt tagDecrypt_polytime tagDistinguisher_ppt

/-- The option-valued correctness theorem applies to the actual encrypted-key constructor. -/
example (keyLen : ℕ → ℕ) (n : ℕ) (pk sk k ct : List Bool)
    (h : (k, ct) ∈ (ProbComp.eval (encryptKeyEncaps keyLen tagEncrypt n pk)).support) :
    tagDecrypt n sk ct = some k := by
  apply decrypt_encryptKeyEncaps_some tagDecrypt (fun m c _ hc => ?_) h
  simp only [tagEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst c
  simp [tagDecrypt]

/-- Exact challenge words and malformed empty ciphertexts reject, while a distinct tag returns
`some []`, whose encoded reply is nonempty. -/
example (n : ℕ) :
    cca2Phase2Oracle encBits tagDecrypt n [] [false] ((), [false]) () = pure ([], ()) ∧
    cca2Phase2Oracle encBits tagDecrypt n [] [false] ((), []) () = pure ([], ()) ∧
    cca2Phase2Oracle encBits tagDecrypt n [] [false] ((), [true]) () = pure ([true], ()) := by
  simp [cca2Phase2Oracle, tagDecrypt, encSilentOption, encBits_apply]

/-- At zero width the actual correct encrypted-key fixture has identical real and ideal
oracle games for every adversary, including arbitrary adaptive query sequences. -/
theorem eval_zero_width (D : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (kemCCARealGame (fun _ _ => true) tagKeyGen
      (encryptKeyEncaps (fun _ => 0) tagEncrypt) tagDecrypt D n) =
    ProbComp.eval (kemCCAIdealGame (fun _ _ => true) (fun _ => 0) tagKeyGen
      (encryptKeyEncaps (fun _ => 0) tagEncrypt) tagDecrypt D n) := by
  simp [kemCCARealGame, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith,
    encryptKeyEncaps, BitString.sampleList, tagKeyGen, tagEncrypt]

example : Game.Indistinguishable
    (fun D n => ProbComp.eval (kemCCARealGame (fun _ _ => true) tagKeyGen
      (encryptKeyEncaps (fun _ => 0) tagEncrypt) tagDecrypt D n))
    (fun D n => ProbComp.eval (kemCCAIdealGame (fun _ _ => true) (fun _ => 0) tagKeyGen
      (encryptKeyEncaps (fun _ => 0) tagEncrypt) tagDecrypt D n)) (IsOraclePPT encBool) := by
  intro D _
  simpa only [eval_zero_width, Game.advantage_self] using negligible_zero

private theorem eval_tagContinuation (n : ℕ) (k shown : List Bool)
    (hlen : k.length = shown.length) :
    ProbComp.eval (kemCCAContinuation (fun _ _ => true) tagDecrypt tagDistinguisher
      n [] [] shown (false :: k)) =
      PMF.pure (decide (shown = k)) := by
  simp only [kemCCAContinuation, tagDistinguisher, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, List.tail_cons]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure, StateT.run_map]
  simp
    [StateT.run, cca2Phase2Oracle, tagDecrypt, encSilentOption, ← hlen, Bool.beq_eq_decide_eq,
      eq_comm]

/-- The flipped-tag query recovers the real key with certainty. -/
theorem eval_tagReal (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp.eval (kemCCARealGame (fun _ _ => true) tagKeyGen (encryptKeyEncaps keyLen tagEncrypt)
      tagDecrypt tagDistinguisher n) = PMF.pure true := by
  simp only [kemCCARealGame, kemRealGameWith, tagKeyGen, encryptKeyEncaps, tagEncrypt,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.bind_bind, PMF.pure_bind]
  simp [eval_tagContinuation, PMF.bind_const]

private theorem eval_tagIdeal (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp.eval (kemCCAIdealGame (fun _ _ => true) keyLen tagKeyGen
      (encryptKeyEncaps keyLen tagEncrypt) tagDecrypt tagDistinguisher n) =
    ((BitString.uniformList (keyLen n)).bind fun k =>
      (BitString.uniformList (keyLen n)).bind fun shown => PMF.pure (decide (shown = k))) := by
  simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, tagKeyGen,
    encryptKeyEncaps, tagEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun shown hshown => ?_
  exact eval_tagContinuation n k shown
    ((BitString.length_of_mem_support_uniformList hk).trans
      (BitString.length_of_mem_support_uniformList hshown).symm)

/-- In the ideal world the recovered key equals the independently shown key with probability
`2^(-keyLen n)`. -/
theorem eval_tagIdeal_true (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp.eval (kemCCAIdealGame (fun _ _ => true) keyLen tagKeyGen
      (encryptKeyEncaps keyLen tagEncrypt) tagDecrypt tagDistinguisher n) true =
      (2 ^ keyLen n)⁻¹ := by
  rw [eval_tagIdeal, PMF.bind_apply]
  calc
    _ = ∑' k, BitString.uniformList (keyLen n) k * (2 ^ keyLen n)⁻¹ := by
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ (BitString.uniformList (keyLen n)).support
      · rw [uniformList_bind_decide_eq_apply_true
          (BitString.length_of_mem_support_uniformList hk)]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul, zero_mul]
    _ = (2 ^ keyLen n)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact nonzero attack advantage for the correct but malleable encrypted-key fixture. -/
theorem advantage_tag (keyLen : ℕ → ℕ) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (kemCCARealGame (fun _ _ => true) tagKeyGen
        (encryptKeyEncaps keyLen tagEncrypt) tagDecrypt tagDistinguisher n))
      (ProbComp.eval (kemCCAIdealGame (fun _ _ => true) keyLen tagKeyGen
        (encryptKeyEncaps keyLen tagEncrypt) tagDecrypt tagDistinguisher n)) =
      1 - (2 ^ keyLen n)⁻¹ := by
  have hle : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [Game.advantage, Game.succProbability, Game.succProbability, eval_tagReal,
    eval_tagIdeal_true, PMF.pure_apply_self, ENNReal.toNNReal_one, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat, NNReal.nnDist_eq,
    tsub_eq_zero_of_le hle, max_eq_left zero_le]

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (kemCCARealGame (fun _ _ => true) tagKeyGen
        (encryptKeyEncaps (fun _ => 1) tagEncrypt) tagDecrypt tagDistinguisher n))
      (ProbComp.eval (kemCCAIdealGame (fun _ _ => true) (fun _ => 1) tagKeyGen
        (encryptKeyEncaps (fun _ => 1) tagEncrypt) tagDecrypt tagDistinguisher n)) = 1 / 2 := by
  rw [advantage_tag,
    tsub_eq_iff_eq_add_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
  norm_num

/-- The reply-dependent two-query adversary has the same exact attack advantage. Its first
query receives rejection, and its fresh flipped-tag query then obtains the encapsulated key. -/
example (keyLen : ℕ → ℕ) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (kemCCARealGame (fun _ _ => true) tagKeyGen
        (encryptKeyEncaps keyLen tagEncrypt) tagDecrypt adaptiveTagDistinguisher n))
      (ProbComp.eval (kemCCAIdealGame (fun _ _ => true) keyLen tagKeyGen
        (encryptKeyEncaps keyLen tagEncrypt) tagDecrypt adaptiveTagDistinguisher n)) =
      1 - (2 ^ keyLen n)⁻¹ := by
  simpa only [kemCCARealGame, kemCCAIdealGame, kemRealGameWith, kemIdealGameWith,
    ProbComp.eval_bind, eval_adaptiveContinuation] using advantage_tag keyLen n

/- ### Proper KEM ciphertext space regressions (#5686) -/

/-- Efficiently recognizable proper KEM ciphertext space: nonempty words with `false` head bit
(exactly the support of `tagEncrypt`). -/
def properKemSpace (_ : ℕ) (ct : List Bool) : Bool :=
  !ct.isEmpty && !ct.headD true

theorem properKemSpace_polytime :
    ComputableInPolyTime (fun p : ℕ × List Bool => properKemSpace p.1 p.2)
      (encProd encUnary encBits) encBool := by
  unfold properKemSpace
  fun_prop

/-- Underlying decapsulator that accepts `true :: _` (outside `properKemSpace`, returning
`some (true :: sk)`) and returns `some []` (empty key) on the in-space word `[false]`. -/
def outOfSpaceAcceptingDecaps (_ : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if ct.headD false then some (true :: sk)
  else if ct.isEmpty then none
  else some ct.tail

theorem outOfSpaceAcceptingDecaps_polytime :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => outOfSpaceAcceptingDecaps p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  unfold outOfSpaceAcceptingDecaps
  fun_prop

/-- Query `q` once and check whether the bounded reply matches `expected`. -/
def queryExpectDistinguisher (q expected : List Bool) : OracleDistinguisher := fun _ _ => do
  let reply ← List.take (expected.length + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)
  return reply == expected

theorem queryExpectDistinguisher_ppt (q expected : List Bool) :
    IsOraclePPT encBool (queryExpectDistinguisher q expected) := by
  have hquery : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool => List.take (expected.length + 1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const q)
      (ComputableInPolyTime.const (expected.length + 1))
  exact (hquery.map (by fun_prop : ComputableInPolyTime
    (fun reply : List Bool => reply == expected) encBits encBool)).isOraclePPT

/-- Underlying `outOfSpaceAcceptingDecaps` accepts `[true]` outside `properKemSpace` and returns
`some []` on in-space `[false]`. -/
example (n : ℕ) (sk : List Bool) :
    properKemSpace n [true] = false ∧
    outOfSpaceAcceptingDecaps n sk [true] = some (true :: sk) ∧
    properKemSpace n [false] = true ∧
    outOfSpaceAcceptingDecaps n sk [false] = some [] := by
  simp [properKemSpace, outOfSpaceAcceptingDecaps]

/-- Both `hybridDecrypt` and `kemCCAContinuation` reject the out-of-space ciphertext `[true]` even
though `outOfSpaceAcceptingDecaps` would accept it, while an unguarded `kemCCAContinuation` would
expose the raw decapsulation reply. -/
example (n : ℕ) (sk pk k msg : List Bool) :
    hybridDecrypt properKemSpace outOfSpaceAcceptingDecaps (fun _ key ct => some (key ++ ct))
      n sk (encProd encBits encBits ([true], msg)) = none ∧
    ProbComp.eval (kemCCAContinuation properKemSpace outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [true] []) n sk pk k [false, false]) = PMF.pure true ∧
    ProbComp.eval (kemCCAContinuation (fun _ _ => true) outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [true] []) n [] pk k [false, false]) = PMF.pure false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hybridDecrypt_encProd]
    simp [properKemSpace]
  · simp only [kemCCAContinuation, queryExpectDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind,
      StateT.run_pure, StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, properKemSpace]
  · simp only [kemCCAContinuation, queryExpectDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind,
      StateT.run_pure, StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, outOfSpaceAcceptingDecaps, encSilentOption]

/-- On the non-challenge in-space ciphertext `[false]` where `outOfSpaceAcceptingDecaps` returns
`some []`, both `hybridDecrypt` and `kemCCAContinuation` accept and preserve the empty key (`some`
vs `none`, and `[true]` vs `[]`). -/
example (n : ℕ) (sk pk k : List Bool) :
    hybridDecrypt properKemSpace outOfSpaceAcceptingDecaps (fun _ key ct => some (key ++ ct))
      n sk (encProd encBits encBits ([false], [])) = some [] ∧
    ProbComp.eval (kemCCAContinuation properKemSpace outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [false] [true]) n sk pk k [false, false]) = PMF.pure true := by
  refine ⟨?_, ?_⟩
  · rw [hybridDecrypt_encProd]
    simp [properKemSpace, outOfSpaceAcceptingDecaps]
  · simp only [kemCCAContinuation, queryExpectDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind,
      StateT.run_pure, StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, properKemSpace, outOfSpaceAcceptingDecaps, encSilentOption]

/-- Both `kemCCARealGame` and `kemCCAIdealGame` enforce `properKemSpace` on out-of-space `[true]`
and preserve `some []` (`[true]`) on non-challenge in-space `[false]`. -/
example (n : ℕ) :
    ProbComp.eval (kemCCARealGame properKemSpace tagKeyGen
      (encryptKeyEncaps (fun _ => 1) tagEncrypt) outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [true] []) n) = PMF.pure true ∧
    ProbComp.eval (kemCCAIdealGame properKemSpace (fun _ => 1) tagKeyGen
      (encryptKeyEncaps (fun _ => 1) tagEncrypt) outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [true] []) n) = PMF.pure true ∧
    ProbComp.eval (kemCCARealGame properKemSpace tagKeyGen
      (encryptKeyEncaps (fun _ => 1) tagEncrypt) outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [false] [true]) n) = PMF.pure true ∧
    ProbComp.eval (kemCCAIdealGame properKemSpace (fun _ => 1) tagKeyGen
      (encryptKeyEncaps (fun _ => 1) tagEncrypt) outOfSpaceAcceptingDecaps
      (queryExpectDistinguisher [false] [true]) n) = PMF.pure true := by
  have hne : ∀ k ∈ (BitString.uniformList 1).support, ([false] == false :: k) = false := by
    intro k hk
    have hlen := BitString.length_of_mem_support_uniformList hk
    cases k with
    | nil => simp at hlen
    | cons b tl =>
      cases tl with
      | nil => simp
      | cons _ _ => simp at hlen
  have hcontOut (k shown : List Bool) :
      ProbComp.eval (kemCCAContinuation properKemSpace outOfSpaceAcceptingDecaps
        (queryExpectDistinguisher [true] []) n [] [] shown (false :: k)) = PMF.pure true := by
    simp only [kemCCAContinuation, queryExpectDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind,
      StateT.run_pure, StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, properKemSpace]
  have hcontEmpty (k shown : List Bool) (hk : k ∈ (BitString.uniformList 1).support) :
      ProbComp.eval (kemCCAContinuation properKemSpace outOfSpaceAcceptingDecaps
        (queryExpectDistinguisher [false] [true]) n [] [] shown (false :: k)) = PMF.pure true := by
    simp only [kemCCAContinuation, queryExpectDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind,
      StateT.run_pure, StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, hne k hk, properKemSpace, outOfSpaceAcceptingDecaps,
      encSilentOption]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kemCCARealGame, kemRealGameWith, tagKeyGen, encryptKeyEncaps, tagEncrypt,
      BitString.eval_sampleList, hcontOut, PMF.bind_const]
  · simp [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, tagKeyGen, encryptKeyEncaps,
      tagEncrypt, BitString.eval_sampleList, hcontOut, PMF.bind_const]
  · simp only [kemCCARealGame, kemRealGameWith, tagKeyGen, encryptKeyEncaps, tagEncrypt,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind,
      PMF.pure_bind]
    trans (BitString.uniformList 1).bind (fun _ => PMF.pure true)
    · refine PMF.bind_congr_on_support _ _ _ fun k hk => hcontEmpty k k hk
    · exact PMF.bind_const _ _
  · simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, tagKeyGen, encryptKeyEncaps,
      tagEncrypt, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind,
      PMF.pure_bind]
    trans (BitString.uniformList 1).bind (fun _ => PMF.pure true)
    · refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      trans (BitString.uniformList 1).bind (fun _ => PMF.pure true)
      · refine PMF.bind_congr_on_support _ _ _ fun shown _ => hcontEmpty k shown hk
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _

end CslibFrontierTests.Crypto.KEMFromPKECCA

end

section

namespace CslibFrontierTests.Crypto.HybridCompositionCCA

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.HybridDEMCCA
open CslibFrontierTests.Crypto.HybridEncryption (toyKeyGen toyKeyGen_ppt)
open CslibFrontierTests.Crypto.KEMFromPKECCA

/-- Every actual strict-PPT key generator has one native unary seed schedule and total native
postprocessor. Support holds for every seed, not merely for seeds of the selected width. -/
example (E : SymmetricCipher) : ∃ (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool),
    ComputableInPolyTime keyLen encUnary encUnary ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits ∧
    (∀ n seed, F n seed ∈ (ProbComp.eval (E.keyGen n)).support) ∧
    ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n) := by
  obtain ⟨c, d, F, hF, hsupp, hlaw⟩ := E.keyGen_ppt.exists_total_seeded_evaluator
  refine ⟨fun n => c * (n + 1) ^ d, F, by fun_prop, hF, hsupp, ?_⟩
  intro n
  simpa only [encUnary_apply, List.length_replicate] using (hlaw n _ (le_refl _)).symm

/-- The actual framed EtM key consumes 3n independent random bits. -/
def splitKey (n : ℕ) (seed : List Bool) : List Bool :=
  encProd encBits encBits (seed.take n, seed.drop n)

theorem splitKey_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool => splitKey p.1 p.2)
    (encProd encUnary encBits) encBits := by
  unfold splitKey
  fun_prop

theorem splitKey_law {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) (n : ℕ) :
    (BitString.uniformList (3 * n)).map (splitKey n) =
      ProbComp.eval ((prfEncryptThenMAC family hprf.polyTime hprf.length_eq).keyGen n) := by
  change (BitString.uniformList (3 * n)).map (splitKey n) = ProbComp.eval (do
    let ke ← BitString.sampleList n
    let km ← BitString.sampleList (2 * n)
    return encProd encBits encBits (ke, km))
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  change (BitString.uniformList (3 * n)).bind (fun seed => PMF.pure (splitKey n seed)) = _
  rw [show 3 * n = n + 2 * n by omega]
  exact BitString.uniformList_bind_split n (2 * n)
    (fun ke km => PMF.pure (encProd encBits encBits (ke, km)))

theorem splitKey_supported {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) (n : ℕ) (seed : List Bool)
    (hlen : seed.length = 3 * n) :
    splitKey n seed ∈
      (ProbComp.eval
        ((prfEncryptThenMAC family hprf.polyTime hprf.length_eq).keyGen n)).support := by
  rw [← splitKey_law hprf n, PMF.mem_support_map_iff]
  exact ⟨seed, BitString.mem_support_uniformList_iff.mpr hlen, rfl⟩

/-- The sampler law is not a claim that the encoded 4n+1-bit key is uniform. At width zero,
actual keys are `[false]`; the uniform one-bit distribution also supports `[true]`. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    splitKey 0 [] = [false] ∧
      (BitString.uniformList 1) ≠
        ProbComp.eval ((prfEncryptThenMAC family hprf.polyTime hprf.length_eq).keyGen 0) := by
  constructor
  · rfl
  · intro h
    have hs : [true] ∈ (BitString.uniformList 1).support :=
      BitString.mem_support_uniformList_iff.mpr rfl
    rw [h, eval_prfKeyGen_zero hprf] at hs
    simp at hs

/-- Genuine end-to-end positive client: a CCA-secure PKE on `ctSpace` encapsulates 3n random bits,
which produce the existing PRF EtM cipher's actual keys. The conclusion is n-bit INDCCA2On. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    {ctSpace : ℕ → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hsecure : WordINDCCA2 keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none))
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => encrypt p.1 p.2.1 p.2.2))
    (hdecrypt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      decrypt p.1 p.2.1 p.2.2) (encProd encUnary (encProd encBits encBits))
        (encSilentOption encBits))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ m ct, ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support → decrypt n keys.2 ct = some m) :
    let E := prfEncryptThenMAC family hprf.polyTime hprf.length_eq
    INDCCA2On (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (splitKey n kc.1, kc.2)) <$>
        encryptKeyEncaps (fun n => 3 * n) encrypt n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decrypt n sk ct).map (splitKey n)) E.decrypt) := by
  apply hybrid_indcca2On _ (hsecure.indistinguishable_encryptKeyEncaps (by fun_prop))
    hprf.indcca_prfEncryptThenMAC.oneTimeINDCCA hctSpace hkeyGen
    (isPPTOn_encryptKeyEncaps (by fun_prop) hencrypt) hdecrypt splitKey_polyTime (splitKey_law hprf)
  intro n keys hkeys kc hkc
  exact decrypt_encryptKeyEncaps_some decrypt (fun m ct _ hc => hcorrect n keys hkeys m ct hc) hkc

/-- Closed concrete scaling `n`-bit witness (`0` free `Prop` hypotheses) for
`exists_hybridCCA_explicit_reductions` and `advantage_hybridCCA_le_two_mul_oneTime` on
`xorSymmetricCipher`, `toyKeyGen`, `encryptKeyEncaps id plainKeyEncrypt`, `fun _ _ ct => some ct`,
and `leakyKEMBreakAdversary xorSymmetricCipher` (`q₁ = q₂ = 0`). Exercises `hadv` from
`exists_hybridCCA_explicit_reductions` together with `IsOraclePPT` and external query-count bounds
(`0` and `1`), and instantiates `advantage_hybridCCA_le_two_mul_oneTime` directly on explicit
schedules `(fun _ ct => ct.length + 1, id, fun _ ct => ct.length + 1)`. -/
example :
    let ctSpace : ℕ → List Bool → Bool := fun _ _ => true
    let F : ℕ → List Bool → List Bool := fun _ k => k
    let encaps := encryptKeyEncaps id plainKeyEncrypt
    let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ ct => some ct
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => (decaps n sk ct).map (F n)
    let A := leakyKEMBreakAdversary xorSymmetricCipher
    let advBound (B : WordCCA2Adversary) (decBound : ℕ → List Bool → ℕ) (ctBound : ℕ → ℕ)
        (symBound : ℕ → List Bool → ℕ) (n : ℕ) : Prop :=
      Game.advantage
        (ProbComp.eval (cca2GameOn
          (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits toyKeyGen
          (hybridEncrypt encaps' xorSymmetricCipher.encrypt)
          (hybridDecrypt ctSpace decaps' xorSymmetricCipher.decrypt) B false n))
        (ProbComp.eval (cca2GameOn
          (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits toyKeyGen
          (hybridEncrypt encaps' xorSymmetricCipher.encrypt)
          (hybridDecrypt ctSpace decaps' xorSymmetricCipher.decrypt) B true n)) ≤
        2 * Game.advantage
          (ProbComp.eval (kemCCARealGame ctSpace toyKeyGen encaps decaps
            (hybridToKEMCCAHiddenBit xorSymmetricCipher ctSpace F decBound B) n))
          (ProbComp.eval (kemCCAIdealGame ctSpace id toyKeyGen encaps decaps
            (hybridToKEMCCAHiddenBit xorSymmetricCipher ctSpace F decBound B) n)) +
        Game.advantage
          (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame
            (hybridToOneTimeCCAAdversary xorSymmetricCipher ctSpace toyKeyGen encaps' decaps'
              ctBound symBound B) false n))
          (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame
            (hybridToOneTimeCCAAdversary xorSymmetricCipher ctSpace toyKeyGen encaps' decaps'
              ctBound symBound B) true n))
    (∃ (decBound : ℕ → List Bool → ℕ) (ctBound : ℕ → ℕ) (symBound : ℕ → List Bool → ℕ),
      IsOraclePPT encBool (hybridToKEMCCAHiddenBit xorSymmetricCipher ctSpace F decBound A) ∧
      IsOraclePPT encBool (hybridToOneTimeCCAAdversary xorSymmetricCipher ctSpace toyKeyGen
        encaps' decaps' ctBound symBound A) ∧
      (∀ n input,
        (hybridToKEMCCAHiddenBit xorSymmetricCipher ctSpace F decBound A n input).IsQueryBounded
          0) ∧
      (∀ n aux,
        (hybridToOneTimeCCAAdversary xorSymmetricCipher ctSpace toyKeyGen encaps' decaps'
          ctBound symBound A n aux).IsQueryBounded 1) ∧
      ∀ (B : WordCCA2Adversary) (n : ℕ), advBound B decBound ctBound symBound n) ∧
    ∀ n, advBound A (fun _ ct => ct.length + 1) id (fun _ ct => ct.length + 1) n := by
  intro ctSpace F encaps decaps encaps' decaps' A advBound
  have hlaw : ∀ n, (BitString.uniformList (id n)).map (F n) =
      ProbComp.eval (xorSymmetricCipher.keyGen n) := fun n => by
    simp only [F, id_eq, xorSymmetricCipher_keyGen, BitString.eval_sampleList]
    exact PMF.map_id _
  have hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (toyKeyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1 :=
    fun n keys _ kc hkc => decrypt_encryptKeyEncaps_some decaps (sk := keys.2) (fun m c _ hc => by
      simp only [plainKeyEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      simp [decaps, hc]) hkc
  obtain ⟨decBound, ctBound, symBound, -, -, -, -, -, -, hred⟩ :=
    exists_hybridCCA_explicit_reductions xorSymmetricCipher (ctSpace := ctSpace) (keyLen := id)
      (F := F) (decaps := decaps) (by fun_prop) toyKeyGen_ppt
      (isPPTOn_encryptKeyEncaps ComputableInPolyTime.id' isPPTOn_plainKeyEncrypt)
      (by fun_prop) (by fun_prop) hlaw hcorrect
  obtain ⟨hKemPPT, hDemPPT⟩ := (hred A).1 (isPPT_leakyKEMBreakAdversary xorSymmetricCipher)
  have hq := isQueryBounded_leakyKEMBreakAdversary xorSymmetricCipher
  refine ⟨⟨decBound, ctBound, symBound, hKemPPT, hDemPPT,
    fun n input => isQueryBounded_hybridToKEMCCAHiddenBit xorSymmetricCipher ctSpace F decBound
      n input (hq.1 n _) (hq.2 n),
    fun n aux => isQueryBounded_hybridToOneTimeCCAAdversary xorSymmetricCipher ctSpace toyKeyGen
      encaps' decaps' ctBound symBound n aux (fun keys _ => hq.1 n keys.1) (hq.2 n),
    fun B => (hred B).2⟩, fun n => advantage_hybridCCA_le_two_mul_oneTime xorSymmetricCipher
      ctSpace id F toyKeyGen encaps decaps (fun _ ct => ct.length + 1) id
      (fun _ ct => ct.length + 1) A n (hlaw n) (hcorrect n)
      (fun _ _ ct => by simp [decaps, encSilentOption]) (xorSymmetricCipher_ciphertextLengthLE n)
      fun k _ ct => by
        simp only [xorSymmetricCipher_decrypt]
        split_ifs with hlen
        · simp [encSilentOption, BitString.length_listXor, eq_of_beq hlen]
        · simp [encSilentOption]⟩

/-- The tight split map's correctness is checked on actual 3n-bit encapsulations over a proper
KEM ciphertext space `properKemSpace`. No real-key length is silently inferred from asymptotic KEM
security. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (n : ℕ) (pk sk msg ct : List Bool) (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval (hybridEncrypt
      (fun n pk => (fun kc => (splitKey n kc.1, kc.2)) <$>
        encryptKeyEncaps (fun n => 3 * n) tagEncrypt n pk)
      (prfEncryptThenMAC family hprf.polyTime hprf.length_eq).encrypt n pk msg)).support) :
    hybridDecrypt properKemSpace (fun n sk ct => (tagDecrypt n sk ct).map (splitKey n))
      (prfEncryptThenMAC family hprf.polyTime hprf.length_eq).decrypt n sk ct = some msg := by
  apply hybridDecrypt_postprocessed_hybridEncrypt _ (hct := hct) (hmsg := hmsg)
  · intro kc hkc
    simp only [encryptKeyEncaps, tagEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkc
    obtain ⟨k, _, c, rfl, rfl⟩ := hkc
    simp [properKemSpace]
  · intro kc hkc
    apply decrypt_encryptKeyEncaps_some tagDecrypt (fun m c _ hc => ?_) hkc
    simp only [tagEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst c
    simp [tagDecrypt]
  · intro kc hkc
    apply splitKey_supported hprf
    simp only [encryptKeyEncaps, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkc
    obtain ⟨k, hk, c, _, hkc⟩ := hkc
    cases hkc
    exact BitString.length_of_mem_support_uniformList hk

/-- Both adaptive phases exercise the actual KEM reduction at width zero. The prechallenge
query succeeds with an empty message, the exact challenge rejects, and the changed component
is decapsulated through the external KEM oracle. -/
example (bit : Bool) :
    ProbComp.eval (kemCCARealGame (fun _ _ => true) fixedKeyGen fixedEncaps identityDecaps
      (hybridToKEMCCA echoCipher (fun _ _ => true) (fun _ _ => []) (fun _ ct => ct.length + 1)
        phaseAdversary bit) 0) = PMF.pure true := by
  cases bit <;> rfl

example (bit : Bool) :
    ProbComp.eval (kemCCAIdealGame (fun _ _ => true) (fun _ => 0) fixedKeyGen fixedEncaps
      identityDecaps
      (hybridToKEMCCA echoCipher (fun _ _ => true) (fun _ _ => []) (fun _ ct => ct.length + 1)
        phaseAdversary bit) 0) = PMF.pure true := by
  cases bit <;> rfl

/-- Malformed aliases and out-of-space KEM components reject locally before any external call. -/
example : hybridKEMCCAHandler echoCipher (fun _ _ => true)
    (fun _ k => k) (fun _ ct => ct.length + 1) 0 [] [true] ((), [true, true]) = pure [] ∧
  hybridKEMCCAHandler echoCipher properKemSpace
    (fun _ k => k) (fun _ ct => ct.length + 1)
    0 [] [true] ((), encProd encBits encBits ([true], [])) = pure [] ∧
  hybridKEMCCAHandler echoCipher properKemSpace
    (fun _ k => k) (fun _ ct => ct.length + 1)
    0 [] [false] ((), encProd encBits encBits ([true], [])) = pure [] := by
  refine ⟨rfl, rfl, rfl⟩

/-- A returned `none` remains failure even though the underlying echo cipher accepts empty
messages. A returned `some []` is accepted and encoded as `[true]`. -/
example :
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin (fun _ => pure []))
      (hybridKEMCCAHandler echoCipher (fun _ _ => true) (fun _ k => k) (fun _ ct => ct.length + 1)
        0 [] [] ((), encProd encBits encBits ([true], [])))) = pure [] ∧
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin (fun _ => pure [true]))
      (hybridKEMCCAHandler echoCipher (fun _ _ => true) (fun _ k => k) (fun _ ct => ct.length + 1)
        0 [] [] ((), encProd encBits encBits ([true], [])))) = pure [true] := by
  constructor <;> rfl

/-- Isolate the prechallenge reply so the real-hop correctness failure is observable. -/
def preOnlyAdversary : WordCCA2Adversary where
  choose := phaseAdversary.choose
  guess _ saved _ := pure (saved == [true])

example : preOnlyAdversary.IsPPT := by
  constructor
  · exact phaseAdversary_ppt.choose
  · exact (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.1 == [true])
      (encProd encUnary (encProd encBits encBits)) encBool).isOraclePPTOn

/-- The real-hop correctness premise matters: making decapsulation reject the distinguished
component changes a prechallenge reply, while the KEM reduction must answer it locally. -/
example :
    ProbComp.eval (cca2GameOn
      (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits fixedKeyGen
      (hybridEncrypt fixedEncaps echoCipher.encrypt)
      (hybridDecrypt (fun _ _ => true) (fun _ _ _ => none) echoCipher.decrypt)
      preOnlyAdversary false 0) = PMF.pure false ∧
    ProbComp.eval (kemCCARealGame (fun _ _ => true) fixedKeyGen fixedEncaps (fun _ _ _ => none)
      (hybridToKEMCCA echoCipher (fun _ _ => true) (fun _ _ => []) (fun _ ct => ct.length + 1)
        preOnlyAdversary false) 0) = PMF.pure true := by
  constructor <;> rfl

/-- An invalid n-bit challenge contributes false in both worlds. -/
example (bit : Bool) : ProbComp.eval (kemCCARealGame (fun _ _ => true)
    fixedKeyGen fixedEncaps identityDecaps
    (hybridToKEMCCA echoCipher (fun _ _ => true) (fun _ _ => []) (fun _ ct => ct.length + 1)
      phaseAdversary bit) 1) = PMF.pure false := rfl

noncomputable def keyCheckedCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ key ct := if key == [] then some ct else none
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := by
    intro n key hk msg _ ct hc
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk hc
    subst key
    subst ct
    rfl

/-- Every successful forwarded raw key is postprocessed too: mapping the returned nonempty
key to `[]` succeeds, while omitting that map would fail in this key-sensitive cipher. -/
example :
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin (fun _ => pure [true, true]))
      (hybridKEMCCAHandler keyCheckedCipher (fun _ _ => true)
        (fun _ _ => []) (fun _ ct => ct.length + 1)
        0 [] [] ((), encProd encBits encBits ([true], [])))) = pure [true] ∧
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin (fun _ => pure [true, true]))
      (hybridKEMCCAHandler keyCheckedCipher (fun _ _ => true)
        (fun _ k => k) (fun _ ct => ct.length + 1)
        0 [] [] ((), encProd encBits encBits ([true], [])))) = pure [] := by
  constructor <;> rfl

/-- A zero-width KEM whose underlying `decaps` accepts out-of-space words (`[true]`) still has
identical real/ideal experiments on `properKemSpace` for every adaptive adversary (#5686). -/
example : Game.Indistinguishable
    (fun B n => ProbComp.eval (kemCCARealGame properKemSpace tagKeyGen
      (encryptKeyEncaps (fun _ => 0) tagEncrypt) outOfSpaceAcceptingDecaps B n))
    (fun B n => ProbComp.eval (kemCCAIdealGame properKemSpace (fun _ => 0)
      tagKeyGen (encryptKeyEncaps (fun _ => 0) tagEncrypt) outOfSpaceAcceptingDecaps B n))
    (IsOraclePPT encBool) := by
  intro B _
  have h : ∀ n, ProbComp.eval (kemCCARealGame properKemSpace tagKeyGen
      (encryptKeyEncaps (fun _ => 0) tagEncrypt) outOfSpaceAcceptingDecaps B n) =
      ProbComp.eval (kemCCAIdealGame properKemSpace (fun _ => 0) tagKeyGen
        (encryptKeyEncaps (fun _ => 0) tagEncrypt) outOfSpaceAcceptingDecaps B n) := by
    intro n
    simp [kemCCARealGame, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith,
      tagKeyGen, encryptKeyEncaps, tagEncrypt, BitString.sampleList]
  simpa only [h, Game.advantage_self] using negligible_zero

/-- A perfect KEM alone does not secure the hybrid: the echo DEM reveals the message bit. -/
example (n : ℕ) : Game.advantage
    (ProbComp.eval (cca2GameOn
      (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits fixedKeyGen
      (hybridEncrypt fixedEncaps echoCipher.encrypt)
      (hybridDecrypt (fun _ _ => true) identityDecaps echoCipher.decrypt)
      headAdversary false (n + 1)))
    (ProbComp.eval (cca2GameOn
      (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits fixedKeyGen
      (hybridEncrypt fixedEncaps echoCipher.encrypt)
      (hybridDecrypt (fun _ _ => true) identityDecaps echoCipher.decrypt)
      headAdversary true (n + 1))) = 1 := by
  simp [cca2GameOn, fixedKeyGen, fixedEncaps, hybridEncrypt, echoCipher, headAdversary,
    encProd_apply, encBits_apply, dropDelimited, List.replicate_succ,
    Game.advantage, Game.succProbability]

end CslibFrontierTests.Crypto.HybridCompositionCCA

end

section

namespace CslibFrontierTests.Crypto.KEMFromPKEConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Probability.ControlTime
  Turing.MultiTapeTM
open CslibFrontierTests.Crypto.HybridEncryption (toyKeyGen lengthOnlyEncrypt)
open CslibFrontierTests.Crypto.KEMFromPKECCA (tagKeyGen)
open scoped NNReal

private theorem eval_gameOn_lengthOnly (A : WordAdversary) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      toyKeyGen lengthOnlyEncrypt A false n) =
    ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      toyKeyGen lengthOnlyEncrypt A true n) := by
  simp only [gameOn, toyKeyGen, lengthOnlyEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, apply_ite ProbComp.eval]
  congr 1 with keys : 1
  congr 1 with ch : 1
  by_cases hlen : ch.msg₀.length = ch.msg₁.length <;> simp [hlen]

/-- Closed concrete CPA (`< 1` regime `0 < 1`), scalar `UpTo`, and `KEMINDCPA` recovery witness
instantiated on `toyKeyGen` and `lengthOnlyEncrypt` (`0` free parameters). -/
example :
    KEMINDCPA (fun n => 2 * n) toyKeyGen (encryptKeyEncaps (fun n => 2 * n) lengthOnlyEncrypt) ∧
      ∃ (bChoose : ControlProfile) (c d : ℕ),
        StageControlBudget.IsPolynomial (kemFromPKEChooseBudget bChoose (fun n => 2 * n)) ∧
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval
            (kemRealGame toyKeyGen (encryptKeyEncaps (fun n => 2 * n) lengthOnlyEncrypt) D n))
          (fun D n => ProbComp.eval
            (kemIdealGame (fun n => 2 * n) toyKeyGen
              (encryptKeyEncaps (fun n => 2 * n) lengthOnlyEncrypt) D n))
          (fun n b D => WithinDistinguisherControlUpTo
            (fun k => gluePoly c d (stepEnvelope bChoose.profile (2 * k))) n b D)
          (fun _ _ => (0 : ℝ≥0)) := by
  have hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen lengthOnlyEncrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen lengthOnlyEncrypt A true n))
      (WithinStageControl encBits) (fun _ _ => 0) :=
    fun n _ A _ => by dsimp only; rw [eval_gameOn_lengthOnly A n, Game.advantage_self]
  have hPKEup : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen lengthOnlyEncrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen lengthOnlyEncrypt A true n))
      (WithinStageControlUpTo encBits (fun n => 2 * n) (fun _ s => s)) (fun _ _ => 0) :=
    fun n _ A _ => by dsimp only; rw [eval_gameOn_lengthOnly A n, Game.advantage_self]
  have hlen : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by fun_prop
  obtain ⟨bChoose, _, _, c, d, hb, -, -, hup⟩ :=
    kemINDCPA_controlWithinUpTo_encryptKeyEncaps hPKEup hlen
  refine ⟨kemINDCPA_of_controlWithin_encryptKeyEncaps hPKE (fun _ _ _ => negligible_zero) hlen,
    bChoose, c, d,
    polynomiallyBounded_kemFromPKEChooseBudget hb (by fun_prop),
    fun n b D hD => hup n b D hD⟩

/-- Closed `sloppyEncrypt` finite-control IND-CPA composition witness (`< 1` regime `0 < 1`)
with `kemINDCPA_controlWithin_encryptKeyEncaps` on `toyKeyGen` and `lengthOnlyEncrypt` (`0` free
parameters). -/
example :
    ∃ (bChoose : ControlProfile) (c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (kemRealGame toyKeyGen
          (encryptKeyEncaps (fun n => 2 * n) (sloppyEncrypt lengthOnlyEncrypt)) D n))
        (fun D n => ProbComp.eval (kemIdealGame (fun n => 2 * n) toyKeyGen
          (encryptKeyEncaps (fun n => 2 * n) (sloppyEncrypt lengthOnlyEncrypt)) D n))
        WithinDistinguisherControl (fun _ _ => (0 : ℝ≥0)) := by
  have hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen lengthOnlyEncrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen lengthOnlyEncrypt A true n))
      (WithinStageControl encBits) (fun _ _ => 0) :=
    fun n _ A _ => by dsimp only; rw [eval_gameOn_lengthOnly A n, Game.advantage_self]
  have hlen : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by fun_prop
  obtain ⟨_, _, _, _, _, _, hsloppy⟩ := indcpaControlWithin_sloppyEncrypt
  have hSloppyPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen
          (sloppyEncrypt lengthOnlyEncrypt) A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) toyKeyGen
          (sloppyEncrypt lengthOnlyEncrypt) A true n))
      (WithinStageControl encBits) (fun _ _ => 0) :=
    hsloppy (Msg := List Bool) (encMsg := encBits)
      (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      (keyGen := toyKeyGen) (encrypt := lengthOnlyEncrypt) (ε := fun _ _ => 0) hPKE
  obtain ⟨bC', _, _, c', d', hb', hc', hd', hkemSloppy⟩ :=
    kemINDCPA_controlWithin_encryptKeyEncaps hSloppyPKE hlen
  refine ⟨bC', c', d', hb', hc', hd', fun n B D hD => hkemSloppy n B D hD⟩

/-- Closed concrete `0`-query CPA and runtime-unbounded all-`q` (`q = 3`) CCA2 sharpness breaks
at `n = 1` (`1 - 2⁻¹ = 1 / 2 > 1 / 4`, with `B` bound into `ε`) contrasted against the
unconditional ceiling and `keyLen = 0` identity (`0` free parameters). -/
example :
    IsPPTOn (encKeyedInput encBits) encBits (fun p => plainKeyEncrypt p.1 p.2.1 p.2.2) ∧
    IsOraclePPT encBool keyMatchOracleDistinguisher ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => ProbComp.eval
          (kemRealGame tagKeyGen (encryptKeyEncaps id plainKeyEncrypt) D n))
        (fun D n => ProbComp.eval
          (kemIdealGame id tagKeyGen (encryptKeyEncaps id plainKeyEncrypt) D n))
        WithinDistinguisherControl
        (fun _ B' => if B'.states ≤ B.states then 1 / 4 else 1)) ∧
    ¬ Game.IndistinguishableWithin
      (fun D n => ProbComp.eval
        (kemCCARealGame (fun _ _ => true) tagKeyGen (encryptKeyEncaps id plainKeyEncrypt)
          (fun _ _ c => some c) D n))
      (fun D n => ProbComp.eval
        (kemCCAIdealGame (fun _ _ => true) id tagKeyGen (encryptKeyEncaps id plainKeyEncrypt)
          (fun _ _ c => some c) D n))
      Game.WithinAllQueries (fun _ _ => 1 / 4) ∧
    Game.advantage
      (ProbComp.eval (kemRealGame tagKeyGen
        (encryptKeyEncaps id plainKeyEncrypt) keyMatchDistinguisher 1))
      (ProbComp.eval (kemIdealGame id tagKeyGen
        (encryptKeyEncaps id plainKeyEncrypt) keyMatchDistinguisher 1)) =
      1 - (2 ^ 1 : ℝ≥0)⁻¹ ∧
    Game.advantage
      (ProbComp.eval (kemRealGame tagKeyGen
        (encryptKeyEncaps id (fun _ _ m => pure m)) keyMatchDistinguisher 1))
      (ProbComp.eval (kemIdealGame id tagKeyGen
        (encryptKeyEncaps id (fun _ _ m => pure m)) keyMatchDistinguisher 1)) ≤
      1 - (2 ^ 1 : ℝ≥0)⁻¹ ∧
    ProbComp.eval (kemRealGame tagKeyGen
      (encryptKeyEncaps (fun _ => 0) plainKeyEncrypt) keyMatchDistinguisher 5) =
      ProbComp.eval (kemIdealGame (fun _ => 0) tagKeyGen
        (encryptKeyEncaps (fun _ => 0) plainKeyEncrypt) keyMatchDistinguisher 5) := by
  obtain ⟨B, hB, hnot⟩ := not_kemCPA_controlWithin_plainKeyEncrypt id tagKeyGen
  have hlt : (1 / 4 : ℝ≥0) < 1 - (2 ^ 1 : ℝ≥0)⁻¹ :=
    NNReal.coe_lt_coe.mp (by rw [NNReal.coe_sub (by norm_num)]; norm_num)
  exact ⟨isPPTOn_plainKeyEncrypt, isOraclePPT_keyMatchOracleDistinguisher,
    ⟨B, hB, hnot (ε := fun _ B' => if B'.states ≤ B.states then 1 / 4 else 1) (n := 1) (by
      simpa only [le_refl, ↓reduceIte, id_eq] using hlt)⟩,
    not_kemCCA_withinAllQueries_plainKeyEncrypt (fun _ _ => true) id tagKeyGen
      (fun _ _ c => some c) (q := 3) (by simpa only [id_eq] using hlt),
    advantage_kemRealGame_plainKeyEncrypt_eq id tagKeyGen 1,
    advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le id tagKeyGen
      (fun _ _ m => pure m) _ 1,
    eval_kemRealGameWith_eq_kemIdealGameWith_of_keyLen_zero rfl tagKeyGen plainKeyEncrypt _⟩

/-- Closed `1`-query CCA2 query-count/PPT transfer, asymptotic `sloppyEncrypt` break over the
restricted `C_a × {0, 1}` ciphertext space `ct.length == n + 1`, and `properSloppySpace`
`0`-advantage contrast (`0` free parameters). -/
example :
    (kemToCCAAdversary id sloppyFlipDistinguisher).IsQueryBounded (fun _ => 0) (fun _ => 1) ∧
    (kemToCCAAdversary id sloppyFlipDistinguisher).IsPPT encBits ∧
    ¬ Game.Indistinguishable
      (fun D n => ProbComp.eval (kemCCARealGame (fun n ct => ct.length == n + 1) tagKeyGen
        (encryptKeyEncaps id (sloppyEncrypt (fun _ _ m => pure m)))
        (sloppyDecrypt (fun _ _ c => some c)) D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame (fun n ct => ct.length == n + 1) id tagKeyGen
        (encryptKeyEncaps id (sloppyEncrypt (fun _ _ m => pure m)))
        (sloppyDecrypt (fun _ _ c => some c)) D n))
      (IsOraclePPT encBool) ∧
    Game.advantage
      (ProbComp.eval (kemCCARealGame (fun n ct => ct.length == n + 1) tagKeyGen
        (encryptKeyEncaps id (sloppyEncrypt (fun _ _ m => pure m)))
        (sloppyDecrypt (fun _ _ c => some c)) sloppyFlipDistinguisher 1))
      (ProbComp.eval (kemCCAIdealGame (fun n ct => ct.length == n + 1) id tagKeyGen
        (encryptKeyEncaps id (sloppyEncrypt (fun _ _ m => pure m)))
        (sloppyDecrypt (fun _ _ c => some c)) sloppyFlipDistinguisher 1)) =
      1 - (2 ^ 1 : ℝ≥0)⁻¹ ∧
    Game.advantage
      (ProbComp.eval (kemCCARealGame properSloppySpace tagKeyGen
        (encryptKeyEncaps id (sloppyEncrypt (fun _ _ m => pure m)))
        (sloppyDecrypt (fun _ _ c => some c)) sloppyFlipDistinguisher 1))
      (ProbComp.eval (kemCCAIdealGame properSloppySpace id tagKeyGen
        (encryptKeyEncaps id (sloppyEncrypt (fun _ _ m => pure m)))
        (sloppyDecrypt (fun _ _ c => some c)) sloppyFlipDistinguisher 1)) = 0 :=
  ⟨isQueryBounded_kemToCCAAdversary id
      (fun k => withinAllQueries_sloppyFlipDistinguisher k 1 le_rfl),
    isPPT_kemToCCAAdversary ComputableInPolyTime.id' isOraclePPT_sloppyFlipDistinguisher,
    not_kemCCA_of_sloppyEncrypt id
      ((Filter.eventually_ge_atTop 1).frequently.mono fun n hn =>
        ⟨hn,
         fun _ _ m c hm hc => by
           simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
           simp [hc, hm],
         fun _ _ m c _ hc => by simp_all [ProbComp.eval_pure]⟩),
    advantage_kemCCARealGame_sloppyEncrypt_eq id
      (fun _ _ m c hm hc => by
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
        simp [hc, hm])
      (fun _ _ m c _ hc => by simp_all [ProbComp.eval_pure]),
    advantage_kemCCARealGame_properSloppySpace_sloppyFlip_zero id tagKeyGen
      (fun _ _ m => pure m) (fun _ _ c => some c) 1⟩

end CslibFrontierTests.Crypto.KEMFromPKEConcrete

end
