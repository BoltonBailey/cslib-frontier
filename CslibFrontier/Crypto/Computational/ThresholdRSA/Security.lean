/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ThresholdRSA.Security.ShareSim
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Security.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.Threshold.Coalition
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Static-corruption core EUF-CMA step for Shoup's `2Δ`-scaled threshold RSA

Re-exports `Security.ShareSim` (safe-prime keys, Shoup Lagrange simulator, Shamir bijection, root
extraction) and `Security.Reduction` (ROM EUF-CMA game, strict-PPT reduction, hybrid bound), and
proves asymptotic EUF-CMA security under `RSAUnitOneWay` / `RSAOneWay` plus a `1`-query trapdoor
forgery witness.

## Scope and remaining gaps vs. `[Shoup2000Threshold]` Theorem 1 (tracked under `#5293`)

This is a **static-corruption, unverified-share, per-message-freshness core EUF-CMA step** (no
`CslibFrontierResults/` registration is claimed; full Theorem 1 remains open under `#5293`):
* **Omitted robustness / verification layer (`#5293`):** no verification keys `v, VK_i` or
  Chaum–Pedersen NIZK proofs `(c, z)`.
* **Per-message freshness (`#5293`):** `realThresholdOracle` marks `msg` signed on any single
  uncorrupted server query (`!signed.contains out.1`).
* **Stateless `corrupt → forge`, fixed `(parties, threshold)`, unit ROM (`#5293`):** no auxiliary
  state passed from `corrupt` to `forge`, constant `(parties, threshold)`, and `(ZMod N)ˣ` ROM.

## References

* [V. Shoup, *Practical Threshold Signatures*, EUROCRYPT 2000, §4.1–4.2][Shoup2000Threshold].
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA
open Cslib.Crypto.Protocols.Threshold
open scoped BigOperators ENNReal NNReal

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA security step for the
core Shoup `2Δ`-scaled threshold RSA scheme under `RSAUnitOneWay` whenever `gen` eventually emits
safe-prime RSA moduli with primes `≥ 2 ^ n` and polynomially bounded public-key bit lengths
(a step toward `[Shoup2000Threshold]`, Theorem 1; omitted verification keys, Chaum–Pedersen NIZK
proofs, threshold-quota freshness, stateful `corrupt → forge`, and `n`-dependent
`(parties, threshold)` remain open under `#5293`). -/
theorem RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma {gen : RSAGen}
    {parties threshold : ℕ} (hunit : RSAUnitOneWay gen)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold := by
  intro A hA
  rcases hkey with ⟨cK, dK, hk⟩
  rcases IsOraclePPT.query_bounds hA.2 with ⟨qC, qD, hq⟩
  let R := staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A
  have hR_neg : Negligible fun n => Game.succProbability (rsaUnitInversionGame gen R n) :=
    hunit R (isPPT_staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD hA)
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) ≤
        let qMax := qC * (n +
          threshForgeInputBound parties threshold (cK * (n + 1) ^ dK) + 2) ^ qD + 1
        (2 * (qMax + 1) : ℝ≥0) * Game.succProbability (rsaUnitInversionGame gen R n) +
          ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
    filter_upwards [hw, hk] with n hwn hkn
    exact succProbability_staticUnverifiedThreshRSAEufCmaGame_le gen parties threshold qC qD A n
      (cK * (n + 1) ^ dK) hwn hkn fun input => (hq n input).1
  dsimp only [threshForgeInputBound] at hle
  negligible eventually hle

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA security step for the
core Shoup `2Δ`-scaled threshold RSA scheme under the standard `RSAOneWay` assumption (a step
toward `[Shoup2000Threshold]`, Theorem 1; remaining gaps tracked under `#5293`). -/
theorem RSAOneWay.staticUnverifiedThreshRSA_eufCma {gen : RSAGen}
    {parties threshold : ℕ} (hrsa : RSAOneWay gen)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold :=
  RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma hrsa.rsaUnitOneWay hw hkey

/-! ### Explicit `1`-query trapdoor forgery witness and concrete checks (`N = 253`) -/

/-- Explicit `1`-ROM-query trapdoor-exponent `ThresholdForger`: corrupts no party, queries the
random oracle on `[]` to read up to `digestBits` bits of the `(ZMod N)ˣ` challenge, and forges
`powMod N (Decoder.nat.decode bits) dPriv` on `[]`. -/
@[expose] noncomputable def rsaTrapdoorForger (N dPriv digestBits : ℕ) : ThresholdForger where
  corrupt _ _ := pure ⟨[]⟩
  forge _ _ := do
    let bits ← List.take digestBits <$> ProbOracleComp.query (true, ([] : List Bool))
    return ([], ⟨powMod N (Decoder.nat.decode bits) dPriv⟩)

section
attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod
  encThresholdRSASig_mk_polyTime

/-- For all `(N, dPriv, digestBits)`, `rsaTrapdoorForger N dPriv digestBits` is uniformly strict
PPT. -/
theorem isPPT_rsaTrapdoorForger (N dPriv digestBits : ℕ) :
    (rsaTrapdoorForger N dPriv digestBits).IsPPT :=
  ⟨by realize_ppt [rsaTrapdoorForger], by realize_ppt [rsaTrapdoorForger]⟩

end

private theorem eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor
    (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
      (rsaTrapdoorForger desc.modulus desc.d digestBits) n = PMF.pure true := by
  simp only [staticUnverifiedThreshRSAEufCmaGame, rsaTrapdoorForger, pmf_norm, List.nodup_nil,
    List.all_nil, List.length_nil]
  rw [ite_eq_right (by simpa using hth.ne'), dite_eq_right hm0]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun coeffs _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [runWith_norm, realThresholdOracle_true, realHashLookup_nil, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d _ => ?_).trans
    (PMF.bind_const _ _)
  rw [List.take_of_length_le (length_encNat_le_of_lt_two_pow ((ZMod.val_lt _).trans hbits)),
    Decoder.nat.decode_enc]
  simp only [realHashLookup, List.find?_cons, beq_self_eq_true, List.contains_nil,
    Bool.not_false, Bool.and_true, pmf_norm]
  have hpow_unit : powMod desc.modulus (d : ZMod desc.modulus).val desc.d =
      ((d ^ desc.d : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [powMod_of_ne_zero desc.modulus_pos.ne', ← ZMod.val_natCast, Nat.cast_pow,
      ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  refine congrArg PMF.pure ((thresholdVerifyWord_eq_true_iff _ _ _).mpr ?_)
  rw [hpow_unit]
  refine ⟨desc.modulus_gt_one, desc.e_pos, ZMod.val_lt _, ZMod.val_lt _,
    ZMod.val_coe_unit_coprime _, ?_⟩
  rw [← hpow_unit, powMod_of_ne_zero desc.modulus_pos.ne', rsaEval, ← Nat.pow_mod, ← pow_mul,
    mul_comm desc.d desc.e]
  exact Eq.trans (rsa_pow_mul_modEq desc (d : ZMod desc.modulus).val)
    (Nat.mod_eq_of_lt (ZMod.val_lt _))

/-- **Concrete `1`-query trapdoor forgery lower bound:** whenever `gen n` puts mass on a key
`desc` with `safePrimeM desc ≠ 0`, `0 < threshold`, and `desc.modulus < 2 ^ digestBits`,
`rsaTrapdoorForger desc.modulus desc.d digestBits` succeeds in
`staticUnverifiedThreshRSAEufCmaGame` with probability at least `(gen n desc).toNNReal`. -/
theorem succProbability_rsaTrapdoorForger_ge
    (gen : RSAGen) (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    (gen n desc).toNNReal ≤
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold
        (rsaTrapdoorForger desc.modulus desc.d digestBits) n) := by
  let G (d0 : RSADesc) : Game := staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure d0)
    parties threshold (rsaTrapdoorForger desc.modulus desc.d digestBits) n
  have h1 : G desc true = 1 := by
    simp [G, eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor parties threshold
      digestBits n desc hth hm0 hbits]
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  calc gen n desc = gen n desc * G desc true := by rw [h1, mul_one]
    _ ≤ ∑' d0, gen n d0 * G d0 true := le_tsum (fun d0 => gen n d0 * G d0 true) desc
    _ = _ := (tsum_congr fun d0 => by simp [G, staticUnverifiedThreshRSAEufCmaGame]).symm

/-- **Asymptotic `StaticUnverifiedThreshRSAEUFCMA` refutation:** if `gen` puts non-negligible mass
on a fixed key `desc` with `0 < threshold` and `safePrimeM desc ≠ 0` (in particular any
constant-key generator `fun _ => PMF.pure desc`), `StaticUnverifiedThreshRSAEUFCMA gen parties
threshold` fails. -/
theorem not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key (gen : RSAGen)
    (parties threshold : ℕ) (desc : RSADesc) (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0)
    (hnonneg : ¬ Negligible fun n => (gen n desc).toNNReal) :
    ¬ StaticUnverifiedThreshRSAEUFCMA gen parties threshold := fun hsec =>
  hnonneg (negligible_of_le (hsec _ (isPPT_rsaTrapdoorForger desc.modulus desc.d desc.modulus.size))
    fun n => succProbability_rsaTrapdoorForger_ge gen parties threshold
      desc.modulus.size n desc hth hm0 (Nat.lt_size_self _))

private def desc253 : RSADesc :=
  ⟨11, 23, 7, 63, by decide, by decide, by decide, by decide, by decide⟩

private def pk253 : ThresholdRSAPublicKey := ⟨desc253.publicKey, 3, 2⟩

-- Executable round-trip, simulator congruence, and negative boundaries on `(ZMod 253)ˣ`.
private example :
    let x : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let xVal : ℕ := (x : ZMod 253).val
    let x7 : ℕ := ((x ^ 7 : (ZMod 253)ˣ) : ZMod 253).val
    let p (i : ℕ) (s : ℤ) := thresholdPartialSignWord pk253 ⟨i, s⟩ xVal
    let sig? := (thresholdCombineWord pk253 ⟨[0, 2]⟩ [p 0 80, p 1 97, p 2 114]).map fun w =>
      thresholdExtractSigWord pk253 w xVal
    let sigBad? := (thresholdCombineWord pk253 ⟨[0, 2]⟩
      [p 0 80, ⟨2, (p 2 114).value + 1⟩]).map fun w => thresholdExtractSigWord pk253 w xVal
    let pkBadE : ThresholdRSAPublicKey := ⟨⟨253, 3⟩, 3, 2⟩
    let sigBadE := thresholdExtractSigWord pkBadE (powMod 253 xVal 144) xVal
    let sim := thresholdSimPartialWord pk253 [⟨0, 25⟩] x7 xVal 1
    let real := thresholdPartialSignWord pk253 ⟨1, 42⟩ x7
    safePrimeM desc253 = 55 ∧
      sig?.map (thresholdVerifyWord pk253 xVal) = some true ∧
      sig?.map ThresholdRSASig.value = some ((x ^ 63 : (ZMod 253)ˣ) : ZMod 253).val ∧
      sigBad?.map (thresholdVerifyWord pk253 xVal) = some false ∧
      thresholdVerifyWord pkBadE xVal sigBadE = false ∧
      thresholdCombineWord pk253 ⟨[]⟩ [] = none ∧
      thresholdCombineWord pk253 ⟨[0, 2]⟩ [p 0 80] = none ∧
      thresholdCombineWord pk253 ⟨[0, 0]⟩ [p 0 80] = none ∧
      sim.index = real.index ∧ sim.value = real.value ∧
      extendCorruptList 3 1 [] = [0] ∧ extendCorruptList 3 1 [0] = [0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- Negative parameter boundaries on `SafePrimeRSAWitness`.
private example :
    IsEmpty (SafePrimeRSAWitness 3 0 desc253) ∧
      IsEmpty (SafePrimeRSAWitness 3 4 desc253) ∧
      IsEmpty (SafePrimeRSAWitness 5 2 desc253) :=
  ⟨⟨fun w => Nat.not_lt_zero _ w.hthreshold_pos⟩,
    ⟨fun w => Nat.not_le.mpr (by decide : 3 < 4) w.hthreshold_le⟩,
    ⟨fun w => by
      have hp : 11 = 2 * w.p' + 1 := w.hp_eq
      have hlt := w.hparties_lt_p'
      omega⟩⟩

-- Non-vacuity: fixed-key `desc253` violates `StaticUnverifiedThreshRSAEUFCMA` despite
-- `SafePrimeRSAWitness`.
private example : ¬ StaticUnverifiedThreshRSAEUFCMA (fun _ => PMF.pure desc253) 3 2 :=
  not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key
    (fun _ => PMF.pure desc253) 3 2 desc253 (by decide) (by decide) fun hneg =>
    not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (by simpa using hneg)

end Cslib.Crypto.ThresholdRSA
