/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Lindell '17 Two-Party ECDSA: Word-Level Signing and Semi-Honest Corrupt-Party-1 Simulation

Word-level two-party signing execution, exact pointwise correctness, and semi-honest
Corrupt-Party-1 statistical simulation bridging `Paillier.encrypt`'s dyadic unit sampler,
extending `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA` toward Yehuda Lindell's
two-party ECDSA protocol ([Lindell2017ECDSA]; [Lindell2021ECDSA]; tracked in #13744).

## Main components

1. **Validated word-level signing and exact correctness**:
   `Option`-returning `lindellWordMtilde`, `lindellWordVtilde`, `lindellWordScaleAddC3`,
   `lindellWordParty2Msg`, `lindellWordParty1Finish`, and `ecdsaWordSign` enforce canonical
   `encNat` / `encProd encNat encNat` framing and Paillier unit-group membership via
   `Paillier.validCiphertext`, `Paillier.addCiphertexts`, and `Paillier.decrypt`, canonical
   nonzero unit shares and nonces in `[1, q - 1]`, nonzero `r ∈ [1, q - 1]`, `0 < B_ρ`, `0 < ṽ`,
   and nonzero signature coordinate `s ≠ 0`. Under `B_ρ * q + q ^ 2 ≤ N`, `lindellWordParty2Msg`
   and `lindellWordParty1Finish` satisfy exact pointwise ECDSA `s`-coordinate recovery and abort
   alignment on the full encryption support
   (`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`), alongside the polynomial-time
   single-party signing baseline `ecdsaWordSign` (`computableInPolyTime_ecdsaWordSign`). Separate
   `IsPPTOn` / `ComputableInPolyTime` certificates for `lindellWordParty2Msg`,
   `lindellWordParty1Finish`, and `lindellWordParty1RealView` are not proved in this file.
2. **Word-level semi-honest Corrupt-Party-1 statistical simulation**:
   Over a polynomial-time parameter schedule `LindellWordSchedule F`, sampling nonzero exponents
   via `PrimeOrderGroupFamily.sampleNonzeroExp` and bridging `Paillier.encrypt` via
   `Paillier.closeTo_encrypt_paillierEncrypt` transfers `lindell_party1_c3_stat_sim_le` to
   `CloseTo` bounds `q / B_ρ + 12 / 2 ^ n` on `c₃` (`closeTo_lindellWordParty2Msg_simC3`) and
   `q / B_ρ + 16 / 2 ^ n` on the full Corrupt-Party-1 word view
   (`closeTo_lindellWordParty1RealView_simView`), with an explicit uniform strict PPT simulator
   view (`isPPTOn_lindellWordParty1SimView`) and `StatisticallyIndistinguishable` ensembles
   (`lindell_party1_word_stat_indistinguishable`) whenever `q / B_ρ` is negligible.

## Scope and remaining gaps (tracked in #13744)

This module is a **single-session word-level signing and semi-honest Corrupt-Party-1 step**, not
full malicious Lindell '17 security (no `CslibFrontierResults/` registration is claimed here):

* **Semi-honest Corrupt Party 1**: `lindellWordParty1RealEnsemble`, `lindellWordParty1SimEnsemble`,
  and `closeTo_lindellWordParty1RealView_simView` assume Party 1's Paillier key pair
  `(pk, sk) ← Paillier.keyGen gen n` and key ciphertext `cKey ← Paillier.encrypt n pk (x₁ % q)`
  are honestly generated (supported in `Paillier.encrypt`), matching
  `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA`.
* **Direct `nonceWord` output in simulation**: `lindellWordParty1SimView` emits
  `nonceWord = F.smul (d, k, gWord)` directly from the sampled ECDSA session `(x, k)` rather than
  recovering `R` from `(sigR, sigS)` (matching `ecdsaRecoverNoncePoint` on `sigS ≠ none`, while
  carrying strictly more information on abort events, mirroring `LindellECDSA.lean`).
* Group parameters, `rxWord`, blinding bound `B_ρ`, message scalar `m'`, and fixed corrupt shares
  are specified by a deterministic polynomial-time schedule `LindellWordSchedule F`.
* Semi-honest Corrupt-Party-2 `c_key` ciphertext hybridization and Paillier IND-CPA / `DCR`
  reductions, interactive multi-round commitments/coin-tossing, Schnorr PoK rewinding extraction,
  and Paillier range/well-formedness ZK proofs blocking `lindellMaliciousC3` are tracked in
  #13744. Bibliographic metadata for [Lindell2017ECDSA] and [Lindell2021ECDSA] is Crossref-checked
  only, so internal theorem/section locators are omitted.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.lindellWordMtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordVtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordScaleAddC3`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty2Msg`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign`: validated `Option`-returning word-level 2P
  ECDSA signing primitives.
* `Cslib.Crypto.Protocols.Threshold.LindellWordSchedule`: polynomial-time parameter schedule over a
  `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.Threshold.LindellParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.encLindellParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimC3`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RealView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RealEnsemble`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimEnsemble`: word-level semi-honest
  Corrupt-Party-1 real and simulated views and ensembles.

## Main results

* `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_ecdsaWordSign`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign_eq`: polynomial-time certificate and field-level
  equivalence for single-party `ecdsaWordSign`.
* `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish_mem_support_lindellWordParty2Msg`:
  exact pointwise word-level signing correctness on the full `Paillier.encrypt` support.
* `Cslib.Crypto.Protocols.Threshold.isPPTOn_lindellWordParty1SimView`: uniform strict PPT
  certificate for the Corrupt-Party-1 simulator view `lindellWordParty1SimView`.
* `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty2Msg_simC3`,
  `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty1RealView_simView`,
  `Cslib.Crypto.Protocols.Threshold.lindell_party1_word_stat_indistinguishable`: word-level
  semi-honest Corrupt-Party-1 statistical closeness bridges and `StatisticallyIndistinguishable`
  ensembles (yielding computational indistinguishability via
  `StatisticallyIndistinguishable.computationallyIndistinguishable`).

## References

* [Y. Lindell, *Fast Secure Two-Party ECDSA Signing* (CRYPTO 2017)][Lindell2017ECDSA];
  journal version [*Journal of Cryptology* 34(4) (2021)][Lindell2021ECDSA].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM BalancedModulus
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Word-Level Lindell '17 Signing Primitives and Exact Correctness -/

section WordSigning

/-- Word-level lifted message term `m̃ = k₂⁻¹ * m' mod q`, returning `none` when `k₂` is outside
`[1, q - 1]` or not coprime to `q`. -/
@[expose] def lindellWordMtilde (q k₂ m' : ℕ) : Option ℕ :=
  if 0 < k₂ ∧ k₂ < q ∧ k₂.Coprime q then
    some (PrimeOrderGroupFamily.invModNat q k₂ * (m' % q) % q)
  else
    none

/-- Word-level lifted key-share multiplier `ṽ = k₂⁻¹ * r * x₂ mod q`, returning `none` when `k₂`
or `x₂` is outside `[1, q - 1]` or not coprime to `q`, `r` is outside `[1, q - 1]`, or the
resulting multiplier is `0`. -/
@[expose] def lindellWordVtilde (q k₂ x₂ r : ℕ) : Option ℕ :=
  if 0 < k₂ ∧ k₂ < q ∧ k₂.Coprime q ∧ 0 < x₂ ∧ x₂ < q ∧ x₂.Coprime q ∧ 0 < r ∧ r < q then
    let v := PrimeOrderGroupFamily.invModNat q k₂ * r % q * x₂ % q
    if v ≠ 0 then some v else none
  else
    none

/-- Word-level homomorphic scaling and addition `ctShift * cKey ^ ṽ mod N ^ 2`: validates
canonical `encNat` framing on `pk`, canonical Paillier unit ciphertexts `cKey` and `ctShift` via
`Paillier.validCiphertext` (which enforces `1 < N`), and `0 < vTilde`, then combines via
`Paillier.addCiphertexts` (returning `none` on invalid inputs). -/
@[expose] def lindellWordScaleAddC3 (pk cKey ctShift : List Bool) (vTilde : ℕ) :
    Option (List Bool) :=
  let N := ofBits pk
  if (encNat N == pk) && Paillier.validCiphertext N cKey &&
      Paillier.validCiphertext N ctShift && decide (0 < vTilde) then
    some (Paillier.addCiphertexts pk ctShift (encNat (powMod (N ^ 2) (ofBits cKey) vTilde)))
  else
    none

/-- Word-level computation of Party 2's Paillier-encrypted signing message `c₃`: validates
canonical `pk` and unit ciphertext `cKey` (`Paillier.validCiphertext`, enforcing `1 < N`),
`0 < B_ρ`, and canonical nonzero `(x₂, k₂, r)` via `lindellWordMtilde` and `lindellWordVtilde`
(returning `pure none` on any invalid input), then samples blinding
`ρ ← sampleModNat (n + |B_ρ|) B_ρ`, encrypts `ρ * q + m̃` with `Paillier.encrypt`, and combines
homomorphically via `lindellWordScaleAddC3`. -/
@[expose] noncomputable def lindellWordParty2Msg (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ r m' : ℕ) : ProbComp (Option (List Bool)) :=
  let N := ofBits pk
  match lindellWordMtilde q k₂ m', lindellWordVtilde q k₂ x₂ r with
  | some mTilde, some vTilde =>
    if (encNat N == pk) && Paillier.validCiphertext N cKey && decide (0 < B_ρ) then do
      let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
      let ctShift ← Paillier.encrypt n pk (ρ * q + mTilde)
      return lindellWordScaleAddC3 pk cKey ctShift vTilde
    else
      return none
  | _, _ => return none

/-- Word-level Party 1 signing finalization: validates canonical unit nonce share
`k₁ ∈ [1, q - 1]` coprime to `q`, decrypts `c₃` with `Paillier.decrypt` (enforcing canonical `sk`
and unit `c₃` framing with `1 < N` and `N.Coprime t`), reduces modulo `q`, multiplies by
`k₁⁻¹ mod q`, and returns `some s` iff `s ≠ 0` (`none` otherwise). -/
@[expose] def lindellWordParty1Finish (sk : List Bool) (q k₁ : ℕ) (c₃ : List Bool) : Option ℕ :=
  if 0 < k₁ ∧ k₁ < q ∧ k₁.Coprime q then
    (Paillier.decrypt sk c₃).bind fun mWord =>
      let s := PrimeOrderGroupFamily.invModNat q k₁ * (ofBits mWord % q) % q
      if s ≠ 0 then some s else none
  else
    none

/-- Word-level ECDSA signature `some (r, k⁻¹ * (m' + r * x) mod q)`: validates canonical unit key
`x ∈ [1, q - 1]` (`x.Coprime q`), canonical unit nonce `k ∈ [1, q - 1]` (`k.Coprime q`), canonical
nonzero `r ∈ [1, q - 1]`, and nonzero signature coordinate `s ≠ 0`, returning `none` otherwise. -/
@[expose] def ecdsaWordSign (q x k r m' : ℕ) : Option (ℕ × ℕ) :=
  if 0 < x ∧ x < q ∧ x.Coprime q ∧ 0 < k ∧ k < q ∧ k.Coprime q ∧ 0 < r ∧ r < q then
    let s := PrimeOrderGroupFamily.invModNat q k * ((m' + r * x) % q) % q
    if s ≠ 0 then some (r, s) else none
  else
    none

attribute [local fun_prop] ComputableInPolyTime.binary_gcd'

/-- `ecdsaWordSign` is computable in polynomial time over any `PrimeOrderGroupFamily`. -/
@[fun_prop]
theorem computableInPolyTime_ecdsaWordSign {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x k r m' : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hm : ComputableInPolyTime m' enc encNat) :
    ComputableInPolyTime (fun a => ecdsaWordSign (F.order (d a)) (x a) (k a) (r a) (m' a))
      enc (encOption (encProd encNat encNat)) := by
  have _ := F.computableInPolyTime_order_comp hd
  have _ := PrimeOrderGroupFamily.computableInPolyTime_invModNat F hd hk
  realize_ppt [ecdsaWordSign, Nat.Coprime]

/-- Casting `invModNat q u.val` into `ZMod q` equals `u⁻¹` for any unit `u : (ZMod q)ˣ`. -/
private theorem invModNat_unit_cast {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    ((PrimeOrderGroupFamily.invModNat q (u : ZMod q).val : ℕ) : ZMod q) = (u : ZMod q)⁻¹ := by
  rw [PrimeOrderGroupFamily.invModNat_unit_val Fact.out, ZMod.natCast_zmod_val,
    Units.val_inv_eq_inv_val]

private theorem unit_val_bounds {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    0 < (u : ZMod q).val ∧ (u : ZMod q).val < q ∧ (u : ZMod q).val.Coprime q :=
  ⟨ZMod.val_pos.mpr (Units.ne_zero u), ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩

private theorem lindellWordMtilde_eq {q : ℕ} [Fact q.Prime] (k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    lindellWordMtilde q (k₂ : ZMod q).val m'.val = some (lindellMtilde k₂ m') := by
  rw [lindellWordMtilde, ite_eq_left (unit_val_bounds k₂)]
  congr 1
  rw [← ZMod.val_natCast]
  simp only [lindellMtilde, Nat.cast_mul, ZMod.natCast_mod, invModNat_unit_cast,
    ZMod.natCast_zmod_val]

private theorem lindellVtilde_pos {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) {r : ZMod q}
    (hr : r ≠ 0) : 0 < lindellVtilde k₂ x₂ r :=
  ZMod.val_pos.mpr
    (mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero k₂)) hr) (Units.ne_zero x₂))

private theorem lindellWordVtilde_eq {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) {r : ZMod q}
    (hr : r ≠ 0) :
    lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val =
      some (lindellVtilde k₂ x₂ r) := by
  obtain ⟨hk0, hklt, hkcop⟩ := unit_val_bounds k₂
  obtain ⟨hx0, hxlt, hxcop⟩ := unit_val_bounds x₂
  have hval : PrimeOrderGroupFamily.invModNat q (k₂ : ZMod q).val * r.val % q *
      (x₂ : ZMod q).val % q = lindellVtilde k₂ x₂ r := by
    rw [← ZMod.val_natCast]
    simp only [lindellVtilde, Nat.cast_mul, ZMod.natCast_mod, invModNat_unit_cast,
      ZMod.natCast_zmod_val]
  rw [lindellWordVtilde,
    ite_eq_left ⟨hk0, hklt, hkcop, hx0, hxlt, hxcop, ZMod.val_pos.mpr hr, ZMod.val_lt r⟩,
    hval, ite_eq_left (lindellVtilde_pos k₂ x₂ hr).ne']

/-- `ecdsaWordSign` on canonical `ZMod q` representatives matches field-level ECDSA signing
whenever both signature coordinates are nonzero, and returns `none` when `r = 0` or `s = 0`. -/
theorem ecdsaWordSign_eq {q : ℕ} [Fact q.Prime] (x k : (ZMod q)ˣ) (r m' : ZMod q) :
    let s : ZMod q := (k : ZMod q)⁻¹ * (m' + r * (x : ZMod q))
    ecdsaWordSign q (x : ZMod q).val (k : ZMod q).val r.val m'.val =
      if r ≠ 0 ∧ s ≠ 0 then some (r.val, s.val) else none := by
  intro s
  obtain ⟨hx0, hxlt, hxcop⟩ := unit_val_bounds x
  obtain ⟨hk0, hklt, hkcop⟩ := unit_val_bounds k
  by_cases hr : r = 0
  · subst hr
    simp [ecdsaWordSign]
  · have hsval : PrimeOrderGroupFamily.invModNat q (k : ZMod q).val *
        ((m'.val + r.val * (x : ZMod q).val) % q) % q = s.val := by
      rw [← ZMod.val_natCast]
      simp only [s, Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod, invModNat_unit_cast,
        ZMod.natCast_zmod_val]
    rw [ecdsaWordSign,
      ite_eq_left ⟨hx0, hxlt, hxcop, hk0, hklt, hkcop, ZMod.val_pos.mpr hr, ZMod.val_lt r⟩,
      hsval]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hr, hs, (ZMod.val_pos.mpr hs).ne']

private theorem lindellWordScaleAddC3_eq_encNat_val {N cKey cShift vTilde : ℕ}
    (hN : 1 < N) (hcKey_lt : cKey < N ^ 2) (hcKey_cop : cKey.Coprime N)
    (hcShift_lt : cShift < N ^ 2) (hcShift_cop : cShift.Coprime N) (hv : 0 < vTilde) :
    lindellWordScaleAddC3 (encNat N) (encNat cKey) (encNat cShift) vTilde =
      some (encNat (((cShift : ZMod (N ^ 2)) * (cKey : ZMod (N ^ 2)) ^ vTilde).val)) := by
  have hN0 : N ≠ 0 := by omega
  have hpow_lt : powMod (N ^ 2) cKey vTilde < N ^ 2 := by
    rw [powMod_of_ne_zero (pow_ne_zero 2 hN0)]
    exact Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero hN0) 2)
  have hpow_cop : (powMod (N ^ 2) cKey vTilde).Coprime N :=
    (coprime_powMod (hcKey_cop.pow_right 2) vTilde).coprime_dvd_right (dvd_pow_self N two_ne_zero)
  simp only [lindellWordScaleAddC3, ofBits_encNat, beq_self_eq_true,
    Paillier.validCiphertext_encNat hN hcKey_lt hcKey_cop,
    Paillier.validCiphertext_encNat hN hcShift_lt hcShift_cop, hv, decide_true, Bool.and_self,
    ↓reduceIte, Paillier.addCiphertexts_encNat hcShift_lt hcShift_cop hpow_lt hpow_cop]
  congr 2
  rw [← ZMod.val_natCast]
  simp only [ZMod.natCast_mod, Nat.cast_mul, powMod_of_ne_zero (pow_ne_zero 2 hN0),
    Nat.cast_pow]

private theorem lindellWordParty2Msg_eval_zero_r (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ m' : ℕ) :
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ k₂ 0 m') = PMF.pure none := by
  unfold lindellWordParty2Msg lindellWordVtilde
  cases lindellWordMtilde q k₂ m' <;> simp

/-- Exact word-level signing correctness: under `B_ρ * q + q ^ 2 ≤ d_p.modulus`, for every
`cKey` in the support of `Paillier.encrypt` of `x₁` and every `c₃Opt` in the support of
`lindellWordParty2Msg`:
1. `c₃Opt.isSome = decide (r ≠ 0)` (Party 2 produces a ciphertext iff `r ≠ 0`);
2. `c₃Opt.bind (lindellWordParty1Finish sk q k₁)` recovers `some s.val` when `r ≠ 0 ∧ s ≠ 0` and
   `none` otherwise, where `s = (k₁ * k₂)⁻¹ * (m' + r * (x₁ * x₂))`. -/
theorem lindellWordParty1Finish_mem_support_lindellWordParty2Msg {q : ℕ} [Fact q.Prime]
    (d_p : Desc) (n B_ρ : ℕ) [NeZero B_ρ] (hguard : B_ρ * q + q ^ 2 ≤ d_p.modulus)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) {cKey : List Bool}
    {c₃Opt : Option (List Bool)}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support)
    (hc₃ : c₃Opt ∈ (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
      (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    c₃Opt.isSome = decide (r ≠ 0) ∧
    c₃Opt.bind (lindellWordParty1Finish (encProd encNat encNat (d_p.modulus, d_p.totient)) q
      (k₁ : ZMod q).val) =
      if r ≠ 0 ∧ s ≠ 0 then some s.val else none := by
  intro s
  by_cases hr : r = 0
  · subst hr
    rw [ZMod.val_zero, lindellWordParty2Msg_eval_zero_r, PMF.mem_support_pure_iff] at hc₃
    simp [hc₃]
  · obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
    have hN0 : d_p.modulus ≠ 0 := NeZero.ne _
    have hB : 0 < B_ρ := NeZero.pos B_ρ
    simp only [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq k₂ x₂ hr,
      ofBits_encNat, beq_self_eq_true,
      Paillier.validCiphertext_encNat d_p.one_lt_modulus (Paillier.ciphertext_lt hN0 _ _)
        (Paillier.coprime_ciphertext hr_key),
      hB, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_sampleModNat] at hc₃
    supp_cases hc₃ with ⟨_, ⟨xρ, rfl⟩, ctShift, hctShift, rfl⟩
    obtain ⟨r₃, hr₃, rfl⟩ := Paillier.exists_of_mem_support_encrypt hctShift
    rw [lindellWordScaleAddC3_eq_encNat_val d_p.one_lt_modulus
      (Paillier.ciphertext_lt hN0 _ _) (Paillier.coprime_ciphertext hr_key)
      (Paillier.ciphertext_lt hN0 _ _) (Paillier.coprime_ciphertext hr₃)
      (lindellVtilde_pos k₂ x₂ hr)]
    simp only [hr, ne_eq, not_false_eq_true, decide_true, true_and, Option.isSome_some,
      Option.bind_some, lindellWordParty1Finish, ite_eq_left (unit_val_bounds k₁),
      Paillier.decrypt_encNat, d_p.totient_eq]
    rw [Paillier.decryptNat_eq d_p.one_lt_modulus d_p.coprime_totient (ZMod.val_lt _)
      (hr₃.mul_left (hr_key.pow_left (lindellVtilde k₂ x₂ r)))
      (m := xρ.val % B_ρ * q + lindellMtilde k₂ m' +
        lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val) (by
        simp only [ZMod.natCast_zmod_val, Paillier.natCast_ciphertext hN0,
          Nat.cast_mul, Nat.cast_pow]
        rw [mul_pow (M := ZMod (d_p.modulus ^ 2)), mul_pow (M := ZMod (d_p.modulus ^ 2)),
          ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (x₁ : ZMod q).val, mul_comm d_p.modulus,
          pow_add]
        ring),
      Option.map_some, Option.bind_some, ofBits_encNat,
      Nat.mod_eq_of_lt (lindell_mta_no_wraparound (mTilde := lindellMtilde k₂ m')
        (vTilde := lindellVtilde k₂ x₂ r) ⟨xρ.val % B_ρ, Nat.mod_lt _ hB⟩
        (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hguard)]
    have hs_eq : PrimeOrderGroupFamily.invModNat q (k₁ : ZMod q).val *
        ((xρ.val % B_ρ * q + lindellMtilde k₂ m' +
          lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val) % q) % q = s.val := by
      rw [← ZMod.val_natCast]
      simp only [s, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, invModNat_unit_cast,
        ZMod.natCast_self, mul_zero, zero_add, lindellMtilde, lindellVtilde,
        ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
      congr 1
      ring
    rw [hs_eq]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, (ZMod.val_pos.mpr hs).ne']

end WordSigning

/-! ### 2. Parameter Schedule and Word-Level Corrupt-Party-1 Statistical Simulation -/

section WordScheduleAndParty1

/-- Deterministic polynomial-time parameter schedule for word-level Lindell '17 sessions over a
`PrimeOrderGroupFamily`. The blinding bound `blindingBound n` is encoded in binary (`encNat`) so
exponentially large blinding ranges (such as `q * 2 ^ n`) remain polynomial-time computable. -/
structure LindellWordSchedule (F : PrimeOrderGroupFamily) where
  /-- Prime-order group description at security parameter `n`. -/
  groupDesc : ℕ → F.Desc
  /-- Polynomial-time word projection representing the ECDSA `x`-coordinate map `rx` on encoded
  group elements (read modulo `F.order d`). -/
  rxWord : F.Desc → List Bool → ℕ
  /-- Blinding bound `B_ρ` at security parameter `n` (positive, binary-encoded). -/
  blindingBound : ℕ → ℕ
  /-- Hashed message scalar `m'` at security parameter `n`. -/
  msg : ℕ → ℕ
  /-- Corrupt party's fixed secret key share (nonzero modulo `F.order (groupDesc n)`). -/
  corruptKeyShare : ℕ → ℕ
  /-- Corrupt party's fixed ephemeral nonce share (nonzero modulo `F.order (groupDesc n)`). -/
  corruptNonceShare : ℕ → ℕ
  /-- Blinding bound is positive at every security parameter. -/
  blindingBound_pos : ∀ n, 0 < blindingBound n
  /-- Corrupt key share is nonzero modulo the prime group order. -/
  corruptKeyShare_ne_zero : ∀ n, ((corruptKeyShare n : ℕ) : ZMod (F.order (groupDesc n))) ≠ 0
  /-- Corrupt nonce share is nonzero modulo the prime group order. -/
  corruptNonceShare_ne_zero : ∀ n, ((corruptNonceShare n : ℕ) : ZMod (F.order (groupDesc n))) ≠ 0
  /-- Group description schedule is computable in polynomial time from unary `n`. -/
  computableInPolyTime_groupDesc : ComputableInPolyTime groupDesc encUnary F.encDesc
  /-- `rxWord` is computable in polynomial time. -/
  computableInPolyTime_rxWord :
    ComputableInPolyTime (fun p : F.Desc × List Bool => rxWord p.1 p.2)
      (encProd F.encDesc encBits) encNat
  /-- Blinding bound is computable in polynomial time from unary `n` (binary output). -/
  computableInPolyTime_blindingBound : ComputableInPolyTime blindingBound encUnary encNat
  /-- Message hash is computable in polynomial time from unary `n`. -/
  computableInPolyTime_msg : ComputableInPolyTime msg encUnary encNat
  /-- Corrupt key share is computable in polynomial time from unary `n`. -/
  computableInPolyTime_corruptKeyShare : ComputableInPolyTime corruptKeyShare encUnary encNat
  /-- Corrupt nonce share is computable in polynomial time from unary `n`. -/
  computableInPolyTime_corruptNonceShare : ComputableInPolyTime corruptNonceShare encUnary encNat

instance {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) (n : ℕ) :
    NeZero (cfg.blindingBound n) := ⟨(cfg.blindingBound_pos n).ne'⟩

/-- The `rx` projection induced by `cfg.rxWord` on group elements of `F.Carrier d`. -/
@[expose] def LindellWordSchedule.rx {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F)
    (d : F.Desc) (P : F.Carrier d) : ZMod (F.order d) :=
  (cfg.rxWord d (F.encode d P) : ZMod (F.order d))

/-- Corrupt key share of `cfg` at parameter `n` as a unit in `(ZMod (F.order (cfg.groupDesc n)))ˣ`.
-/
@[expose] def LindellWordSchedule.corruptKeyUnit {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) : (ZMod (F.order (cfg.groupDesc n)))ˣ :=
  Units.mk0 (cfg.corruptKeyShare n : ZMod (F.order (cfg.groupDesc n)))
    (cfg.corruptKeyShare_ne_zero n)

/-- Corrupt nonce share of `cfg` at parameter `n` as a unit in
`(ZMod (F.order (cfg.groupDesc n)))ˣ`. -/
@[expose] def LindellWordSchedule.corruptNonceUnit {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) : (ZMod (F.order (cfg.groupDesc n)))ˣ :=
  Units.mk0 (cfg.corruptNonceShare n : ZMod (F.order (cfg.groupDesc n)))
    (cfg.corruptNonceShare_ne_zero n)

/-- Canonical `ZMod q` representative of `cfg.corruptKeyShare n % q`. -/
private theorem LindellWordSchedule.corruptKeyShare_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) :
    cfg.corruptKeyShare n % F.order (cfg.groupDesc n) =
      (cfg.corruptKeyUnit n : ZMod (F.order (cfg.groupDesc n))).val := by
  simp only [LindellWordSchedule.corruptKeyUnit, Units.val_mk0, ZMod.val_natCast]

/-- Canonical `ZMod q` representative of `cfg.corruptNonceShare n % q`. -/
private theorem LindellWordSchedule.corruptNonceShare_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) :
    cfg.corruptNonceShare n % F.order (cfg.groupDesc n) =
      (cfg.corruptNonceUnit n : ZMod (F.order (cfg.groupDesc n))).val := by
  simp only [LindellWordSchedule.corruptNonceUnit, Units.val_mk0, ZMod.val_natCast]

/-- Canonical `ZMod q` representative of `cfg.rxWord d (F.encode d P) % F.order d`. -/
private theorem LindellWordSchedule.rxWord_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (d : F.Desc) (P : F.Carrier d) :
    cfg.rxWord d (F.encode d P) % F.order d = (cfg.rx d P).val := by
  simp only [LindellWordSchedule.rx, ZMod.val_natCast]

/-- Word-level Corrupt-Party-1 view including Party 1's Paillier key pair `(paillierPk, paillierSk)`
and `cKey`, public ECDSA points, resulting signature `(sigR, sigS)` (`none` on `r = 0` or `s = 0`
abort), and Party 2's optional ciphertext `c3` (`none` on invalid or degenerate inputs). -/
@[ext] structure LindellParty1WordView where
  /-- Encoded Paillier public key `encNat N`. -/
  paillierPk : List Bool
  /-- Encoded Paillier secret key `encProd encNat encNat (N, φ(N))`. -/
  paillierSk : List Bool
  /-- Party 1's key ciphertext `c_key`. -/
  cKey : List Bool
  /-- Encoded joint public key `Q`. -/
  pk : List Bool
  /-- Encoded Party 2 key share `Q₂`. -/
  pk2 : List Bool
  /-- Encoded joint nonce point `R`. -/
  noncePoint : List Bool
  /-- Encoded Party 2 nonce share `R₂`. -/
  noncePoint2 : List Bool
  /-- Signature `r`-coordinate modulo `q`. -/
  sigR : ℕ
  /-- Validated nonzero signature `s`-coordinate modulo `q` (`none` on abort). -/
  sigS : Option ℕ
  /-- Party 2's Paillier ciphertext `c₃` (`none` on abort). -/
  c3 : Option (List Bool)

/-- Canonical framed bit-string encoding of `LindellParty1WordView`. -/
enc_structure encLindellParty1WordView : LindellParty1WordView where
  paillierPk : encBits,
  paillierSk : encBits,
  cKey : encBits,
  pk : encBits,
  pk2 : encBits,
  noncePoint : encBits,
  noncePoint2 : encBits,
  sigR : encNat,
  sigS : (encOption encNat),
  c3 : (encOption encBits)

/-- Word-level PPT simulated ciphertext `c₃` for Corrupt Party 1: validates canonical Paillier
public key `pk = encNat N` (`1 < N`), `0 < B_ρ`, and canonical unit `k₁ ∈ [1, q - 1]` coprime to
`q`, then draws `ρ` via `sampleModNat`, encrypts `ρ * q + (k₁ * s) mod q` with `Paillier.encrypt`,
and wraps the result in `some` (returning `pure none` on malformed parameters). -/
@[expose] noncomputable def lindellWordParty1SimC3 (n : ℕ) (pk : List Bool) (q B_ρ k₁ s : ℕ) :
    ProbComp (Option (List Bool)) :=
  let N := ofBits pk
  if (encNat N == pk) && decide (1 < N ∧ 0 < B_ρ ∧ 0 < k₁ ∧ k₁ < q ∧ k₁.Coprime q) then do
    let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
    let ct ← Paillier.encrypt n pk (ρ * q + k₁ * s % q)
    return some ct
  else
    return none

@[local fun_prop]
private theorem isPPTOn_lindellWordParty1SimC3 {α : Type} {enc : α ↪ List Bool}
    {n q B_ρ k₁ s : α → ℕ} {pk : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hpk : ComputableInPolyTime pk enc encBits)
    (hq : ComputableInPolyTime q enc encNat) (hB : ComputableInPolyTime B_ρ enc encNat)
    (hk₁ : ComputableInPolyTime k₁ enc encNat) (hs : ComputableInPolyTime s enc encNat) :
    IsPPTOn enc (encOption encBits)
      (fun a => lindellWordParty1SimC3 (n a) (pk a) (q a) (B_ρ a) (k₁ a) (s a)) := by
  have _ := @isPPTOn_sampleModNat
  have _ := Paillier.isPPTOn_encrypt
  have _ : ComputableInPolyTime (fun a => (encNat (ofBits (pk a)) : List Bool)) enc encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a => ofBits (pk a)) enc encNat).encoding_comp
  realize_ppt [lindellWordParty1SimC3, Nat.Coprime]

/-- Word-level Corrupt-Party-1 real session view given Party 1's key pair `(pk, sk)` and `cKey`:
honest Party 2 samples `(x₂, k₂)` via `F.sampleNonzeroExp`, computes `c₃` via
`lindellWordParty2Msg`, and Party 1 decrypts and finishes `s` via `lindellWordParty1Finish`. -/
@[expose] noncomputable def lindellWordParty1RealView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (pk sk cKey : List Bool) :
    ProbComp LindellParty1WordView := do
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x₁ := cfg.corruptKeyShare n % q
  let k₁ := cfg.corruptNonceShare n % q
  let m' := cfg.msg n % q
  let x₂ ← F.sampleNonzeroExp n d
  let k₂ ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x₁ * x₂ % q, gWord)
  let pk2Word := F.smul (d, x₂, gWord)
  let nonceWord := F.smul (d, k₁ * k₂ % q, gWord)
  let nonce2Word := F.smul (d, k₂, gWord)
  let r := cfg.rxWord d nonceWord % q
  let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n) cKey x₂ k₂ r m'
  let s := c₃.bind (lindellWordParty1Finish sk q k₁)
  return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, s, c₃⟩

/-- Word-level PPT semi-honest Corrupt-Party-1 simulator view given Party 1's `(pk, sk, cKey)`:
samples an ECDSA signing session `(x, k)` via `F.sampleNonzeroExp`, sets `Q₂ = x₁⁻¹ • Q` and
`R₂ = k₁⁻¹ • R`, and samples `c₃` via `lindellWordParty1SimC3` (aborting with `c₃ = none` when
`r = 0`) without using `(x₂, k₂)` or decrypting. Emits `nonceWord = F.smul (d, k, gWord)` directly
from `k` (no `s ≠ 0` ECDSA nonce recovery, mirroring `LindellECDSA.lean`). -/
@[expose] noncomputable def lindellWordParty1SimView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (pk sk cKey : List Bool) :
    ProbComp LindellParty1WordView := do
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x₁ := cfg.corruptKeyShare n % q
  let k₁ := cfg.corruptNonceShare n % q
  let m' := cfg.msg n % q
  let x ← F.sampleNonzeroExp n d
  let k ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x, gWord)
  let pk2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q x₁, pkWord)
  let nonceWord := F.smul (d, k, gWord)
  let nonce2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q k₁, nonceWord)
  let r := cfg.rxWord d nonceWord % q
  let sig := ecdsaWordSign q x k r m'
  let s := sig.map Prod.snd
  let c₃ ←
    if r = 0 then pure none
    else lindellWordParty1SimC3 n pk q (cfg.blindingBound n) k₁ (s.getD 0)
  return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, s, c₃⟩

/-- Word-level semi-honest Corrupt-Party-1 real view ensemble encoded as bit words, drawing an
honest Paillier key pair `(pk, sk) ← Paillier.keyGen gen n` and honest ciphertext
`cKey ← Paillier.encrypt n pk (x₁ % q)`. -/
@[expose] noncomputable def lindellWordParty1RealEnsemble (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let (pk, sk) ← Paillier.keyGen gen n
    let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % F.order (cfg.groupDesc n))
    let v ← lindellWordParty1RealView F cfg n pk sk cKey
    return encLindellParty1WordView v

/-- Word-level semi-honest Corrupt-Party-1 simulated view ensemble encoded as bit words, drawing an
honest Paillier key pair `(pk, sk) ← Paillier.keyGen gen n` and honest ciphertext
`cKey ← Paillier.encrypt n pk (x₁ % q)` and running `lindellWordParty1SimView` (direct `nonceWord`,
no `s ≠ 0` recovery). -/
@[expose] noncomputable def lindellWordParty1SimEnsemble (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let (pk, sk) ← Paillier.keyGen gen n
    let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % F.order (cfg.groupDesc n))
    let v ← lindellWordParty1SimView F cfg n pk sk cKey
    return encLindellParty1WordView v

/-- Pure polynomial-time assembly of a simulated Corrupt-Party-1 word view. -/
private def assembleParty1SimView (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (x k : ℕ) (c₃ : Option (List Bool)) :
    LindellParty1WordView :=
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, x, gWord)
  let nonceWord := F.smul (d, k, gWord)
  let r := cfg.rxWord d nonceWord % q
  let s := (ecdsaWordSign q x k r (cfg.msg n % q)).map Prod.snd
  ⟨pk, sk, cKey, pkWord,
    F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptKeyShare n % q), pkWord),
    nonceWord,
    F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptNonceShare n % q), nonceWord),
    r, s, c₃⟩

attribute [local fun_prop] PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp

/-- `lindellWordParty1SimView` is uniform strict PPT in `(n, pk, sk, cKey)`. -/
theorem isPPTOn_lindellWordParty1SimView (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      encLindellParty1WordView
      (fun ⟨n, pk, sk, cKey⟩ => lindellWordParty1SimView F cfg n pk sk cKey) := by
  have _ := cfg.computableInPolyTime_groupDesc
  have _ := cfg.computableInPolyTime_rxWord
  have _ := cfg.computableInPolyTime_blindingBound
  have _ := cfg.computableInPolyTime_msg
  have _ := cfg.computableInPolyTime_corruptKeyShare
  have _ := cfg.computableInPolyTime_corruptNonceShare
  let encIn := encProd encUnary (encProd encBits (encProd encBits encBits))
  let encStep := encProd encIn (encProd encNat encNat)
  have h12 : IsPPTOn encIn encStep (fun
      | (n, pk, sk, cKey) => do
        let x ← F.sampleNonzeroExp n (cfg.groupDesc n)
        let k ← F.sampleNonzeroExp n (cfg.groupDesc n)
        return ((n, pk, sk, cKey), x, k)) := by realize_ppt
  have hsOpt : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool × List Bool) × ℕ × ℕ =>
      let d := cfg.groupDesc p.1.1
      let q := F.order d
      let r := cfg.rxWord d (F.smul (d, p.2.2, F.encode d (F.generator d))) % q
      (ecdsaWordSign q p.2.1 p.2.2 r (cfg.msg p.1.1 % q)).map Prod.snd) encStep
      (encOption encNat) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool × List Bool) × ℕ × ℕ =>
        let d := cfg.groupDesc p.1.1
        let q := F.order d
        let r := cfg.rxWord d (F.smul (d, p.2.2, F.encode d (F.generator d))) % q
        ecdsaWordSign q p.2.1 p.2.2 r (cfg.msg p.1.1 % q)) encStep
      (encOption (encProd encNat encNat))).optionMapWithInput (f := fun _ x => x.2) (by realize_ppt)
  have hc3 : IsPPTOn encStep (encOption encBits) (fun
      | ((n, pk, _, _), x, k) =>
        let d := cfg.groupDesc n
        let q := F.order d
        let r := cfg.rxWord d (F.smul (d, k, F.encode d (F.generator d))) % q
        if r = 0 then pure none
        else lindellWordParty1SimC3 n pk q (cfg.blindingBound n)
          (cfg.corruptNonceShare n % q)
          (((ecdsaWordSign q x k r (cfg.msg n % q)).map Prod.snd).getD 0)) :=
    IsPPTOn.ite (by realize_ppt) (ComputableInPolyTime.const none).isPPTOn
      (isPPTOn_lindellWordParty1SimC3 (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (hsOpt.optionGetDWithInput (.const 0)))
  have h4 : ComputableInPolyTime (fun
      | (((n, pk, sk, cKey), x, k), c₃) => assembleParty1SimView F cfg n pk sk cKey x k c₃)
      (encProd encStep (encOption encBits)) encLindellParty1WordView :=
    encLindellParty1WordView_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (hsOpt.comp (.fst encStep (encOption encBits))) (by realize_ppt)
  exact ((h12.bind hc3.keep_input).map h4).congr fun ⟨n, pk, sk, cKey⟩ => by
    simp only [lindellWordParty1SimView, assembleParty1SimView, pmf_norm]
    refine congrArg _ (funext fun x => congrArg _ (funext fun k => ?_))
    split_ifs <;> simp only [pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]

/-- Blinding with `sampleModNat (n + |B_ρ|) B_ρ` followed by `Paillier.encrypt` is within
`6 / 2 ^ n` (`1 / 2 ^ n` from `sampleModNat` plus `5 / 2 ^ n` from `Paillier.encrypt`) of
uniform `Fin B_ρ` blinding followed by encoded `paillierEncrypt`. -/
private theorem closeTo_sampleModNat_paillierEncrypt (d_p : Desc) (n q B_ρ m : ℕ) [NeZero B_ρ]
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ)).bind fun ρ =>
        ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) (ρ * q + m)))
      (((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val).bind fun ρ =>
        (ProbComp.eval (paillierEncrypt d_p.modulus ((ρ * q + m : ℕ) : ZMod d_p.modulus))).map
          fun c : (ZMod (d_p.modulus ^ 2))ˣ => encNat (c : ZMod (d_p.modulus ^ 2)).val)
      (6 / 2 ^ n) := by
  refine (((Game.closeTo_iff_forall_advantage_bind_le (ε := (1 : ℝ≥0) / 2 ^ n)).2 fun test => by
      simpa only [PMF.bind_map, Function.comp_def, PMF.uniformOfFintype_fin_bind] using
        Game.advantage_sampleModNat_zmod_le B_ρ n test).bind fun ρ _ =>
    Paillier.closeTo_encrypt_paillierEncrypt d_p n (ρ * q + m) hsize).mono (le_of_eq ?_)
  simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ← ENNReal.add_div]
  norm_num

/-- Statistical closeness bridge for Party 2's word-level ciphertext `lindellWordParty2Msg` vs
`lindellWordParty1SimC3` (tracked in #13744): for any nonzero `r ≠ 0`, bridging both sides to the
algebraic Paillier ciphertext laws via `Paillier.closeTo_encrypt_paillierEncrypt` and applying
`lindell_party1_c3_stat_sim_le` yields error at most `q / B_ρ + 12 / 2 ^ n` (and at `B_ρ = 0`,
both sides deterministically abort to `PMF.pure none`). -/
theorem closeTo_lindellWordParty2Msg_simC3 {q : ℕ} [Fact q.Prime] (d_p : Desc) (n B_ρ : ℕ)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) (hr : r ≠ 0) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    CloseTo
      (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
        (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val))
      (ProbComp.eval (lindellWordParty1SimC3 n (encNat d_p.modulus) q B_ρ
        (k₁ : ZMod q).val s.val))
      ((q : ℝ≥0∞) / B_ρ + 12 / 2 ^ n) := by
  intro s
  rcases eq_or_ne B_ρ 0 with rfl | hB0
  · rw [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq k₂ x₂ hr,
      lindellWordParty1SimC3]
    simp only [lt_self_iff_false, and_false, false_and, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le
  let _ : NeZero B_ρ := ⟨hB0⟩
  obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
  let cKey_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
    oneAddPowHom d_p.modulus (.ofAdd ((x₁ : ZMod q).val : ZMod d_p.modulus)) *
      powSelfHom d_p.modulus (ZMod.unitOfCoprime r_key hr_key)
  have hreal := (closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ (lindellMtilde k₂ m') hsize).map
    (lindellWordScaleAddC3 (encNat d_p.modulus)
      (encNat (Paillier.ciphertext d_p.modulus (x₁ : ZMod q).val r_key)) · (lindellVtilde k₂ x₂ r))
  have hmid := (closeTo_of_dist_le (ε := (q : ℝ≥0) / B_ρ) (by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      lindell_party1_c3_stat_sim_le d_p.modulus B_ρ (x₁ := x₁) (c_key := cKey_unit)
        (mem_support_paillierEncrypt.2 ⟨ZMod.unitOfCoprime r_key hr_key, rfl⟩)
        x₂ k₁ k₂ r m')).map fun c : (ZMod (d_p.modulus ^ 2))ˣ =>
    some (encNat (c : ZMod (d_p.modulus ^ 2)).val)
  have hsim := ((closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ ((k₁ : ZMod q) * s).val
    hsize).map Option.some).symm
  have hks : (k₁ : ZMod q).val * s.val % q = ((k₁ : ZMod q) * s).val := by
    rw [← ZMod.val_natCast (n := q), Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [lindellWordParty1SimC3, lindellWordParty2Msg, lindellWordMtilde_eq,
    lindellWordVtilde_eq k₂ x₂ hr, ofBits_encNat, beq_self_eq_true,
    decide_eq_true (And.intro d_p.one_lt_modulus (And.intro (NeZero.pos B_ρ) (unit_val_bounds k₁))),
    Paillier.validCiphertext_encNat d_p.one_lt_modulus (Paillier.ciphertext_lt (NeZero.ne _) _ _)
      (Paillier.coprime_ciphertext hr_key),
    decide_eq_true (NeZero.pos B_ρ), Bool.and_self, ↓reduceIte, hks, pmf_norm]
  simp only [lindellParty1SimC3, lindellParty1SimSPrime, ← PMF.bind_pure_comp, Function.comp_def,
    pmf_norm] at hreal hmid hsim
  refine ((hreal.trans (δ := (((q : ℝ≥0) / B_ρ : ℝ≥0) : ℝ≥0∞)) ?_).trans hsim).mono (le_of_eq ?_)
  · convert hmid using 1
    simp only [lindellParty1RealC3, paillierEncrypt, ProbComp.eval_uniform, lindellParty2Msg,
      ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
    refine congrArg _ (funext fun ρ => congrArg _ (funext fun r₃ => congrArg PMF.pure ?_))
    let cShift_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
      oneAddPowHom d_p.modulus (.ofAdd (((ρ : ℕ) * q + lindellMtilde k₂ m' : ℕ) :
        ZMod d_p.modulus)) * powSelfHom d_p.modulus r₃
    rw [lindellWordScaleAddC3_eq_encNat_val d_p.one_lt_modulus
      (Paillier.ciphertext_lt (NeZero.ne _) _ _) (Paillier.coprime_ciphertext hr_key)
      (ZMod.val_lt (cShift_unit : ZMod (d_p.modulus ^ 2)))
      ((ZMod.val_coe_unit_coprime cShift_unit).coprime_dvd_right (dvd_pow_self _ two_ne_zero))
      (lindellVtilde_pos k₂ x₂ hr)]
    congr 3
    simp only [ZMod.natCast_zmod_val, Paillier.natCast_ciphertext (NeZero.ne _),
      lindellEvalC3, cKey_unit, cShift_unit, oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
      ← oneAddUnit_pow_mod, powSelfHom_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_oneAddUnit, coe_liftUnit, ZMod.coe_unitOfCoprime, ← ZMod.natCast_pow_self_mod]
    ring
  · simp only [ENNReal.coe_div (Nat.cast_ne_zero.mpr hB0), ENNReal.coe_natCast]
    rw [add_comm ((6 : ℝ≥0∞) / 2 ^ n), add_assoc, ← ENNReal.add_div]
    norm_num

/-- Word-level Corrupt-Party-1 real view continuation parameterized by natural scalars `(x₂, k₂)`.
-/
private noncomputable def party1RealRaw (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (x₂v k₂v : ℕ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let nonceWord := F.smul (d, cfg.corruptNonceShare n % q * k₂v % q, gWord)
  let r := cfg.rxWord d nonceWord % q
  ProbComp.eval do
    let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n) cKey x₂v k₂v r (cfg.msg n % q)
    return ⟨pk, sk, cKey, F.smul (d, cfg.corruptKeyShare n % q * x₂v % q, gWord),
      F.smul (d, x₂v, gWord), nonceWord, F.smul (d, k₂v, gWord), r,
      c₃.bind (lindellWordParty1Finish sk q (cfg.corruptNonceShare n % q)), c₃⟩

/-- Word-level Corrupt-Party-1 simulated view continuation parameterized by natural scalars
`(x, k)`. -/
private noncomputable def party1SimRaw (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (xv kv : ℕ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, xv, gWord)
  let nonceWord := F.smul (d, kv, gWord)
  let r := cfg.rxWord d nonceWord % q
  let s := (ecdsaWordSign q xv kv r (cfg.msg n % q)).map Prod.snd
  ProbComp.eval do
    let c₃ ←
      if r = 0 then pure none
      else lindellWordParty1SimC3 n pk q (cfg.blindingBound n)
            (cfg.corruptNonceShare n % q) (s.getD 0)
    return ⟨pk, sk, cKey, pkWord,
      F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptKeyShare n % q), pkWord),
      nonceWord,
      F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptNonceShare n % q), nonceWord),
      r, s, c₃⟩

/-- Word-level Corrupt-Party-1 real view body at exact uniform `(x₂, k₂)`. -/
private noncomputable def party1RealBody (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool)
    (x₂ k₂ : (ZMod (F.order (cfg.groupDesc n)))ˣ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let x₁ := cfg.corruptKeyUnit n
  let k₁ := cfg.corruptNonceUnit n
  let m' : ZMod (F.order d) := (cfg.msg n : ZMod (F.order d))
  let Q := lindellJointPublicKey (F.generator d) x₁ x₂
  let Q₂ := ecdsaPublicKey (F.generator d) x₂
  let R := ((k₁ * k₂ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d
  let R₂ := (k₂ : ZMod (F.order d)) • F.generator d
  let r := cfg.rx d R
  let s := (ecdsaSign (F.generator d) (cfg.rx d) (x₁ * x₂) (k₁ * k₂) m').2
  let sOpt : Option ℕ := if r ≠ 0 ∧ s ≠ 0 then some s.val else none
  (ProbComp.eval (lindellWordParty2Msg n pk (F.order d) (cfg.blindingBound n) cKey
    (x₂ : ZMod (F.order d)).val (k₂ : ZMod (F.order d)).val r.val m'.val)).map fun c₃ =>
    ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂, r.val, sOpt, c₃⟩

/-- Word-level Corrupt-Party-1 simulated view body at exact uniform `(x, k)`. -/
private noncomputable def party1SimBody (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool)
    (x k : (ZMod (F.order (cfg.groupDesc n)))ˣ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let x₁ := cfg.corruptKeyUnit n
  let k₁ := cfg.corruptNonceUnit n
  let m' : ZMod (F.order d) := (cfg.msg n : ZMod (F.order d))
  let Q := ecdsaPublicKey (F.generator d) x
  let Q₂ := (x₁ : ZMod (F.order d))⁻¹ • Q
  let R := (k : ZMod (F.order d)) • F.generator d
  let R₂ := (k₁ : ZMod (F.order d))⁻¹ • R
  let r := cfg.rx d R
  let s := (ecdsaSign (F.generator d) (cfg.rx d) x k m').2
  let sOpt : Option ℕ := if r ≠ 0 ∧ s ≠ 0 then some s.val else none
  let c₃Dist : PMF (Option (List Bool)) :=
    if r = 0 then PMF.pure none
    else ProbComp.eval (lindellWordParty1SimC3 n pk (F.order d) (cfg.blindingBound n)
      (k₁ : ZMod (F.order d)).val s.val)
  c₃Dist.map fun c₃ =>
    ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂,
      r.val, sOpt, c₃⟩

/-- Replacing two sequential `F.sampleNonzeroExp` draws by exact uniform `(ZMod q)ˣ` draws incurs
`CloseTo` error at most `2 / 2 ^ n`. -/
private theorem closeTo_two_unit_draws {α : Type} (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ → ℕ → PMF α) (k' : (ZMod (F.order d))ˣ → (ZMod (F.order d))ˣ → PMF α)
    (hk : ∀ a b : (ZMod (F.order d))ˣ,
      k (a : ZMod (F.order d)).val (b : ZMod (F.order d)).val = k' a b) :
    CloseTo
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b => k a b)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun b => k' a b)
      (2 / 2 ^ n) := by
  have hu := (F.closeTo_sampleNonzeroExp_units n d).map ZMod.val
  rw [PMF.map_comp, (PMF.map_congr_on_support _ (ZMod.val ∘ Nat.cast) id fun r hr =>
    ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hr).2).trans (PMF.map_id _),
    PMF.map_comp] at hu
  have h := hu.bind fun a _ => hu.bind_left (k a)
  simp only [PMF.bind_map, Function.comp_def, hk] at h
  refine h.mono (le_of_eq ?_)
  simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ← ENNReal.add_div]
  norm_num

private theorem party1RealRaw_eq_body (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d_p : Desc)
    (hguard : cfg.blindingBound n * F.order (cfg.groupDesc n) +
      (F.order (cfg.groupDesc n)) ^ 2 ≤ d_p.modulus)
    {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (cfg.corruptKeyUnit n : ZMod (F.order (cfg.groupDesc n))).val)).support)
    (x₂ k₂ : (ZMod (F.order (cfg.groupDesc n)))ˣ) :
    party1RealRaw F cfg n (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey
        (x₂ : ZMod (F.order (cfg.groupDesc n))).val (k₂ : ZMod (F.order (cfg.groupDesc n))).val =
      party1RealBody F cfg n (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₂ k₂ := by
  simp only [party1RealRaw, party1RealBody, cfg.corruptKeyShare_mod_eq,
    cfg.corruptNonceShare_mod_eq, ← ZMod.val_natCast, F.smul_encode, Nat.cast_mul,
    ZMod.natCast_zmod_val, Units.val_mul, cfg.rxWord_mod_eq, lindellJointPublicKey,
    ecdsaPublicKey, ecdsaSign, ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun c₃ hc₃ => ?_
  have hfin := (lindellWordParty1Finish_mem_support_lindellWordParty2Msg d_p n
    (cfg.blindingBound n) hguard (cfg.corruptKeyUnit n) (cfg.corruptNonceUnit n)
    x₂ k₂ _ ((cfg.msg n : ℕ) : ZMod (F.order (cfg.groupDesc n))) hcKey hc₃).2
  simp only [Units.val_mul] at hfin
  rw [hfin]
  congr 2

private theorem party1SimRaw_eq_body (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (x k : (ZMod (F.order (cfg.groupDesc n)))ˣ) :
    party1SimRaw F cfg n pk sk cKey
        (x : ZMod (F.order (cfg.groupDesc n))).val (k : ZMod (F.order (cfg.groupDesc n))).val =
      party1SimBody F cfg n pk sk cKey x k := by
  have hm' := (ZMod.val_natCast (n := F.order (cfg.groupDesc n)) (cfg.msg n)).symm
  simp only [party1SimRaw, party1SimBody, cfg.corruptKeyShare_mod_eq, cfg.corruptNonceShare_mod_eq,
    hm', F.smul_encode, ZMod.natCast_zmod_val, invModNat_unit_cast, cfg.rxWord_mod_eq,
    ecdsaWordSign_eq, ecdsaSign, ecdsaPublicKey, ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
  by_cases hr : cfg.rx (cfg.groupDesc n) (k.val • F.generator (cfg.groupDesc n)) = 0
  · simp only [hr, ZMod.val_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      Option.map_none, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  · by_cases hs : k.val⁻¹ * ((cfg.msg n : ZMod _) +
        cfg.rx (cfg.groupDesc n) (k.val • F.generator (cfg.groupDesc n)) * x.val) = 0
    · simp only [hr, mt (ZMod.val_eq_zero _).mp hr, hs, ZMod.val_zero, ne_eq, not_false_eq_true,
        not_true_eq_false, and_false, ↓reduceIte, Option.map_none, Option.getD_none,
        ProbComp.eval_bind, ProbComp.eval_pure]
    · simp only [hr, mt (ZMod.val_eq_zero _).mp hr, hs, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, Option.map_some, Option.getD_some, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Word-level semi-honest Corrupt-Party-1 session statistical simulation step (tracked in #13744):
for any balanced modulus `d_p` with `n`-bit primes satisfying `B_ρ * q + q ^ 2 ≤ d_p.modulus` and
any honest `cKey` in the support of `Paillier.encrypt`, the real Corrupt-Party-1 word view is
within `q / B_ρ + 16 / 2 ^ n` of `lindellWordParty1SimView` (which emits `nonceWord` directly from
the sampled session nonce `k`, without `s ≠ 0` nonce recovery). -/
theorem closeTo_lindellWordParty1RealView_simView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d_p : Desc)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : cfg.blindingBound n * F.order (cfg.groupDesc n) +
      (F.order (cfg.groupDesc n)) ^ 2 ≤ d_p.modulus)
    {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (cfg.corruptKeyShare n % F.order (cfg.groupDesc n)))).support) :
    CloseTo
      (ProbComp.eval (lindellWordParty1RealView F cfg n (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey))
      (ProbComp.eval (lindellWordParty1SimView F cfg n (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey))
      ((F.order (cfg.groupDesc n) : ℝ≥0∞) / cfg.blindingBound n + 16 / 2 ^ n) := by
  let pk := encNat d_p.modulus
  let sk := encProd encNat encNat (d_p.modulus, d_p.totient)
  rw [cfg.corruptKeyShare_mod_eq n] at hcKey
  have hreal_eq : ProbComp.eval (lindellWordParty1RealView F cfg n pk sk cKey) =
      (ProbComp.eval (F.sampleNonzeroExp n (cfg.groupDesc n))).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n (cfg.groupDesc n))).bind fun b =>
          party1RealRaw F cfg n pk sk cKey a b := by
    simp only [lindellWordParty1RealView, party1RealRaw, pmf_norm]
  have hsim_eq : ProbComp.eval (lindellWordParty1SimView F cfg n pk sk cKey) =
      (ProbComp.eval (F.sampleNonzeroExp n (cfg.groupDesc n))).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n (cfg.groupDesc n))).bind fun b =>
          party1SimRaw F cfg n pk sk cKey a b := by
    simp only [lindellWordParty1SimView, party1SimRaw, pmf_norm]
  rw [hreal_eq, hsim_eq]
  have hreal_hop := closeTo_two_unit_draws F n (cfg.groupDesc n)
    (party1RealRaw F cfg n pk sk cKey) (party1RealBody F cfg n pk sk cKey)
    (party1RealRaw_eq_body F cfg n d_p hguard hcKey)
  have hsim_hop := (closeTo_two_unit_draws F n (cfg.groupDesc n)
    (party1SimRaw F cfg n pk sk cKey) (party1SimBody F cfg n pk sk cKey)
    (party1SimRaw_eq_body F cfg n pk sk cKey)).symm
  refine ((hreal_hop.trans (δ := (F.order (cfg.groupDesc n) : ℝ≥0∞) / cfg.blindingBound n +
      12 / 2 ^ n) ?_).trans hsim_hop).mono (le_of_eq ?_)
  · conv =>
      arg 2
      rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft (cfg.corruptKeyUnit n))]
      enter [2, x₂]
      rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft (cfg.corruptNonceUnit n))]
    peel_binds x₂ k₂
    have hcancel : ∀ a b : (ZMod (F.order (cfg.groupDesc n)))ˣ,
        (a : ZMod (F.order (cfg.groupDesc n)))⁻¹ *
          ((a * b : (ZMod (F.order (cfg.groupDesc n)))ˣ) : ZMod (F.order (cfg.groupDesc n))) =
          (b : ZMod (F.order (cfg.groupDesc n))) := fun a b => by
      rw [Units.val_mul, inv_mul_cancel_left₀ (Units.ne_zero a)]
    dsimp only [party1RealBody, party1SimBody, Equiv.coe_mulLeft, lindellJointPublicKey,
      ecdsaPublicKey, ecdsaSign]
    simp only [smul_smul, hcancel]
    apply CloseTo.map
    split_ifs with hr
    · rw [hr, ZMod.val_zero, lindellWordParty2Msg_eval_zero_r]
      exact (CloseTo.refl _).mono zero_le
    · exact closeTo_lindellWordParty2Msg_simC3 d_p n (cfg.blindingBound n) hsize
        (cfg.corruptKeyUnit n) (cfg.corruptNonceUnit n) x₂ k₂ _
        ((cfg.msg n : ℕ) : ZMod (F.order (cfg.groupDesc n))) hr hcKey
  · rw [add_comm ((2 : ℝ≥0∞) / 2 ^ n), add_assoc, add_assoc, ← ENNReal.add_div, ← ENNReal.add_div]
    norm_num

/-- Word-level semi-honest Corrupt-Party-1 asymptotic simulation step (tracked in #13744): under
`n`-bit balanced moduli satisfying `B_ρ * q + q ^ 2 ≤ N` and negligible `q / B_ρ`, with honest
Party 1 Paillier key generation (`Paillier.keyGen`) and honest key encryption (`Paillier.encrypt`)
and direct `nonceWord` output in `lindellWordParty1SimView` (no `s ≠ 0` recovery), the word-level
Corrupt-Party-1 real and simulated ensembles are `StatisticallyIndistinguishable` (hence
computationally indistinguishable via
`StatisticallyIndistinguishable.computationallyIndistinguishable`). -/
theorem lindell_party1_word_stat_indistinguishable (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F)
    (hsize : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      cfg.blindingBound n * F.order (cfg.groupDesc n) +
        (F.order (cfg.groupDesc n)) ^ 2 ≤ d_p.modulus)
    (hstat : Negligible fun n => (F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n) :
    StatisticallyIndistinguishable
      (lindellWordParty1RealEnsemble F gen cfg)
      (lindellWordParty1SimEnsemble F gen cfg) := by
  refine ⟨fun n => (F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n + 16 / 2 ^ n,
    by negligible, fun n => ?_⟩
  simp only [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne _)),
    ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, lindellWordParty1RealEnsemble, lindellWordParty1SimEnsemble, Paillier.keyGen,
    pmf_norm]
  peel_binds d_p cKey
  simpa only [← PMF.bind_pure_comp, Function.comp_def] using
    (closeTo_lindellWordParty1RealView_simView F cfg n d_p (hsize n d_p d_p_mem)
      (hguard n d_p d_p_mem) cKey_mem).map encLindellParty1WordView

end WordScheduleAndParty1

end Cslib.Crypto.Protocols.Threshold
