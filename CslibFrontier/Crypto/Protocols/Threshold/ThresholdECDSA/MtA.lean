/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative-to-Additive (`MtA`) Share Conversion and Committee Multiplication

This module formalizes fixed-instance algebraic and exact-`PMF` building blocks for the additive
secret-sharing committee layer and pairwise Multiplicative-to-Additive (`MtA`) share conversion
underlying GG20 ([GennaroGoldfeder2020]) and CGGMP21
([CanettiGennaroGoldfederMakriyannisPeled2021]) threshold ECDSA signing over `ZMod q` (remaining
computational and interactive milestones tracked in `#18284`):

1. **Shamir-to-Additive Committee Conversion (`shamirToAdditive`, `sum_shamirToAdditive`):**
   Reusing `Shamir.Polynomial.lagrangeWeightAtZero` and `Shamir.share` ([Shamir1979]), any
   authorized signing committee `S` over prime `q` converts Shamir polynomial shares into additive
   committee shares summing to the exact secret `x : ZMod q`.
2. **Ideal and Paillier-Instantiated Pairwise `MtA` (`MtAShares`, `mtaIdeal`, `mtaPaillierEval`,
   `mtaPaillierShares`):**
   - Ideal `ZMod q` additive masking sets `α = a * b + mask` and `β = -mask` (`mtaIdeal_correct`).
   - Paillier-instantiated `MtA` reuses `Paillier.oneAddPowHom`, `Paillier.oneAddPowHom_pow`,
     `Paillier.powSelfHom`, `paillierEncrypt`, and `paillierDecrypt` ([Paillier1999];
     [KatzLindell2020]): given `c_a = Enc_N(a)`, the responder (Bob) computes
     `c_b = Enc_N(mask) * c_a ^ b * r_b ^ N`, and under `N.Coprime N.totient` and the
     no-wraparound condition `a.val * b.val + maskNat < N` (ensured by `q ^ 2 + B_β ≤ N` for
     `mask : Fin B_β`), decryption recovers `α + β = a * b` in `ZMod q` (`mtaPaillier_correct`,
     holding for every `[NeZero q]`).
3. **Committee Multiplication (`MtAMatrix`, `committeeMulShare`, `sum_committeeMulShare`):**
   Given additive sharings `∑ i ∈ S, a i = A` and `∑ i ∈ S, b i = B` together with valid pairwise
   `MtA` outputs `(α_{i,j}, β_{i,j})` for distinct `i ≠ j ∈ S`, assembling
   `c_i = a_i * b_i + ∑ j ∈ S.erase i, (α_{i,j} + β_{j,i})` produces additive shares satisfying
   `∑ i ∈ S, c_i = A * B`.
4. **Fixed-Instance Exact-`PMF` Responder Privacy Steps & Unmasked-`MtA` Leakage Witnesses
   (tracked in `#18284`):**
   - Ideal `ZMod q` masking protects the responder's share `b` perfectly against the initiator
     (Alice): `Game.advantage (mtaIdealRealGame a b D) (mtaIdealSimGame D) = 0`
     (`advantage_mtaIdealPrivacy_eq_zero`).
   - Bounded integer Paillier masking (`mask ← U(Fin B_β)`) protects the responder's share `b`
     against an honest-`c_a` initiator (Alice) up to statistical smudging error (reusing
     `dist_uniformOfFintype_fin_map_add_le`):
     `Game.advantage (mtaPaillierRealGame N B_β c_a b D) (mtaPaillierSimGame N B_β D) ≤
     (a.val * b.val : ℝ≥0) / B_β ≤ (q ^ 2 : ℝ≥0) / B_β` (`advantage_mtaPaillierPrivacy_le_exact`,
     `advantage_mtaPaillierPrivacy_le`), yielding the modulus sizing bound
     `q ^ 2 * 2 ^ σ + q ^ 2 ≤ N` (`mtaPaillier_modulus_sizing_bound`).
   - Omitting the responder's blinding mask (`mask = 0`) allows an initiator holding `a ≠ 0` (and
     Paillier secret key `N.totient` in the Paillier game) to recover the responder's uniform secret
     share `b` with exact `Game.advantage = 1` in both the ideal and Paillier unmasked games
     (`advantage_mtaUnmaskedRecovery_eq_one`, `advantage_mtaPaillierUnmaskedRecovery_eq_one`).

## Scope

Fixed-instance algebraic and exact-`PMF` steps over concrete `(q, N, B_β)` with exact uniform
sampling (`PMF.uniformOfFintype`). The privacy games model responder (`b`) privacy against an
honest-`c_a` initiator (Alice). Remaining gaps toward full GG20 / CGGMP21 `MtA` security—initiator
(`a`) privacy against Bob from Paillier IND-CPA / DCR, Paillier range and well-formedness ZK proofs
(`Π^enc`, `Π^aff-g`, `Π^log*`), interactive UC composition, and word-level strict-PPT
realizations—remain open and are tracked in `#18284`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.shamirToAdditive`: Lagrange-weighted Shamir
  share conversion to additive committee shares.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.MtAShares`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdeal`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.MtAMatrix`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.committeeMulShare`: ideal pairwise `MtA` and
  committee multiplication assembly.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierEval`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierDecrypt`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierShares`: Paillier-instantiated `MtA`.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdealRealGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdealSimGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierRealGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierSimGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaUnmaskedRecoveryGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierUnmaskedRecoveryGame`: responder
  privacy and unmasked-leakage games.

## Main results

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_shamirToAdditive`: Shamir-to-additive
  committee sum equals the shared secret.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdeal_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillier_correct`: pairwise `MtA` correctness
  in `ZMod q` and via Paillier decryption.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_committeeMulShare`: committee multiplication
  theorem assembling pairwise `MtA` shares into additive shares of `A * B`.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaIdealPrivacy_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierPrivacy_le_exact`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierPrivacy_le`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillier_modulus_sizing_bound`: fixed-instance
  responder privacy steps in `Game.advantage` (`ℝ≥0`; tracked in `#18284`).
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaUnmaskedRecovery_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierUnmaskedRecovery_eq_one`:
  checked unmasked-`MtA` responder-share recovery witnesses achieving `Game.advantage = 1`.

## References

* [R. Gennaro, S. Goldfeder, *One Round Threshold ECDSA with Identifiable
  Abort*][GennaroGoldfeder2020].
* [R. Canetti, R. Gennaro, S. Goldfeder, N. Makriyannis, U. Peled, *UC Non-Interactive, Proactive,
  Threshold ECDSA with Identifiable Aborts*][CanettiGennaroGoldfederMakriyannisPeled2021].
* [A. Shamir, *How to Share a Secret*][Shamir1979].
* [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity
  Classes*][Paillier1999]; [J. Katz, Y. Lindell, *Introduction to Modern
  Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.ThresholdECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Shamir Lagrange-to-Additive Committee Conversion -/

section ShamirToAdditive

variable {q : ℕ} [Fact q.Prime] {Party : Type*}

/-- Convert Shamir secret shares `shares : Party → ZMod q` to additive shares for a signing
committee `S` by scaling each party `i ∈ S`'s share by its Lagrange interpolation weight at `0`
(`Shamir.Polynomial.lagrangeWeightAtZero`), and assigning `0` outside `S`. -/
@[expose] noncomputable def shamirToAdditive [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (S : Finset Party) (shares : Party → ZMod q)
    (i : Party) : ZMod q :=
  if hi : i ∈ S then
    Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) ⟨i, hi⟩ * shares i
  else
    0

/-- Parties outside the signing committee `S` receive additive share `0`. -/
@[simp, scoped grind =]
theorem shamirToAdditive_of_notMem [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) {S : Finset Party} {shares : Party → ZMod q}
    {i : Party} (hi : i ∉ S) :
    shamirToAdditive params S shares i = 0 := by
  simp [shamirToAdditive, hi]

/-- **Shamir-to-additive conversion correctness**: for any authorized committee `S`
(`params.threshold + 1 ≤ S.card`), the Lagrange-weighted Shamir shares sum over `S` to the exact
secret `x : ZMod q`. -/
theorem sum_shamirToAdditive [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (x : ZMod q)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    ∑ i ∈ S, shamirToAdditive params S (Shamir.share params r x) i = x := by
  rw [← Finset.sum_attach S]
  have hcongr :
      ∑ p ∈ S.attach, shamirToAdditive params S (Shamir.share params r x) p.val =
        ∑ p : S,
          Shamir.share params r x p.val *
            Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) p :=
    Finset.sum_congr rfl fun p _ => by
      simp only [shamirToAdditive, p.property, ↓reduceDIte, mul_comm]
  rw [hcongr]
  have hrec := Shamir.reconstruct_share_eq_secret params r x hS
  rwa [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec

end ShamirToAdditive

/-! ### 2. Ideal Pairwise `MtA` and Committee Multiplication -/

section IdealMtA

/-- Output pair `(α, β)` of a two-party Multiplicative-to-Additive (`MtA`) share conversion
satisfying `α + β = a * b` in `ZMod q`. -/
@[ext] structure MtAShares (q : ℕ) where
  /-- Initiator (Alice)'s additive output share `α`. -/
  alpha : ZMod q
  /-- Responder (Bob)'s additive output share `β`. -/
  beta : ZMod q

/-- Handwritten `DecidableEq` on `MtAShares` so concrete `decide` checks unfold across `module`
boundaries. -/
instance instDecidableEqMtAShares {q : ℕ} : DecidableEq (MtAShares q)
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        isTrue (by rw [ha, hb])
      else
        isFalse (fun h => hb (congrArg MtAShares.beta h))
    else
      isFalse (fun h => ha (congrArg MtAShares.alpha h))

instance instFintypeMtAShares {q : ℕ} [NeZero q] : Fintype (MtAShares q) :=
  Fintype.ofEquiv (ZMod q × ZMod q)
    { toFun := fun (a, b) => ⟨a, b⟩
      invFun := fun s => (s.alpha, s.beta)
      left_inv := fun (_, _) => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance instNonemptyMtAShares {q : ℕ} : Nonempty (MtAShares q) :=
  ⟨⟨0, 0⟩⟩

variable {q : ℕ} {Party : Type*}

/-- Ideal `ZMod q` `MtA` share conversion with additive blinding mask `mask`: initiator Alice
receives `α = a * b + mask` and responder Bob sets `β = -mask`. -/
@[expose] def mtaIdeal (a b mask : ZMod q) : MtAShares q where
  alpha := a * b + mask
  beta := -mask

/-- Projection equation for `(mtaIdeal a b mask).alpha`. -/
@[simp, scoped grind =]
theorem mtaIdeal_alpha (a b mask : ZMod q) :
    (mtaIdeal a b mask).alpha = a * b + mask := rfl

/-- Projection equation for `(mtaIdeal a b mask).beta`. -/
@[simp, scoped grind =]
theorem mtaIdeal_beta (a b mask : ZMod q) :
    (mtaIdeal a b mask).beta = -mask := rfl

/-- **Ideal pairwise `MtA` correctness**: `α + β = a * b` in `ZMod q` for every mask. -/
theorem mtaIdeal_correct (a b mask : ZMod q) :
    (mtaIdeal a b mask).alpha + (mtaIdeal a b mask).beta = a * b := by
  simp only [mtaIdeal_alpha, mtaIdeal_beta, add_neg_cancel_right]

/-- Collection of pairwise `MtA` outputs indexed by ordered party pairs `(i, j)`. -/
@[ext] structure MtAMatrix (Party : Type*) (q : ℕ) where
  /-- Pairwise `MtA` shares `(α_{i,j}, β_{i,j})` converting `a_i * b_j`. -/
  pair : Party → Party → MtAShares q

/-- Validity of a pairwise `MtA` matrix on committee `S` for input share vectors `a` and `b`:
every ordered pair of distinct parties `i ≠ j ∈ S` satisfies `α_{i,j} + β_{i,j} = a_i * b_j`. -/
@[expose] def MtAMatrix.ValidOn (S : Finset Party) (a b : Party → ZMod q)
    (m : MtAMatrix Party q) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m.pair i j).alpha + (m.pair i j).beta = a i * b j

/-- Ideal pairwise `MtA` matrix populated by `mtaIdeal` with per-pair blinding masks `masks i j`. -/
@[expose] def idealMtAMatrix (a b : Party → ZMod q) (masks : Party → Party → ZMod q) :
    MtAMatrix Party q where
  pair i j := mtaIdeal (a i) (b j) (masks i j)

/-- Projection equation for `(idealMtAMatrix a b masks).pair`. -/
@[simp, scoped grind =]
theorem idealMtAMatrix_pair (a b : Party → ZMod q) (masks : Party → Party → ZMod q)
    (i j : Party) :
    (idealMtAMatrix a b masks).pair i j = mtaIdeal (a i) (b j) (masks i j) := rfl

/-- Every ideal pairwise `MtA` matrix satisfies `ValidOn` on any committee `S`. -/
theorem idealMtAMatrix_validOn (S : Finset Party) (a b : Party → ZMod q)
    (masks : Party → Party → ZMod q) :
    (idealMtAMatrix a b masks).ValidOn S a b := fun i _ j _ _ =>
  mtaIdeal_correct (a i) (b j) (masks i j)

/-- Party `i`'s assembled additive share of `(∑ a_k) * (∑ b_l)` from pairwise `MtA` outputs:
`c_i = a_i * b_i + ∑ j ∈ S.erase i, (α_{i,j} + β_{j,i})`. -/
@[expose] def committeeMulShare [DecidableEq Party] (S : Finset Party)
    (a b : Party → ZMod q) (m : MtAMatrix Party q) (i : Party) : ZMod q :=
  a i * b i + ∑ j ∈ S.erase i, ((m.pair i j).alpha + (m.pair j i).beta)

private theorem sum_erase_swap [DecidableEq Party] {M : Type*} [AddCommMonoid M]
    (S : Finset Party) (f : Party → Party → M) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f j i = ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
  have hfilter (g : Party → M) (i : Party) :
      ∑ j ∈ S.erase i, g j = ∑ j ∈ S, if j ≠ i then g j else 0 := by
    rw [Finset.erase_eq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_sdiff, Finset.mem_singleton]
  simp_rw [hfilter (fun j => f j _), hfilter (fun j => f _ j)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h, ne_comm]

/-- **Committee Multiplication Theorem** (algebraic step after [GennaroGoldfeder2020] and
[CanettiGennaroGoldfederMakriyannisPeled2021]): given additive sharings `a` and `b` over committee
`S` and any valid pairwise `MtA` matrix `m` (`m.ValidOn S a b`), the assembled additive shares
`committeeMulShare S a b m i` sum over `S` to `(∑ i ∈ S, a i) * (∑ j ∈ S, b j)`. -/
theorem sum_committeeMulShare [DecidableEq Party] (S : Finset Party) (a b : Party → ZMod q)
    (m : MtAMatrix Party q) (hm : m.ValidOn S a b) :
    ∑ i ∈ S, committeeMulShare S a b m i = (∑ i ∈ S, a i) * (∑ j ∈ S, b j) := by
  simp only [committeeMulShare, Finset.sum_add_distrib]
  rw [sum_erase_swap S (fun i j => (m.pair i j).beta), ← Finset.sum_add_distrib]
  have hoff :
      ∑ i ∈ S,
          ((∑ j ∈ S.erase i, (m.pair i j).alpha) + ∑ j ∈ S.erase i, (m.pair i j).beta) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, a i * b j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_erase.mp hj with ⟨hji, hjS⟩
    exact hm i hi j hjS hji.symm
  rw [hoff, ← Finset.sum_add_distrib]
  have hmerge :
      ∑ i ∈ S, (a i * b i + ∑ j ∈ S.erase i, a i * b j) = ∑ i ∈ S, ∑ j ∈ S, a i * b j :=
    Finset.sum_congr rfl fun i hi => Finset.add_sum_erase S (fun j => a i * b j) hi
  rw [hmerge, Finset.sum_mul_sum]

end IdealMtA

/-! ### 3. Paillier-Instantiated `MtA` (GG20 / CGGMP21) -/

section PaillierMtA

/-- Paillier `MtA` responder ciphertext `c_b = (1 + N)^maskNat * c_a^bNat * r_b^N` in
`(ZMod (N ^ 2))ˣ` (after [GennaroGoldfeder2020]; [Paillier1999]). -/
@[expose] def mtaPaillierEval (N : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (bNat maskNat : ℕ) (r_b : (ZMod N)ˣ) : (ZMod (N ^ 2))ˣ :=
  oneAddPowHom N (.ofAdd (maskNat : ZMod N)) * c_a ^ bNat * powSelfHom N r_b

/-- Paillier `MtA` initiator decryption step: decrypt `c_b` modulo `N` with secret exponent `t` and
reduce the canonical representative modulo `q`. -/
@[expose] def mtaPaillierDecrypt (N q t : ℕ) (c_b : (ZMod (N ^ 2))ˣ) : ZMod q :=
  ((paillierDecrypt N t c_b).val : ZMod q)

/-- Full Paillier-instantiated `MtA` share pair `(α, β)` with initiator decryption modulo `q` and
responder share `β = -maskNat (mod q)`. -/
@[expose] def mtaPaillierShares (N q : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (b : ZMod q) (maskNat : ℕ) (r_b : (ZMod N)ˣ) : MtAShares q where
  alpha := mtaPaillierDecrypt N q N.totient (mtaPaillierEval N c_a b.val maskNat r_b)
  beta := -((maskNat : ℕ) : ZMod q)

/-- Projection equation for `(mtaPaillierShares N q c_a b maskNat r_b).alpha`. -/
@[simp, scoped grind =]
theorem mtaPaillierShares_alpha (N q : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (b : ZMod q) (maskNat : ℕ) (r_b : (ZMod N)ˣ) :
    (mtaPaillierShares N q c_a b maskNat r_b).alpha =
      mtaPaillierDecrypt N q N.totient (mtaPaillierEval N c_a b.val maskNat r_b) := rfl

/-- Projection equation for `(mtaPaillierShares N q c_a b maskNat r_b).beta`. -/
@[simp, scoped grind =]
theorem mtaPaillierShares_beta (N q : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (b : ZMod q) (maskNat : ℕ) (r_b : (ZMod N)ˣ) :
    (mtaPaillierShares N q c_a b maskNat r_b).beta = -((maskNat : ℕ) : ZMod q) := rfl

/-- Homomorphic ciphertext identity for `mtaPaillierEval`: when `c_a` encrypts `aNat` with unit
randomness `r_a`, `mtaPaillierEval` equals the encryption of `aNat * bNat + maskNat` with combined
randomness `r_a ^ bNat * r_b`. -/
theorem mtaPaillierEval_eq_paillier (N : ℕ) [NeZero N] (aNat : ℕ) (r_a : (ZMod N)ˣ)
    (bNat maskNat : ℕ) (r_b : (ZMod N)ˣ) :
    mtaPaillierEval N (oneAddPowHom N (.ofAdd (aNat : ZMod N)) * powSelfHom N r_a)
        bNat maskNat r_b =
      oneAddPowHom N (.ofAdd ((aNat * bNat + maskNat : ℕ) : ZMod N)) *
        powSelfHom N (r_a ^ bNat * r_b) := by
  unfold mtaPaillierEval
  rw [mul_pow, oneAddPowHom_pow, ← map_pow (powSelfHom N),
    ← mul_assoc (oneAddPowHom N (.ofAdd (maskNat : ZMod N)))
      (oneAddPowHom N (.ofAdd ((bNat : ZMod N) * (aNat : ZMod N))))
      (powSelfHom N (r_a ^ bNat)),
    mul_assoc (oneAddPowHom N (.ofAdd (maskNat : ZMod N)) *
      oneAddPowHom N (.ofAdd ((bNat : ZMod N) * (aNat : ZMod N)))),
    ← map_mul (oneAddPowHom N), ← map_mul (powSelfHom N)]
  congr 2
  change Multiplicative.ofAdd
    ((maskNat : ZMod N) + (bNat : ZMod N) * (aNat : ZMod N)) = _
  push_cast
  ring_nf

/-- Paillier decryption of `mtaPaillierEval` yields `(aNat * bNat + maskNat) mod N`. -/
theorem paillierDecrypt_mtaPaillierEval {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (aNat bNat maskNat : ℕ) {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (aNat : ZMod N))).support)
    (r_b : (ZMod N)ˣ) :
    paillierDecrypt N N.totient (mtaPaillierEval N c_a bNat maskNat r_b) =
      ((aNat * bNat + maskNat : ℕ) : ZMod N) := by
  obtain ⟨r_a, rfl⟩ := mem_support_paillierEncrypt.1 hc_a
  rw [mtaPaillierEval_eq_paillier, paillierDecrypt_oneAddPowHom_mul hcop]
  rfl

/-- Rerandomizing `mtaPaillierEval` with uniform `r_b : (ZMod N)ˣ` yields the exact distribution of
a fresh `paillierEncrypt` of `aNat * bNat + maskNat`. -/
theorem eval_mtaPaillierEval_uniform_eq_paillierEncrypt {N : ℕ} [NeZero N]
    (aNat bNat maskNat : ℕ) {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (aNat : ZMod N))).support) :
    (PMF.uniformOfFintype (ZMod N)ˣ).map (mtaPaillierEval N c_a bNat maskNat) =
      ProbComp.eval (paillierEncrypt N ((aNat * bNat + maskNat : ℕ) : ZMod N)) := by
  obtain ⟨r_a, rfl⟩ := mem_support_paillierEncrypt.1 hc_a
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (Equiv.mulLeft (r_a ^ bNat)) with r_b
  exact congrArg PMF.pure (mtaPaillierEval_eq_paillier N aNat r_a bNat maskNat r_b)

/-- **No-wraparound guard for Paillier `MtA`**: when `q ^ 2 + B_β ≤ N`, the integer plaintext
`a.val * b.val + mask.val` stays strictly below `N` for all `a, b : ZMod q` and `mask : Fin B_β`. -/
theorem mtaPaillier_no_wraparound {q N B_β : ℕ} [NeZero q] (a b : ZMod q) (mask : Fin B_β)
    (hguard : q ^ 2 + B_β ≤ N) :
    a.val * b.val + mask.val < N := by
  have hmul : a.val * b.val < q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul'' (ZMod.val_lt a) (ZMod.val_lt b)
  omega

/-- **Paillier `MtA` correctness** (fixed-instance algebraic step after [GennaroGoldfeder2020]):
under `N.Coprime N.totient`, a supported encryption `c_a` of `a.val`, and the explicit
no-wraparound condition `a.val * b.val + maskNat < N`, the decrypted initiator share `α` and
responder share `β = -maskNat` satisfy `α + β = a * b` in `ZMod q`. -/
theorem mtaPaillier_correct {q N : ℕ} [NeZero q] [NeZero N] (hcop : N.Coprime N.totient)
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) (maskNat : ℕ) (hnowrap : a.val * b.val + maskNat < N) (r_b : (ZMod N)ˣ) :
    (mtaPaillierShares N q c_a b maskNat r_b).alpha +
      (mtaPaillierShares N q c_a b maskNat r_b).beta = a * b := by
  simp only [mtaPaillierShares_alpha, mtaPaillierShares_beta, mtaPaillierDecrypt]
  rw [paillierDecrypt_mtaPaillierEval hcop a.val b.val maskNat hc_a r_b, ZMod.val_natCast,
    Nat.mod_eq_of_lt hnowrap]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_neg_cancel_right]

/-- Pairwise Paillier `MtA` matrix constructed from per-party ciphertexts `c_a`, masks, and
rerandomizers. -/
@[expose] def paillierMtAMatrix {Party : Type*} (N q : ℕ) [NeZero N]
    (c_a : Party → (ZMod (N ^ 2))ˣ) (b : Party → ZMod q)
    (masks : Party → Party → ℕ) (rands : Party → Party → (ZMod N)ˣ) : MtAMatrix Party q where
  pair i j := mtaPaillierShares N q (c_a i) (b j) (masks i j) (rands i j)

/-- A Paillier `MtA` matrix whose pairs satisfy the no-wraparound bound is `ValidOn S a b` and
therefore plugs directly into `sum_committeeMulShare`. -/
theorem paillierMtAMatrix_validOn {Party : Type*} {q N : ℕ} [NeZero q] [NeZero N]
    (hcop : N.Coprime N.totient) (S : Finset Party) (a b : Party → ZMod q)
    (c_a : Party → (ZMod (N ^ 2))ˣ) (masks : Party → Party → ℕ)
    (rands : Party → Party → (ZMod N)ˣ)
    (hc_a : ∀ i ∈ S, c_a i ∈ (ProbComp.eval (paillierEncrypt N ((a i).val : ZMod N))).support)
    (hnowrap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (a i).val * (b j).val + masks i j < N) :
    (paillierMtAMatrix N q c_a b masks rands).ValidOn S a b := fun i hi j hj hne =>
  mtaPaillier_correct hcop (hc_a i hi) (b j) (masks i j) (hnowrap i hi j hj hne) (rands i j)

end PaillierMtA

/-! ### 4. Responder Privacy Steps (`Game.advantage : ℝ≥0`) and Unmasked Leakage Witnesses -/

section MtAPrivacy

variable {q : ℕ}

/-- Real distribution of initiator Alice's additive share `α = a * b + mask` in ideal `ZMod q`
`MtA` when responder Bob draws uniform `mask ← U(ZMod q)`. -/
@[expose] noncomputable def mtaIdealRealView [NeZero q] (a b : ZMod q) : PMF (ZMod q) :=
  (PMF.uniformOfFintype (ZMod q)).map fun mask => (mtaIdeal a b mask).alpha

/-- Real distinguishing game for responder (`b`) privacy in ideal `ZMod q` `MtA` against an
initiator distinguisher `D`. -/
@[expose] noncomputable def mtaIdealRealGame [NeZero q] (a b : ZMod q) (D : ZMod q → Game) : Game :=
  (mtaIdealRealView a b).bind D

/-- Ideal simulated distinguishing game for responder (`b`) privacy in ideal `ZMod q` `MtA` against
an initiator distinguisher `D` (uniform share on `ZMod q`, independent of `b`). -/
@[expose] noncomputable def mtaIdealSimGame [NeZero q] (D : ZMod q → Game) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind D

/-- Fixed-instance exact-`PMF` step toward responder privacy in ideal `ZMod q` `MtA` (tracked in
`#18284`): with uniform blinding `mask ← U(ZMod q)`, initiator Alice's received share
`α = a * b + mask` is exact uniform over `ZMod q`, independent of responder Bob's secret `b`. -/
theorem mtaIdealRealView_eq_uniform [NeZero q] (a b : ZMod q) :
    mtaIdealRealView a b = PMF.uniformOfFintype (ZMod q) := by
  simpa only [mtaIdealRealView, mtaIdeal_alpha] using
    PMF.uniformOfFintype_map_add_left (a * b)

/-- Fixed-instance exact-`PMF` step toward ideal `ZMod q` `MtA` responder privacy (after
[GennaroGoldfeder2020]; tracked in `#18284`): for any fixed initiator share `a` and responder share
`b`, every initiator distinguisher `D` has exact `Game.advantage = 0` between `mtaIdealRealGame`
and `mtaIdealSimGame`. Initiator (`a`) privacy against Bob relies on Paillier IND-CPA/DCR and
remains open in `#18284`. -/
theorem advantage_mtaIdealPrivacy_eq_zero [NeZero q] (a b : ZMod q) (D : ZMod q → Game) :
    Game.advantage (mtaIdealRealGame a b D) (mtaIdealSimGame D) = 0 := by
  rw [mtaIdealRealGame, mtaIdealSimGame, mtaIdealRealView_eq_uniform]
  exact Game.advantage_self _

/-- Real responder ciphertext distribution `c_b` in Paillier `MtA` with `mask ← U(Fin B_β)` and
rerandomization unit `r_b ← U((ZMod N)ˣ)`. -/
@[expose] noncomputable def mtaPaillierRealCiphertext (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (c_a : (ZMod (N ^ 2))ˣ) (b : ZMod q) : PMF (ZMod (N ^ 2))ˣ :=
  (PMF.uniformOfFintype (Fin B_β)).bind fun mask =>
    (PMF.uniformOfFintype (ZMod N)ˣ).map (mtaPaillierEval N c_a b.val mask.val)

/-- Simulated responder ciphertext distribution: fresh Paillier encryption of uniform
`mask ← U(Fin B_β)` modulo `N`, independent of responder Bob's secret `b`. -/
@[expose] noncomputable def mtaPaillierSimCiphertext (N B_β : ℕ) [NeZero N] [NeZero B_β] :
    PMF (ZMod (N ^ 2))ˣ :=
  (PMF.uniformOfFintype (Fin B_β)).bind fun mask =>
    ProbComp.eval (paillierEncrypt N (mask.val : ZMod N))

/-- Real distinguishing game for responder (`b`) privacy in Paillier `MtA` against an honest-`c_a`
initiator distinguisher `D`. -/
@[expose] noncomputable def mtaPaillierRealGame (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (c_a : (ZMod (N ^ 2))ˣ) (b : ZMod q) (D : (ZMod (N ^ 2))ˣ → Game) : Game :=
  (mtaPaillierRealCiphertext N B_β c_a b).bind D

/-- Ideal simulated distinguishing game for responder (`b`) privacy in Paillier `MtA` against an
initiator distinguisher `D`. -/
@[expose] noncomputable def mtaPaillierSimGame (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (D : (ZMod (N ^ 2))ˣ → Game) : Game :=
  (mtaPaillierSimCiphertext N B_β).bind D

private theorem dist_mtaPaillierRealCiphertext_simCiphertext_le (N B_β : ℕ) [NeZero N] [NeZero B_β]
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) :
    dist (mtaPaillierRealCiphertext N B_β c_a b) (mtaPaillierSimCiphertext N B_β) ≤
      (a.val * b.val : ℝ) / B_β := by
  have hreal : mtaPaillierRealCiphertext N B_β c_a b =
      ((PMF.uniformOfFintype (Fin B_β)).map fun mask =>
        ((mask.val + a.val * b.val : ℕ) : ZMod N)).bind
        fun m => ProbComp.eval (paillierEncrypt N m) := by
    rw [mtaPaillierRealCiphertext, PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin B_β))) (funext fun mask => ?_)
    simpa only [Function.comp_apply, Nat.add_comm] using
      eval_mtaPaillierEval_uniform_eq_paillierEncrypt a.val b.val mask.val hc_a
  have hsim : mtaPaillierSimCiphertext N B_β =
      ((PMF.uniformOfFintype (Fin B_β)).map fun mask => (mask.val : ZMod N)).bind
        fun m => ProbComp.eval (paillierEncrypt N m) := by
    rw [mtaPaillierSimCiphertext, PMF.bind_map]
    rfl
  rw [hreal, hsim]
  simpa only [Nat.cast_mul] using (dist_bind_le _ _ _).trans
    (dist_uniformOfFintype_fin_map_add_le B_β (a.val * b.val) (fun n => (n : ZMod N)))

/-- Fixed-instance exact-`PMF` step toward Paillier `MtA` responder (`b`) privacy against an
honest-`c_a` initiator (Alice), after [GennaroGoldfeder2020] and
[CanettiGennaroGoldfederMakriyannisPeled2021] (tracked in `#18284`): every initiator distinguisher
`D` has canonical `Game.advantage` at most `(a.val * b.val : ℝ≥0) / B_β`. Initiator (`a`) privacy
against Bob from Paillier IND-CPA/DCR, range/well-formedness ZK proofs, and PPT realizations remain
open in `#18284`. -/
theorem advantage_mtaPaillierPrivacy_le_exact (N B_β : ℕ) [NeZero N] [NeZero B_β]
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) (D : (ZMod (N ^ 2))ˣ → Game) :
    Game.advantage (mtaPaillierRealGame N B_β c_a b D) (mtaPaillierSimGame N B_β D) ≤
      ((a.val * b.val : ℝ≥0) / B_β) := by
  have hdist :
      dist (mtaPaillierRealCiphertext N B_β c_a b) (mtaPaillierSimCiphertext N B_β) ≤
        (((a.val * b.val : ℝ≥0) / B_β : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast] using
      dist_mtaPaillierRealCiphertext_simCiphertext_le N B_β hc_a b
  exact Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le hdist) D

/-- Fixed-instance exact-`PMF` step toward Paillier `MtA` responder (`b`) privacy against an
honest-`c_a` initiator (Alice), uniform in `(a, b)` (tracked in `#18284`): for any `[NeZero q]`,
every initiator distinguisher `D` has canonical `Game.advantage` at most `(q ^ 2 : ℝ≥0) / B_β`.
Initiator (`a`) privacy against Bob from Paillier IND-CPA/DCR and full ZK/UC/PPT realization remain
open in `#18284`. -/
theorem advantage_mtaPaillierPrivacy_le [NeZero q] (N B_β : ℕ) [NeZero N] [NeZero B_β]
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) (D : (ZMod (N ^ 2))ˣ → Game) :
    Game.advantage (mtaPaillierRealGame N B_β c_a b D) (mtaPaillierSimGame N B_β D) ≤
      ((q ^ 2 : ℝ≥0) / B_β) := by
  refine (advantage_mtaPaillierPrivacy_le_exact N B_β hc_a b D).trans ?_
  have hmul : a.val * b.val ≤ q ^ 2 := by
    rw [sq]
    exact (Nat.mul_lt_mul'' (ZMod.val_lt a) (ZMod.val_lt b)).le
  exact div_le_div_of_nonneg_right (by exact_mod_cast hmul) zero_le

/-- Modulus sizing corollary for Paillier `MtA`: combining the no-wraparound guard
`q ^ 2 + B_β ≤ N` with statistical privacy `(q ^ 2 : ℝ≥0) / B_β ≤ 1 / 2 ^ σ` forces
`q ^ 2 * 2 ^ σ + q ^ 2 ≤ N`. -/
theorem mtaPaillier_modulus_sizing_bound {q N B_β σ : ℕ} [NeZero B_β]
    (hguard : q ^ 2 + B_β ≤ N) (hstat : ((q ^ 2 : ℝ≥0) / B_β) ≤ 1 / (2 ^ σ : ℝ≥0)) :
    q ^ 2 * 2 ^ σ + q ^ 2 ≤ N := by
  have hstatR : ((q ^ 2 : ℕ) : ℝ) / (B_β : ℝ) ≤ 1 / ((2 ^ σ : ℕ) : ℝ) := by
    have := NNReal.coe_le_coe.mpr hstat
    simpa only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one,
      NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat] using this
  have hBpos : (0 : ℝ) < B_β := Nat.cast_pos.mpr (NeZero.pos B_β)
  have h2pos : (0 : ℝ) < ((2 ^ σ : ℕ) : ℝ) := by positivity
  have hBge : ((q ^ 2 : ℕ) : ℝ) * ((2 ^ σ : ℕ) : ℝ) ≤ (B_β : ℝ) := by
    rw [div_le_div_iff₀ hBpos h2pos] at hstatR
    linarith
  have hBnat : q ^ 2 * 2 ^ σ ≤ B_β := by exact_mod_cast hBge
  omega

/-- Deterministic unmasked-`MtA` responder-share recovery attacker for initiator Alice: given her
share `a` and unmasked received value `α = a * b`, recovers responder Bob's share `b = a⁻¹ * α`. -/
@[expose] def mtaUnmaskedRecover (a α : ZMod q) : ZMod q :=
  a⁻¹ * α

/-- Exact algebraic recovery of responder Bob's share `b` by initiator Alice when `mask = 0` and
`a ≠ 0`. -/
theorem mtaUnmaskedRecover_eq [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0) (b : ZMod q) :
    mtaUnmaskedRecover a (mtaIdeal a b 0).alpha = b := by
  simp only [mtaUnmaskedRecover, mtaIdeal_alpha, add_zero, inv_mul_cancel_left₀ ha]

/-- Responder-share recovery game for unmasked ideal `MtA` (`mask = 0`): for fixed initiator share
`a`, samples uniform responder share `b ← U(ZMod q)`, gives `(a, (mtaIdeal a b 0).alpha)` to
initiator adversary `A`, and outputs `true` iff `A` recovers `b`. -/
@[expose] noncomputable def mtaUnmaskedRecoveryGame [NeZero q] (a : ZMod q)
    (A : ZMod q → ZMod q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun b =>
    (A a (mtaIdeal a b 0).alpha).map fun b' => decide (b' = b)

/-- **Unmasked ideal `MtA` leakage witness (`Game.advantage = 1`)**: when responder Bob omits the
blinding mask (`mask = 0`) and initiator Alice holds `a ≠ 0`, `mtaUnmaskedRecover` recovers Bob's
uniform secret share `b` with exact `Game.advantage = 1`, contrasting directly with
`advantage_mtaIdealPrivacy_eq_zero`. -/
theorem advantage_mtaUnmaskedRecovery_eq_one [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0) :
    Game.advantage
      (mtaUnmaskedRecoveryGame a (fun a α => PMF.pure (mtaUnmaskedRecover a α)))
      (PMF.pure false) = 1 := by
  have hgame :
      mtaUnmaskedRecoveryGame a (fun a α => PMF.pure (mtaUnmaskedRecover a α)) =
        PMF.pure true := by
    simp only [mtaUnmaskedRecoveryGame, PMF.pure_map, mtaUnmaskedRecover_eq ha, decide_true,
      PMF.bind_const]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- Responder-share recovery game for unmasked Paillier `MtA` (`maskNat = 0`): for fixed initiator
share `a` and supported encryption `c_a` of `a.val`, samples uniform responder share
`b ← U(ZMod q)` and rerandomizer `r_b ← U((ZMod N)ˣ)`, computes unmasked responder ciphertext
`c_b = mtaPaillierEval N c_a b.val 0 r_b`, and outputs `true` iff initiator adversary `A` (who holds
`a` and Paillier decryption key `N.totient`) recovers `b`. -/
@[expose] noncomputable def mtaPaillierUnmaskedRecoveryGame [NeZero q] (N : ℕ) [NeZero N]
    (a : ZMod q) (c_a : (ZMod (N ^ 2))ˣ) (A : ZMod q → (ZMod (N ^ 2))ˣ → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun b =>
    (PMF.uniformOfFintype (ZMod N)ˣ).bind fun r_b =>
      (A a (mtaPaillierEval N c_a b.val 0 r_b)).map fun b' => decide (b' = b)

/-- **Unmasked Paillier `MtA` leakage witness (`Game.advantage = 1`)**: when responder Bob omits
blinding (`maskNat = 0`), `q ^ 2 ≤ N`, `N.Coprime N.totient`, and initiator Alice holds `a ≠ 0`
with supported `c_a` and secret key `N.totient`, decrypting `c_b` and multiplying by `a⁻¹` recovers
Bob's uniform secret share `b` with exact `Game.advantage = 1`, contrasting directly with
`advantage_mtaPaillierPrivacy_le`. -/
theorem advantage_mtaPaillierUnmaskedRecovery_eq_one [Fact q.Prime] {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) (hN : q ^ 2 ≤ N) {a : ZMod q} (ha : a ≠ 0)
    {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support) :
    Game.advantage
      (mtaPaillierUnmaskedRecoveryGame N a c_a fun a c_b =>
        PMF.pure (mtaUnmaskedRecover a (mtaPaillierDecrypt N q N.totient c_b)))
      (PMF.pure false) = 1 := by
  have hgame :
      mtaPaillierUnmaskedRecoveryGame N a c_a
          (fun a c_b => PMF.pure (mtaUnmaskedRecover a (mtaPaillierDecrypt N q N.totient c_b))) =
        PMF.pure true := by
    unfold mtaPaillierUnmaskedRecoveryGame
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun b _ => ?_).trans
      (PMF.bind_const _ _)
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r_b _ => ?_).trans
      (PMF.bind_const _ _)
    have hnowrap : a.val * b.val + 0 < N := by
      have hmul : a.val * b.val < q ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul'' (ZMod.val_lt a) (ZMod.val_lt b)
      omega
    have hcorr := mtaPaillier_correct hcop hc_a b 0 hnowrap r_b
    simp only [mtaPaillierShares_alpha, mtaPaillierShares_beta, Nat.cast_zero, neg_zero,
      add_zero] at hcorr
    simp only [PMF.pure_map, mtaUnmaskedRecover, hcorr, inv_mul_cancel_left₀ ha, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end MtAPrivacy

/-! ### 5. Concrete Paillier Wraparound Boundary Check -/

/-- Boundary check (`q = 11`, `N = 59 * 61 = 3599`, `B_β = 3000`): violating the no-wraparound
guard (`9 * 10 + 3550 = 3640 ≥ 3599`) breaks `α + β = a * b`, whereas staying below `N`
(`maskNat = 2500`) preserves correctness with non-trivial smudging bound `11 ^ 2 / 3000 < 1`. -/
private example :
    let a : ZMod 11 := 9
    let b : ZMod 11 := 10
    let c_a : (ZMod (3599 ^ 2))ˣ :=
      oneAddPowHom 3599 (.ofAdd (a.val : ZMod 3599)) * powSelfHom 3599 1
    ((mtaPaillierShares 3599 11 c_a b 3550 1).alpha +
      (mtaPaillierShares 3599 11 c_a b 3550 1).beta ≠ a * b) ∧
    ((mtaPaillierShares 3599 11 c_a b 2500 1).alpha +
      (mtaPaillierShares 3599 11 c_a b 2500 1).beta = a * b) ∧
    (((11 ^ 2 : ℝ≥0) / (3000 : ℝ≥0)) < 1) := by
  intro a b c_a
  have hcop : (3599 : ℕ).Coprime (3599 : ℕ).totient := by
    have h : (3599 : ℕ) = 59 * 61 := by decide
    rw [h]
    exact Paillier.coprime_totient (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt 3599 (a.val : ZMod 3599))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  refine ⟨?_, mtaPaillier_correct hcop hc_a b 2500 (by decide) 1, ?_⟩
  · simp only [mtaPaillierShares_alpha, mtaPaillierShares_beta, mtaPaillierDecrypt]
    rw [paillierDecrypt_mtaPaillierEval hcop a.val b.val 3550 hc_a 1]
    decide
  · rw [← NNReal.coe_lt_coe]
    push_cast
    linarith

end Cslib.Crypto.Protocols.Threshold.ThresholdECDSA
