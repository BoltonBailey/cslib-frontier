/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Round Collective Bootstrapping for Threshold RLWE

One-round collective bootstrapping (distributed modulus refresh) for `n`-party additive threshold
RLWE, lifting a noisy low-modulus ciphertext `ct : Ciphertext d q` to a high-modulus ciphertext
`Ciphertext d Q` under additive secret shares `s_share : Fin n → Negacyclic (ZMod q) d` and target
shares `s'_share : Fin n → Negacyclic (ZMod Q) d` (supporting both self-refresh and simultaneous
key-switching) without homomorphic modular reduction (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012]).

1. **Generic `η`-scaled refresh** (`refreshShare0`, `refreshShare1`, `refreshCombine`,
   `refreshNoiseBound`, `refresh_phase_and_noise_le`, `refresh_ckks_slot_error_le`): each party
   simultaneously emits in one round a mod-`q` share masking `partialScaled η ct (s_share i) (e₀ i)`
   with an integer polynomial `u i` modulo `q` and a mod-`Q` share
   `a' * s'_share i - u i + η • e₁ i` modulo `Q`. When
   `2 * (B_v + n * B_u + n * η * B₀) < q` (which implies `q > 0`, so `centerLiftPoly` maps into
   `(-q / 2, q / 2]` without wrap-around), `∑ i, u i` cancels identically in `ℤ`, preserving the
   phase modulo `η` (for BGV at `η = t`) and bounding the slot-local canonical-embedding error (for
   CKKS at `η = 1`).
2. **Exact-modulus BFV refresh** (`bfvRefreshShare0`, `bfvRefreshShare1`, `bfvRefreshCombine`,
   `bfvRefreshNoiseBound`, `bfvRefresh_phase_and_noise_le`, `bfvRefresh_decrypt_eq`): each party
   samples a plaintext mask `u i : Negacyclic (ZMod t) d` (avoiding `B_u` blowup) and simultaneously
   emits its mod-`q` and mod-`Q` shares in one round. Combining via `bfvDecrypt` recovers
   `m + ∑ i, u i` modulo `t` whenever
   `2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q` (where `n * (q % t)` accounts
   for BFV scaling-remainder carries from the `n` mask shares when `t ∤ q`). Re-encrypting under
   `Q` resets the output noise bound to `n * B₁ + n * (Q % t)`, completely independent of `B_e`,
   `B₀`, and `q` (and `n * B₁` when `t ∣ Q`).
3. **Statistical simulation of mod-`q` shares without plaintext input** (`RefreshModQView`,
   `refreshModQRealView`, `refreshModQSimView`, `refreshModQView_closeTo_of_ne_univ`,
   `bfvRefreshModQRealView`, `bfvRefreshModQSimView`, `bfvRefreshModQView_closeTo_of_ne_univ`): for
   any proper corrupt coalition `C ≠ Finset.univ`, exposes the corrupt parties' secret shares and
   randomness `(s_i, u_i, e₀_i)_{i ∈ C}` alongside all `n` mod-`q` shares `(h₀_i)_{i ∈ Fin n}`
   (without the accompanying mod-`Q` shares), pivots on `canonicalHonest C hC`, and simulates
   without receiving `s`, `v`, `m`, or `e`.

## Scope

This module formalizes deterministic correctness and unconditional statistical simulation (with
explicit `ℝ≥0` bounds) of the mod-`q` share component for 1-round collective modulus refresh over
`Negacyclic (ZMod q) d → Negacyclic (ZMod Q) d`. The mod-`q` (`refreshShare0`)
and mod-`Q` (`refreshShare1`) shares are sent simultaneously in a single round (not in two
sequential rounds). For `refreshModQRealView` and `bfvRefreshModQRealView`, the module does not call
the unexposed `ThresholdFHE.Simulation.additiveReal` directly because it exposes the corrupt
parties' masking and smudging coins `(u_i, e₀_i)` and its simulators `refreshModQSimView` and
`bfvRefreshModQSimView` take only `ct` (with no plaintext input); it reuses `canonicalHonest`,
`canonicalHonest_mem_sdiff`, `ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase`,
`piFintype_finset_eq_bind_erase`, `polySmudging_closeTo`, and `polySmudging_sub_closeTo`. All
`PMF`-valued views are `noncomputable`; the algebraic share and combine definitions are computable,
without memoizing repeated sum evaluations.

Computational RLWE security of the accompanying mod-`Q` shares `h₁_i = a' * s'_i - u_i + η • e₁_i`,
joint `(h₀, h₁)` transcript privacy, active/malicious security, multi-party setup/CRS generation for
`a'`, and single-party homomorphic bootstrapping are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.refreshShare0`: mod-`q` share component of `η`-scaled 1-round
  refresh, `partialScaled η ct s_i e₀_i - castPoly u_i` modulo `q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshShare1`: accompanying mod-`Q` share component of `η`-scaled
  1-round refresh, `a' * s'_i - castPoly u_i + castPoly (η • e₁_i)` modulo `Q` (sent simultaneously
  with `refreshShare0`).
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshCombine`: combines mod-`q` shares via `centerLiftPoly`
  (into `(-q / 2, q / 2]` for `q > 0`) and adds the accompanying mod-`Q` shares into
  `Ciphertext d Q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshNoiseBound`: computable `ℓ_∞` noise bound
  `B_v + η * (n * (B₁ + B₀))` for `refreshCombine`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshShare0`: BFV mod-`q` share component masking
  `partialScaled 1` by `delta q t • plainLift u_i` modulo `q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshShare1`: accompanying BFV mod-`Q` share component
  encrypting `-delta Q t • plainLift u_i + e₁_i` under `(a', s'_i)` modulo `Q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshCombine`: combines BFV mod-`q` shares with `bfvDecrypt`
  and re-encodes at modulus `Q` plus the sum of the accompanying mod-`Q` shares.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshNoiseBound`: computable `ℓ_∞` noise bound
  `n * B₁ + n * (Q % t)` for `bfvRefreshCombine`, independent of `B_e`, `B₀`, and `q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.RefreshModQView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQRealViewWith`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQSimViewWith`: parameterized mod-`q` share adversary
  view and real/simulated view constructors over arbitrary mask distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQRealView`: real mod-`q` view for `η`-scaled refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQSimView`: simulated mod-`q` view for `η`-scaled refresh
  pivoting on `canonicalHonest C hC` (given only `ct`, without `s` or `v`).
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshModQRealView`: real mod-`q` view for BFV refresh with
  uniform plaintext masks in `Negacyclic (ZMod t) d`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshModQSimView`: simulated mod-`q` view for BFV refresh
  pivoting on `canonicalHonest C hC` (given only `ct`, without `s`, `m`, or `e`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.refresh_phase_and_noise_le`: phase identity, modulo-`η` phase
  preservation, and `ℓ_∞` noise bound `refreshNoiseBound η n B_v B₀ B₁` for `refreshCombine`.
* `Cslib.Crypto.RLWE.ThresholdFHE.refresh_ckks_slot_error_le`: slot-local CKKS canonical-embedding
  error bound `B_err + d * (n * (B₁ + B₀))` at `η = 1` for a fixed slot `j : Fin (d / 2)` relative
  to a complex reference `w : ℂ`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefresh_phase_and_noise_le`: BFV `PhaseRel` invariant and
  `ℓ_∞` noise bound `bfvRefreshNoiseBound t Q n B₁` for `bfvRefreshCombine`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefresh_decrypt_eq`: exact `BFV.decrypt t s'` recovery for
  `bfvRefreshCombine` under `PhaseRel` and both the `q` and `Q` decryption thresholds.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQRow_closeTo_of_inner`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQPivot_closeTo_of_phase`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshModQPivot_closeTo_of_phase`: fixed-non-pivot-share
  single-query row lifting and honest-pivot `CloseTo` bounds shared by single-query and multi-query
  mod-`q` refresh simulation.
* `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQView_closeTo_of_ne_univ`: step bounding the mod-`q`
  share view (without mod-`Q` shares) within `(d * B_v) / (2 * B_u + 1)` (in `ℝ≥0`) against
  any proper corrupt coalition `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshModQView_closeTo_of_ne_univ`: step bounding the BFV
  mod-`q` share view (without mod-`Q` shares) within
  `(d * (B_e + q % t)) / (2 * B₀ + 1)` (in `ℝ≥0`) against any `C ≠ Finset.univ`.

## References

Background references only.

* [Gilad Asharov, Abhishek Jain, Adriana López-Alt, Eran Tromer, Vinod Vaikuntanathan, and Daniel
  Wichs, *Multiparty Computation with Low Communication, Computation and Interaction via Threshold
  FHE*, Advances in Cryptology -- EUROCRYPT 2012, Lecture Notes in Computer Science, vol. 7237,
  pp. 483--501, Springer, 2012][AsharovJainLopezAltTromerVaikuntanathanWichs2012].
* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014][BrakerskiGentryVaikuntanathan2014].
* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKS (embedInt norm_embedInt_le)
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### Generic `η`-Scaled 1-Round Collective Refresh -/

/-- Mod-`q` share component of `η`-scaled 1-round collective refresh (sent simultaneously with
`refreshShare1`): masks `partialScaled η ct s_i e₀_i` by the integer polynomial `u_i` modulo `q`. -/
@[expose] def refreshShare0 {d q : ℕ} (η : ℕ) (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (u_i e₀_i : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  partialScaled (η : ℤ) ct s_i e₀_i - castPoly u_i

/-- Mod-`Q` share component of `η`-scaled 1-round collective refresh (sent simultaneously with
`refreshShare0`): embeds `-u_i + η • e₁_i` under the fresh common mask `a'` and target share `s'_i`
modulo `Q`. -/
@[expose] def refreshShare1 {d Q : ℕ} (η : ℕ) (a' s'_i : Negacyclic (ZMod Q) d)
    (u_i e₁_i : Negacyclic ℤ d) : Negacyclic (ZMod Q) d :=
  a' * s'_i - castPoly u_i + castPoly ((η : ℤ) • e₁_i)

/-- Combiner for `η`-scaled 1-round collective refresh: combines mod-`q` shares via
`centerLiftPoly` (yielding integers in `(-q / 2, q / 2]` when `q > 0`) and adds the `n`
accompanying mod-`Q` shares to form a refreshed ciphertext in `Ciphertext d Q`. -/
@[expose] def refreshCombine {d q Q n : ℕ} (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    Ciphertext d Q where
  mask := a'
  body := castPoly (centerLiftPoly (combine Finset.univ ct h₀)) + ∑ i : Fin n, h₁ i

/-- Computable worst-case `ℓ_∞` noise bound `B_v + η * (n * (B₁ + B₀))` after `refreshCombine`. -/
@[expose] def refreshNoiseBound (η n B_v B₀ B₁ : ℕ) : ℕ :=
  B_v + η * (n * (B₁ + B₀))

/-- Exact integer mask cancellation, phase preservation modulo `η`, and `ℓ_∞` noise bound for
`η`-scaled 1-round collective refresh whenever `2 * (B_v + n * B_u + n * η * B₀) < q` (note this
implies `q > 0`, so `centerLiftPoly` does not wrap modulo `q`). -/
theorem refresh_phase_and_noise_le {d q Q n η B_v B_u B₀ B₁ : ℕ}
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (v : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v)
    (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (hu : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ))
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hwrap : 2 * (B_v + n * B_u + n * η * B₀) < q) :
    ∃ e_rf : Negacyclic ℤ d,
      let v' := v + (η : ℤ) • e_rf
      (refreshCombine ct a' (fun i => refreshShare0 η ct (s_share i) (u i) (e₀ i))
        (fun i => refreshShare1 η a' (s'_share i) (u i) (e₁ i))).phase s' = castPoly v' ∧
      castPoly (q := η) v' = castPoly (q := η) v ∧
      (∀ k : Fin d, |e_rf.coeffs k| ≤ ((n * (B₁ + B₀) : ℕ) : ℤ)) ∧
      (∀ k : Fin d, |v'.coeffs k| ≤ (refreshNoiseBound η n B_v B₀ B₁ : ℤ)) := by
  have hcomb0 : combine Finset.univ ct (fun i => refreshShare0 η ct (s_share i) (u i) (e₀ i)) =
      castPoly (v + ∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i) := by
    have hps := combine_scaled_eq Finset.univ (η : ℤ) s s_share hs ct e₀
    simp only [combine, refreshShare0, Finset.sum_sub_distrib, ← map_sum] at hps ⊢
    rw [show ct.body - (∑ i, partialScaled (η : ℤ) ct (s_share i) (e₀ i) - castPoly (∑ i, u i)) =
        (ct.body - ∑ i, partialScaled (η : ℤ) ct (s_share i) (e₀ i)) + castPoly (∑ i, u i) by abel,
      hps, hphase]
    simp only [map_sub, map_add]
    abel
  have hcl : centerLiftPoly (combine Finset.univ ct
      (fun i => refreshShare0 η ct (s_share i) (u i) (e₀ i))) =
      v + ∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i := by
    rw [hcomb0]
    refine centerLiftPoly_castPoly_eq fun k => ?_
    have hsu : |(∑ i : Fin n, u i).coeffs k| ≤ (n : ℤ) * B_u := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ u k (fun i _ => hu i k)
    have hse : |(∑ i : Fin n, e₀ i).coeffs k| ≤ (n : ℤ) * B₀ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ e₀ k (fun i _ => he₀ i k)
    have hsm : |((η : ℤ) • ∑ i : Fin n, e₀ i).coeffs k| ≤ ((n * η * B₀ : ℕ) : ℤ) := by
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast,
        Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left hse (Nat.cast_nonneg η : (0 : ℤ) ≤ η)]
    have hsub := abs_sub ((v + ∑ i, u i).coeffs k) (((η : ℤ) • ∑ i, e₀ i).coeffs k)
    have hadd := abs_add_le (v.coeffs k) ((∑ i, u i).coeffs k)
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply] at hsub ⊢
    have hq' : (2 : ℤ) * (B_v + n * B_u + ((n * η * B₀ : ℕ) : ℤ)) < q := by exact_mod_cast hwrap
    linarith [hv k]
  have hpair : ∀ i : Fin n, ∀ r : Fin d, |(e₁ i - e₀ i).coeffs r| ≤ ((B₁ + B₀ : ℕ) : ℤ) :=
    fun i r => by
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
      linarith [abs_sub ((e₁ i).coeffs r) ((e₀ i).coeffs r), he₁ i r, he₀ i r]
  have hsum (k : Fin d) :
      |(∑ i : Fin n, (e₁ i - e₀ i)).coeffs k| ≤ (n : ℤ) * ((B₁ + B₀ : ℕ) : ℤ) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Negacyclic.abs_sum_coeffs_le Finset.univ (fun i => e₁ i - e₀ i) k (fun i _ => hpair i k)
  refine ⟨∑ i : Fin n, (e₁ i - e₀ i), ?_, ?_, fun k => (hsum k).trans_eq (Nat.cast_mul _ _).symm,
    fun k => ?_⟩
  · simp only [refreshCombine, Ciphertext.phase, hcl, refreshShare1, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hs', ← map_sum, ← Finset.smul_sum, smul_sub,
      map_add, map_sub]
    abel
  · ext k
    simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, refreshNoiseBound, Nat.cast_add, Nat.cast_mul]
    have hsm : |(η : ℤ) * (∑ i, (e₁ i - e₀ i)).coeffs k| ≤ (η : ℤ) * (n * (B₁ + B₀)) := by
      rw [abs_mul, Nat.abs_cast]
      simpa [Nat.cast_add, Nat.cast_mul] using
        mul_le_mul_of_nonneg_left (hsum k) (Nat.cast_nonneg η : (0 : ℤ) ≤ η)
    linarith [abs_add_le (v.coeffs k) ((η : ℤ) * (∑ i, (e₁ i - e₀ i)).coeffs k), hv k]

/-- Slot-local CKKS canonical-embedding error bound for `refreshCombine` at `η = 1`: for a fixed
slot `j : Fin (d / 2)` and complex reference `w : ℂ` satisfying `‖embedInt hd v j - w‖ ≤ B_err`,
the refreshed ciphertext phase `v'` satisfies
`‖embedInt hd v' j - w‖ ≤ B_err + d * n * (B₁ + B₀)`. -/
theorem refresh_ckks_slot_error_le {d q Q n B_v B_u B₀ B₁ : ℕ} (hd : d ≠ 0)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (v : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (B_err : ℝ) (w : ℂ)
    (hphase : ct.phase s = castPoly v)
    (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (hu : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ))
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hwrap : 2 * (B_v + n * B_u + n * B₀) < q)
    (j : Fin (d / 2)) (herr : ‖embedInt hd v j - w‖ ≤ B_err) :
    ∃ v' : Negacyclic ℤ d,
      (refreshCombine ct a' (fun i => refreshShare0 1 ct (s_share i) (u i) (e₀ i))
        (fun i => refreshShare1 1 a' (s'_share i) (u i) (e₁ i))).phase s' = castPoly v' ∧
      ‖embedInt hd v' j - w‖ ≤ B_err + (d : ℝ) * (n * (B₁ + B₀) : ℕ) := by
  obtain ⟨e_rf, hph, _, herf, _⟩ := refresh_phase_and_noise_le (η := 1) s s_share hs s' s'_share
    hs' ct a' v u e₀ e₁ hphase hv hu he₀ he₁ (by simpa only [mul_one] using hwrap)
  refine ⟨v + (1 : ℤ) • e_rf, hph, ?_⟩
  have hn : ‖embedInt hd e_rf j‖ ≤ (d : ℝ) * (n * (B₁ + B₀) : ℕ) :=
    norm_embedInt_le hd e_rf (fun k => by exact_mod_cast herf k) j
  have heq : embedInt hd (v + (1 : ℤ) • e_rf) j - w =
      (embedInt hd v j - w) + embedInt hd e_rf j := by
    rw [one_smul, map_add, Pi.add_apply]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add herr hn)

/-! ### Exact-Modulus BFV 1-Round Collective Refresh -/

/-- BFV mod-`q` share component (sent simultaneously with `bfvRefreshShare1`): masks
`partialScaled 1 ct s_i e₀_i` by `delta q t • plainLift u_i` modulo `q` using a plaintext mask
`u_i : Negacyclic (ZMod t) d`. -/
@[expose] def bfvRefreshShare0 {d q : ℕ} (t : ℕ) (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (u_i : Negacyclic (ZMod t) d) (e₀_i : Negacyclic ℤ d) :
    Negacyclic (ZMod q) d :=
  refreshShare0 1 ct s_i ((BFV.delta q t : ℤ) • BFV.plainLift u_i) e₀_i

/-- BFV mod-`Q` share component (sent simultaneously with `bfvRefreshShare0`): embeds
`-(delta Q t • plainLift u_i) + e₁_i` under `(a', s'_i)` modulo `Q`. -/
@[expose] def bfvRefreshShare1 {d Q : ℕ} (t : ℕ) (a' s'_i : Negacyclic (ZMod Q) d)
    (u_i : Negacyclic (ZMod t) d) (e₁_i : Negacyclic ℤ d) : Negacyclic (ZMod Q) d :=
  refreshShare1 1 a' s'_i ((BFV.delta Q t : ℤ) • BFV.plainLift u_i) e₁_i

/-- Combiner for BFV 1-round collective refresh: decrypts the masked mod-`q` combination via
`bfvDecrypt`, scales by `delta Q t`, and adds the `n` accompanying mod-`Q` shares. -/
@[expose] def bfvRefreshCombine {d q Q n : ℕ} (t : ℕ) (ct : Ciphertext d q)
    (a' : Negacyclic (ZMod Q) d) (h₀ : Fin n → Negacyclic (ZMod q) d)
    (h₁ : Fin n → Negacyclic (ZMod Q) d) : Ciphertext d Q where
  mask := a'
  body := castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift (bfvDecrypt t Finset.univ ct h₀)) +
    ∑ i : Fin n, h₁ i

/-- Computable worst-case `ℓ_∞` noise bound `n * B₁ + n * (Q % t)` after `bfvRefreshCombine`,
independent of `B_e`, `B₀`, and `q` (reducing to `n * B₁` when `t ∣ Q`). -/
@[expose] def bfvRefreshNoiseBound (t Q n B₁ : ℕ) : ℕ :=
  n * B₁ + n * (Q % t)

/-- BFV `PhaseRel` invariant and noise-reset bound for `bfvRefreshCombine`: whenever the masked
mod-`q` decryption threshold `2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q`
holds, the refreshed ciphertext in `Ciphertext d Q` encrypts `m` under `s'` with noise at most
`bfvRefreshNoiseBound t Q n B₁`. -/
theorem bfvRefresh_phase_and_noise_le {d t q Q n B_e B₀ B₁ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : BFV.PhaseRel t s ct (BFV.plainLift m) e)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hq : 2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q) :
    ∃ e_out : Negacyclic ℤ d,
      BFV.PhaseRel t s'
        (bfvRefreshCombine t ct a' (fun i => bfvRefreshShare0 t ct (s_share i) (u i) (e₀ i))
          (fun i => bfvRefreshShare1 t a' (s'_share i) (u i) (e₁ i)))
        (BFV.plainLift m) e_out ∧
      ∀ k : Fin d, |e_out.coeffs k| ≤ (bfvRefreshNoiseBound t Q n B₁ : ℤ) := by
  obtain ⟨w, hw_eq, hw_bd⟩ := BFV.plainLift_add_sum_eq m u
  have hwk (M : ℕ) (k : Fin d) : |(((M % t : ℕ) : ℤ) • w).coeffs k| ≤ (n : ℤ) * ((M % t : ℕ) : ℤ) :=
    by
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      nlinarith [mul_le_mul_of_nonneg_left (hw_bd k) (Nat.cast_nonneg (M % t) : (0 : ℤ) ≤ _)]
  let h₀ := fun i => bfvRefreshShare0 t ct (s_share i) (u i) (e₀ i)
  have hdec : bfvDecrypt t Finset.univ ct h₀ = m + ∑ i : Fin n, u i := by
    refine BFV.decrypt_correct_of_nat_bound (B := B_e + n * B₀ + n * (q % t)) 0 _ _
      (e - ∑ i : Fin n, e₀ i - ((q % t : ℕ) : ℤ) • w) ?_ (fun k => ?_) hq
    · have hps := combine_scaled_eq Finset.univ 1 s s_share hs ct e₀
      simp only [h₀, bfvRefreshShare0, refreshShare0, combine, Ciphertext.phase, mul_zero,
        sub_zero, Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, one_smul,
        Nat.cast_one] at hps ⊢
      rw [show ct.body - (∑ i, partialScaled 1 ct (s_share i) (e₀ i) -
            castPoly ((BFV.delta q t : ℤ) • ∑ i, BFV.plainLift (u i))) =
          (ct.body - ∑ i, partialScaled 1 ct (s_share i) (e₀ i)) +
            castPoly ((BFV.delta q t : ℤ) • ∑ i, BFV.plainLift (u i)) by abel, hps,
        show ct.body - ct.mask * s = ct.phase s from rfl, hphase]
      have hjoin : castPoly (q := q) ((BFV.delta q t : ℤ) • BFV.plainLift m + e) -
            castPoly (∑ i, e₀ i) + castPoly ((BFV.delta q t : ℤ) • ∑ i, BFV.plainLift (u i)) =
          castPoly ((BFV.delta q t : ℤ) • (BFV.plainLift m + ∑ i, BFV.plainLift (u i))) +
            castPoly (e - ∑ i, e₀ i) := by
        simp only [smul_add, map_add, map_sub]
        abel
      rw [hjoin, hw_eq, smul_add, map_add, BFV.castPoly_delta_mul_t w]
      simp only [map_add, map_sub]
      abel
    · have hse : |(∑ i : Fin n, e₀ i).coeffs k| ≤ (n : ℤ) * B₀ := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Negacyclic.abs_sum_coeffs_le Finset.univ e₀ k (fun i _ => he₀ i k)
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul]
      linarith [abs_sub (e.coeffs k - (∑ i, e₀ i).coeffs k) ((((q % t : ℕ) : ℤ) • w).coeffs k),
        abs_sub (e.coeffs k) ((∑ i, e₀ i).coeffs k), he k, hwk q k]
  refine ⟨∑ i : Fin n, e₁ i + ((Q % t : ℕ) : ℤ) • w, ?_, fun k => ?_⟩
  · have hw' : BFV.plainLift (m + ∑ i, u i) - ∑ i, BFV.plainLift (u i) =
        BFV.plainLift m - (t : ℤ) • w := by
      linear_combination -hw_eq
    rw [BFV.PhaseRel, bfvRefreshCombine, Ciphertext.phase, hdec]
    simp only [bfvRefreshShare1, refreshShare1, Nat.cast_one, one_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hs', ← map_sum]
    have hkill := BFV.castPoly_delta_mul_t (M := Q) (t := t) w
    have hsub := congrArg (castPoly (q := Q) ∘ ((BFV.delta Q t : ℤ) • ·)) hw'
    simp only [Function.comp_apply, smul_sub, map_sub, hkill, sub_neg_eq_add] at hsub
    simp only [map_add, ← Finset.smul_sum]
    linear_combination hsub
  · have hse : |(∑ i : Fin n, e₁ i).coeffs k| ≤ (n : ℤ) * B₁ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ e₁ k (fun i _ => he₁ i k)
    simp only [Negacyclic.coeffs_add, Pi.add_apply, bfvRefreshNoiseBound, Nat.cast_add,
      Nat.cast_mul]
    linarith [abs_add_le ((∑ i, e₁ i).coeffs k) ((((Q % t : ℕ) : ℤ) • w).coeffs k), hwk Q k]

/-- Exact decryption correctness of `bfvRefreshCombine` under `s'`, assuming
`BFV.PhaseRel t s ct (BFV.plainLift m) e` and both the masked mod-`q` decryption threshold
`2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q` and the refreshed mod-`Q`
threshold `2 * (t * bfvRefreshNoiseBound t Q n B₁ + (Q % t) * (t - 1)) < Q`. -/
theorem bfvRefresh_decrypt_eq {d t q Q n B_e B₀ B₁ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : BFV.PhaseRel t s ct (BFV.plainLift m) e)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hq : 2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q)
    (hQ : 2 * (t * bfvRefreshNoiseBound t Q n B₁ + (Q % t) * (t - 1)) < Q) :
    BFV.decrypt t s'
      (bfvRefreshCombine t ct a' (fun i => bfvRefreshShare0 t ct (s_share i) (u i) (e₀ i))
        (fun i => bfvRefreshShare1 t a' (s'_share i) (u i) (e₁ i))) = m := by
  obtain ⟨e_out, hph, he_out⟩ := bfvRefresh_phase_and_noise_le s s_share hs s' s'_share hs' ct a' m
    e u e₀ e₁ hphase he he₀ he₁ hq
  exact BFV.decrypt_correct_of_nat_bound s' _ m e_out hph he_out hQ

/-! ### Mod-`q` Share Statistical Simulation Without Plaintext Input -/

/-- Mod-`q` share adversary view for a corrupt coalition `C`: corrupt triples `(share_i, u_i, e₀_i)`
for `i ∈ C` paired with all `n` mod-`q` shares (excluding the accompanying mod-`Q` shares). -/
abbrev RefreshModQView (d q n : ℕ) (Mask : Type) (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d × Mask × Negacyclic ℤ d) × (Fin n → Negacyclic (ZMod q) d)

/-- Parameterized real mod-`q` share view of 1-round collective refresh with scaling `η`, mask
distribution `maskLaw`, integer lift `liftMask`, and smudging radius `B₀`. -/
@[expose] noncomputable def refreshModQRealViewWith {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset (Fin n)) :
    PMF (RefreshModQView d q n Mask C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
        (fun i : C => (shares i.val, u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
         fun i : Fin n => refreshShare0 η ct (shares i)
           (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩))

/-- Parameterized simulated mod-`q` share view of 1-round collective refresh pivoting on
`canonicalHonest C hC`: depends only on `ct`, `C`, `η`, `maskLaw`, `liftMask`, and `B₀`. -/
@[expose] noncomputable def refreshModQSimViewWith {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (ct : Ciphertext d q) (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    PMF (RefreshModQView d q n Mask C) :=
  let hstar := canonicalHonest C hC
  let hnotC : hstar ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  (PMF.uniformOfFintype (↥(Finset.univ.erase hstar) → Negacyclic (ZMod q) d)).bind fun s_rem =>
    (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
        (fun i : C =>
            (s_rem ⟨i.val, Finset.mem_erase.mpr
              ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩,
             u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
         fun i : Fin n =>
            if hi : i = hstar then
              ct.body - (∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j) +
                castPoly ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩) -
                castPoly (liftMask (u ⟨i, Finset.mem_univ _⟩))
            else
              refreshShare0 η ct (s_rem ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
                (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩))

/-- Real mod-`q` share view of `η`-scaled 1-round collective refresh: draws uniform additive secret
shares of `s`, uniform integer masks `u_i` in `[-B_u, B_u]^d`, and uniform smudging errors `e₀_i`
in `[-B₀, B₀]^d`, exposing corrupt coins on `C` and all `n` mod-`q` shares. -/
@[expose] noncomputable def refreshModQRealView {d q n : ℕ} [NeZero q]
    (η B_u B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) : PMF (RefreshModQView d q n (Negacyclic ℤ d) C) :=
  refreshModQRealViewWith η (polyUniformPMF d B_u) id B₀ s ct C

/-- Simulated mod-`q` share view of `η`-scaled 1-round collective refresh pivoting on
`canonicalHonest C hC`: depends only on `ct`, `C`, `η`, `B_u`, and `B₀` (not on `s` or `v`). -/
@[expose] noncomputable def refreshModQSimView {d q n : ℕ} [NeZero q]
    (η B_u B₀ : ℕ) (ct : Ciphertext d q) (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    PMF (RefreshModQView d q n (Negacyclic ℤ d) C) :=
  refreshModQSimViewWith η (polyUniformPMF d B_u) id B₀ ct C hC

/-- Real mod-`q` share view of BFV 1-round collective refresh with uniform plaintext masks in
`Negacyclic (ZMod t) d` and smudging errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def bfvRefreshModQRealView {d q n : ℕ} [NeZero q]
    (t : ℕ) [NeZero t] (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) : PMF (RefreshModQView d q n (Negacyclic (ZMod t) d) C) :=
  refreshModQRealViewWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) B₀ s ct C

/-- Simulated mod-`q` share view of BFV 1-round collective refresh pivoting on
`canonicalHonest C hC`: depends only on `ct`, `C`, `t`, and `B₀` (not on `s`, `m`, or `e`). -/
@[expose] noncomputable def bfvRefreshModQSimView {d q n : ℕ} [NeZero q]
    (t : ℕ) [NeZero t] (B₀ : ℕ) (ct : Ciphertext d q) (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    PMF (RefreshModQView d q n (Negacyclic (ZMod t) d) C) :=
  refreshModQSimViewWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) B₀ ct C hC

private theorem ct_mask_completeSharesErase_eq {d q n : ℕ} (hstar : Fin n)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d)
    (s_rem : ↥(Finset.univ.erase hstar) → Negacyclic (ZMod q) d)
    (ph : Negacyclic (ZMod q) d) (hphase : ct.phase s = ph) :
    ct.mask * ProbComp.completeSharesErase hstar s s_rem hstar =
      ct.body - ph - ∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j := by
  simp only [ProbComp.completeSharesErase, dite_true, mul_sub, Finset.mul_sum]
  rw [← hphase, Ciphertext.phase]
  abel

/-- Single-query row lifting for mod-`q` collective refresh at fixed non-pivot shares `s_rem`: if
the honest pivot `hstar := canonicalHonest C hC` has `ε`-close real and simulated mod-`q` share
distributions, then the full per-query view `(corrupt coins, all n mod-q shares)` is also
`ε`-close. -/
theorem refreshModQRow_closeTo_of_inner {d q n : ℕ}
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s_rem : ↥(Finset.univ.erase (canonicalHonest C hC)) → Negacyclic (ZMod q) d)
    {ε : ℝ≥0}
    (hinner : CloseTo
      (maskLaw.bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
        refreshShare0 η ct (ProbComp.completeSharesErase (canonicalHonest C hC) s s_rem
          (canonicalHonest C hC)) (liftMask u_h) e_h)
      (maskLaw.bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
        ct.body - (∑ j : ↥(Finset.univ.erase (canonicalHonest C hC)), ct.mask * s_rem j) +
          castPoly ((η : ℤ) • e_h) - castPoly (liftMask u_h))
      ε) :
    let hstar := canonicalHonest C hC
    CloseTo
      ((piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
        (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
          (fun i : C => (u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
           fun i : Fin n => refreshShare0 η ct
             (ProbComp.completeSharesErase hstar s s_rem i)
             (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩)))
      ((piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
        (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
          (fun i : C => (u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
           fun i : Fin n =>
             if hi : i = hstar then
               ct.body - (∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j) +
                 castPoly ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩) -
                 castPoly (liftMask (u ⟨i, Finset.mem_univ _⟩))
             else
               refreshShare0 η ct
                 (s_rem ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
                 (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩)))
      ε := by
  intro hstar
  have hnotC : hstar ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  let mkE (i : Fin n) (hi : i ≠ hstar) : ↥(Finset.univ.erase hstar) :=
    ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
  let mkRow (u_rem : ↥((Finset.univ : Finset (Fin n)).erase hstar) → Mask)
      (e_rem : ↥((Finset.univ : Finset (Fin n)).erase hstar) → Negacyclic ℤ d)
      (z : Negacyclic (ZMod q) d) :
      ((i : C) → Mask × Negacyclic ℤ d) × (Fin n → Negacyclic (ZMod q) d) :=
    (fun i : C => let j := mkE i.val fun h => hnotC (h ▸ i.property); (u_rem j, e_rem j),
     fun i : Fin n => if hi : i = hstar then z
       else refreshShare0 η ct (s_rem (mkE i hi)) (liftMask (u_rem (mkE i hi))) (e_rem (mkE i hi)))
  rw [piFintype_finset_eq_bind_erase ⟨hstar, Finset.mem_univ hstar⟩ (fun _ => maskLaw),
    _root_.PMF.bind_bind, _root_.PMF.bind_bind]
  refine CloseTo.bind_right _ fun u_rem _ => ?_
  rw [_root_.PMF.bind_map, _root_.PMF.bind_map]
  simp_rw [piFintype_finset_eq_bind_erase ⟨hstar, Finset.mem_univ hstar⟩
      (fun _ => polyUniformPMF d B₀),
    _root_.PMF.map_bind, _root_.PMF.map_comp]
  dsimp only [Function.comp_def]
  rw [_root_.PMF.bind_comm maskLaw]
  conv => arg 2; rw [_root_.PMF.bind_comm maskLaw]
  refine CloseTo.bind_right _ fun e_rem _ => ?_
  convert hinner.map (mkRow u_rem e_rem) using 1
  · rw [_root_.PMF.map_bind]
    refine congrArg _ (funext fun u_h => ?_)
    rw [_root_.PMF.map_comp]
    refine congrArg (_root_.PMF.map · _) (funext fun e_h => Prod.ext (funext fun ⟨i, hiC⟩ => ?_)
      (funext fun i => ?_))
    · simp [combineFinsetElem, show i ≠ hstar from fun h => hnotC (h ▸ hiC), mkE, mkRow]
    · by_cases hi : i = hstar <;>
        simp [combineFinsetElem, ProbComp.completeSharesErase, hi, mkE, mkRow, hstar]
  · rw [_root_.PMF.map_bind]
    refine congrArg _ (funext fun u_h => ?_)
    rw [_root_.PMF.map_comp]
    refine congrArg (_root_.PMF.map · _) (funext fun e_h => Prod.ext (funext fun ⟨i, hiC⟩ => ?_)
      (funext fun i => ?_))
    · simp [combineFinsetElem, show i ≠ hstar from fun h => hnotC (h ▸ hiC), mkE, mkRow]
    · by_cases hi : i = hstar
      · subst hi
        simp [combineFinsetElem, hstar, mkRow]
      · simp [combineFinsetElem, hi, mkE, mkRow]

private theorem refreshModQViewWith_closeTo_of_inner {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) {ε : ℝ≥0}
    (hinner : ∀ s_rem : ↥(Finset.univ.erase (canonicalHonest C hC)) → Negacyclic (ZMod q) d,
      CloseTo
        (maskLaw.bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
          refreshShare0 η ct (ProbComp.completeSharesErase (canonicalHonest C hC) s s_rem
            (canonicalHonest C hC)) (liftMask u_h) e_h)
        (maskLaw.bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
          ct.body - (∑ j : ↥(Finset.univ.erase (canonicalHonest C hC)), ct.mask * s_rem j) +
            castPoly ((η : ℤ) • e_h) - castPoly (liftMask u_h))
        ε) :
    CloseTo (refreshModQRealViewWith η maskLaw liftMask B₀ s ct C)
      (refreshModQSimViewWith η maskLaw liftMask B₀ ct C hC) ε := by
  have : NeZero n := ⟨fun hn => hC (Finset.eq_univ_of_forall fun i => Fin.elim0 (hn ▸ i))⟩
  let hstar := canonicalHonest C hC
  have hnotC : hstar ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  rw [refreshModQRealViewWith, refreshModQSimViewWith,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase hstar s, _root_.PMF.bind_map]
  refine CloseTo.bind_right _ fun s_rem _ => ?_
  let attach :
      (((i : C) → Mask × Negacyclic ℤ d) × (Fin n → Negacyclic (ZMod q) d)) →
        RefreshModQView d q n Mask C := fun p =>
    (fun i : C =>
      (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩,
        (p.1 i).1, (p.1 i).2),
     p.2)
  convert (refreshModQRow_closeTo_of_inner η maskLaw liftMask B₀ s ct C hC s_rem (hinner s_rem)).map
      attach using 1
  · dsimp only [Function.comp_apply]
    rw [_root_.PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [_root_.PMF.map_comp]
    refine congrArg (_root_.PMF.map · _) (funext fun e₀ => Prod.ext (funext fun ⟨i, hiC⟩ => ?_) rfl)
    simp [attach, ProbComp.completeSharesErase, show i ≠ hstar from fun h => hnotC (h ▸ hiC)]
  · rw [_root_.PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [_root_.PMF.map_comp]
    rfl

/-- Honest-pivot `CloseTo` bound for `η`-scaled 1-round collective refresh at fixed non-pivot
shares `s_rem`: smudging the integer phase `v` (`‖v‖_∞ ≤ B_v`) by `polyUniformPMF d B_u` gives
distance at most `((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1)`. -/
theorem refreshModQPivot_closeTo_of_phase {d q n B_v : ℕ}
    (η B_u B₀ : ℕ) (hstar : Fin n) (s : Negacyclic (ZMod q) d)
    (s_rem : ↥(Finset.univ.erase hstar) → Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ)) :
    CloseTo
      ((polyUniformPMF d B_u).bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
        refreshShare0 η ct (ProbComp.completeSharesErase hstar s s_rem hstar) u_h e_h)
      ((polyUniformPMF d B_u).bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
        ct.body - (∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j) +
          castPoly ((η : ℤ) • e_h) - castPoly u_h)
      ((((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
  let F : Negacyclic ℤ d → PMF (Negacyclic (ZMod q) d) := fun z =>
    (polyUniformPMF d B₀).map fun e_h =>
      ct.body - (∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j) +
        castPoly ((η : ℤ) • e_h) - castPoly z
  convert ((polySmudging_closeTo (B_sm := B_u) v hv).bind_left F).symm using 1
  rw [_root_.PMF.bind_map]
  refine congrArg _ (funext fun u_h => congrArg (_root_.PMF.map · _) (funext fun e_h => ?_))
  simp only [refreshShare0, partialScaled, ct_mask_completeSharesErase_eq hstar ct s s_rem _ hphase,
    map_add]
  abel

/-- Honest-pivot `CloseTo` bound for BFV 1-round collective refresh at fixed non-pivot shares
`s_rem`: shifting the uniform plaintext mask and smudging `e` plus the `q % t` carry by
`polyUniformPMF d B₀` gives distance at most `((d * (B_e + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1)`. -/
theorem bfvRefreshModQPivot_closeTo_of_phase {d q n t B_e : ℕ} [NeZero t]
    (B₀ : ℕ) (hstar : Fin n) (s : Negacyclic (ZMod q) d)
    (s_rem : ↥(Finset.univ.erase hstar) → Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : BFV.PhaseRel t s ct (BFV.plainLift m) e)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)) :
    CloseTo
      ((PMF.uniformOfFintype (Negacyclic (ZMod t) d)).bind fun u_h =>
        (polyUniformPMF d B₀).map fun e_h =>
          refreshShare0 1 ct (ProbComp.completeSharesErase hstar s s_rem hstar)
            ((BFV.delta q t : ℤ) • BFV.plainLift u_h) e_h)
      ((PMF.uniformOfFintype (Negacyclic (ZMod t) d)).bind fun u_h =>
        (polyUniformPMF d B₀).map fun e_h =>
          ct.body - (∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j) +
            castPoly ((1 : ℤ) • e_h) - castPoly ((BFV.delta q t : ℤ) • BFV.plainLift u_h))
      ((((d * (B_e + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1 : ℝ≥0) : ℝ≥0)) := by
  conv =>
    arg 1
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.subRight m), _root_.PMF.bind_map]
  refine CloseTo.bind_right _ fun u' _ => ?_
  dsimp only [Function.comp_def]
  let δ : Negacyclic ℤ d := e - ((q % t : ℕ) : ℤ) • BFV.addWrap m (u' - m)
  have hδ : ∀ k : Fin d, |δ.coeffs k| ≤ ((B_e + q % t : ℕ) : ℤ) := fun k => by
    simp only [δ, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add]
    have hwk := mul_le_mul_of_nonneg_left (BFV.abs_addWrap_le_one m (u' - m) k)
      (Nat.cast_nonneg (q % t) : (0 : ℤ) ≤ _)
    have hsub := abs_sub (e.coeffs k) (((q % t : ℕ) : ℤ) * (BFV.addWrap m (u' - m)).coeffs k)
    rw [abs_mul, Nat.abs_cast] at hsub
    linarith [hsub, hwk, he k]
  let G : Negacyclic ℤ d → Negacyclic (ZMod q) d := fun z =>
    ct.body - (∑ j : ↥(Finset.univ.erase hstar), ct.mask * s_rem j) +
      castPoly z - castPoly ((BFV.delta q t : ℤ) • BFV.plainLift u')
  convert ((polySmudging_sub_closeTo (B_sm := B₀) δ hδ).map G).symm using 1
  · rw [_root_.PMF.map_comp]
    refine congrArg (_root_.PMF.map · _) (funext fun e_h => ?_)
    have hw_eq := BFV.plainLift_add_eq m (u' - m)
    rw [add_sub_cancel] at hw_eq
    have hlift := congrArg (castPoly (q := q) ∘ ((BFV.delta q t : ℤ) • ·)) hw_eq
    simp only [Function.comp_apply, smul_add, map_add, BFV.castPoly_delta_mul_t] at hlift
    simp only [refreshShare0, partialScaled, Nat.cast_one, one_smul, Equiv.subRight_apply,
      ct_mask_completeSharesErase_eq hstar ct s s_rem _ hphase, map_add, map_sub,
      Function.comp_apply, G, δ]
    linear_combination -hlift
  · refine congrArg (_root_.PMF.map · _) (funext fun e_h => ?_)
    simp only [one_smul, G]

/-- Step toward one-round transcript privacy covering only the mod-`q` share component (without
the accompanying mod-`Q` shares) for `η`-scaled 1-round collective refresh: for any proper corrupt
coalition `C ≠ Finset.univ`, `refreshModQRealView` is within
`((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1)` of `refreshModQSimView`, which sees only `ct`. -/
theorem refreshModQView_closeTo_of_ne_univ {d q n B_v : ℕ} [NeZero q]
    (η B_u B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (v : Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (refreshModQRealView η B_u B₀ s ct C) (refreshModQSimView η B_u B₀ ct C hC)
      ((((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
  rw [refreshModQRealView, refreshModQSimView]
  exact refreshModQViewWith_closeTo_of_inner η (polyUniformPMF d B_u) id B₀ s ct C hC fun s_rem =>
    refreshModQPivot_closeTo_of_phase η B_u B₀ (canonicalHonest C hC) s s_rem ct v hphase hv

/-- Step toward one-round transcript privacy covering only the mod-`q` share component (without
the accompanying mod-`Q` shares) for BFV 1-round collective refresh: for any proper corrupt
coalition `C ≠ Finset.univ`, `bfvRefreshModQRealView` is within
`((d * (B_e + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1)` of `bfvRefreshModQSimView`, which sees only
`ct`. -/
theorem bfvRefreshModQView_closeTo_of_ne_univ {d q n t B_e : ℕ} [NeZero q] [NeZero t]
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : BFV.PhaseRel t s ct (BFV.plainLift m) e)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (bfvRefreshModQRealView t B₀ s ct C) (bfvRefreshModQSimView t B₀ ct C hC)
      ((((d * (B_e + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1 : ℝ≥0) : ℝ≥0)) := by
  rw [bfvRefreshModQRealView, bfvRefreshModQSimView]
  exact refreshModQViewWith_closeTo_of_inner 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) B₀ s ct C hC fun s_rem =>
    bfvRefreshModQPivot_closeTo_of_phase B₀ (canonicalHonest C hC) s s_rem ct m e hphase he

/-! ### Concrete Witnesses -/

-- Witness 1: Concrete BGV (`η = 3`) and CKKS (`η = 1`) 1-round collective refresh at `n = 2,
-- d = 2, q = 257, Q = 65537` with distinct nonzero shares, simultaneous key-switching
-- (`s'_share ≠ s_share`), and nonzero masks/errors; checks `refreshCombine` directly via
-- `decide +kernel` and instantiates both `refresh_phase_and_noise_le` and
-- `refresh_ckks_slot_error_le`.
private example :
    let q := 257
    let Q := 65537
    let s_share : Fin 2 → Negacyclic (ZMod q) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let s'_share : Fin 2 → Negacyclic (ZMod Q) 2 :=
      ![Negacyclic.ofCoeffs ![5, -2], Negacyclic.ofCoeffs ![-1, 4]]
    let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![7, 11]
    let a' : Negacyclic (ZMod Q) 2 := Negacyclic.ofCoeffs ![13, 17]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let u : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![3, -2], Negacyclic.ofCoeffs ![-1, 4]]
    let e₀ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e₁ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![-1, 1], Negacyclic.ofCoeffs ![1, 0]]
    let ct : Ciphertext 2 q := ⟨a, a * (∑ i, s_share i) + castPoly v⟩
    let out3 := refreshCombine ct a' (fun i => refreshShare0 3 ct (s_share i) (u i) (e₀ i))
      (fun i => refreshShare1 3 a' (s'_share i) (u i) (e₁ i))
    let out1 := refreshCombine ct a' (fun i => refreshShare0 1 ct (s_share i) (u i) (e₀ i))
      (fun i => refreshShare1 1 a' (s'_share i) (u i) (e₁ i))
    out3.phase (∑ i, s'_share i) = castPoly (v + (3 : ℤ) • ∑ i, (e₁ i - e₀ i)) ∧
      out1.phase (∑ i, s'_share i) = castPoly (v + ∑ i, (e₁ i - e₀ i)) ∧
      refreshNoiseBound 3 2 2 1 1 = 14 ∧
      (∃ e_rf, let v' := v + (3 : ℤ) • e_rf; out3.phase (∑ i, s'_share i) = castPoly v' ∧
        castPoly (q := 3) v' = castPoly (q := 3) v ∧
        ∀ k, |v'.coeffs k| ≤ (14 : ℤ)) ∧
      (∃ v' : Negacyclic ℤ 2, out1.phase (∑ i, s'_share i) = castPoly v' ∧
        ‖embedInt (by decide : 2 ≠ 0) v' 0 - embedInt (by decide : 2 ≠ 0) v 0‖ ≤
          0 + (2 : ℝ) * (2 * (1 + 1) : ℕ)) := by
  intro q Q s_share s'_share a a' v u e₀ e₁ ct out3 out1
  have hph0 : ct.phase (∑ i, s_share i) = castPoly v :=
    add_sub_cancel_left (a * ∑ i, s_share i) (castPoly v)
  have hv : ∀ k, |v.coeffs k| ≤ (2 : ℤ) := fun k => by fin_cases k <;> decide
  have hu : ∀ i k, |(u i).coeffs k| ≤ (4 : ℤ) := fun i k => by
    fin_cases i <;> fin_cases k <;> decide
  have he₀ : ∀ i k, |(e₀ i).coeffs k| ≤ (1 : ℤ) := fun i k => by
    fin_cases i <;> fin_cases k <;> decide
  have he₁ : ∀ i k, |(e₁ i).coeffs k| ≤ (1 : ℤ) := fun i k => by
    fin_cases i <;> fin_cases k <;> decide
  obtain ⟨e_rf, hp, hm, _, hb⟩ := refresh_phase_and_noise_le (η := 3) (∑ i, s_share i) s_share rfl
    (∑ i, s'_share i) s'_share rfl ct a' v u e₀ e₁ hph0 hv hu he₀ he₁ (by decide)
  have hckks := refresh_ckks_slot_error_le (by decide : 2 ≠ 0) (∑ i, s_share i) s_share rfl
    (∑ i, s'_share i) s'_share rfl ct a' v u e₀ e₁ 0 (embedInt (by decide : 2 ≠ 0) v 0) hph0 hv hu
    he₀ he₁ (by decide) 0 (by simp)
  exact ⟨by decide +kernel, by decide +kernel, rfl, ⟨e_rf, hp, hm, hb⟩, hckks⟩

-- Witness 2: Concrete BFV 1-round collective refresh at `n = 2, d = 2, t = 3, q = 100, Q = 65535`
-- (`3 ∣ Q`), `B_e = 5, B₀ = 1, B₁ = 1`: resets noise bound `5 → bfvRefreshNoiseBound = 2 < 5`,
-- lifts modulus `100 → 65535`, instantiates `bfvRefresh_decrypt_eq`, and exhibits a mod-`q`
-- wrap-around failure at `q' = 13` (with nonzero secret shares `s_small`) where `bfvDecrypt` fails
-- to recover `m + ∑ u_i`.
private example :
    let q := 100
    let Q := 65535
    let s_share : Fin 2 → Negacyclic (ZMod q) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let s'_share : Fin 2 → Negacyclic (ZMod Q) 2 :=
      ![Negacyclic.ofCoeffs ![4, -1], Negacyclic.ofCoeffs ![2, 5]]
    let a' : Negacyclic (ZMod Q) 2 := Negacyclic.ofCoeffs ![7, 9]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![5, -4]
    let u : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0]]
    let e₀ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e₁ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![-1, 1], Negacyclic.ofCoeffs ![1, 0]]
    let ct : Ciphertext 2 q := BFV.encrypt 3 (∑ i, s_share i) (Negacyclic.ofCoeffs ![3, 5]) e m
    let s_small : Fin 2 → Negacyclic (ZMod 13) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let ct_small : Ciphertext 2 13 := BFV.encrypt 3 (∑ i, s_small i)
      (Negacyclic.ofCoeffs ![3, 5]) e m
    bfvRefreshNoiseBound 3 Q 2 1 = 2 ∧
      bfvRefreshNoiseBound 3 Q 2 1 < 5 ∧
      BFV.decrypt 3 (∑ i, s'_share i)
        (bfvRefreshCombine 3 ct a' (fun i => bfvRefreshShare0 3 ct (s_share i) (u i) (e₀ i))
          (fun i => bfvRefreshShare1 3 a' (s'_share i) (u i) (e₁ i))) = m ∧
      bfvDecrypt 3 Finset.univ ct_small
        (fun i => bfvRefreshShare0 3 ct_small (s_small i) (u i) (e₀ i)) ≠
        m + ∑ i, u i := by
  intro q Q s_share s'_share a' m e u e₀ e₁ ct s_small ct_small
  have hdec := bfvRefresh_decrypt_eq (t := 3) (B_e := 5) (B₀ := 1) (B₁ := 1)
    (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl ct a' m e u e₀ e₁
    (BFV.phase_encrypt 3 _ _ e m) (fun k => by fin_cases k <;> decide)
    (fun i k => by fin_cases i <;> fin_cases k <;> decide)
    (fun i k => by fin_cases i <;> fin_cases k <;> decide) (by decide) (by decide)
  exact ⟨by decide, by decide, hdec, by decide +kernel⟩

-- Witness 3: Closed full-corruption negative witness at `C = Finset.univ` (`n = 2, d = 1, q = 97,
-- η = 1, B_u = 1, B₀ = 1`, `ct = ⟨1, 1⟩`, `s₀ = 1` vs `s₁ = 0`) achieving exact
-- `Game.advantage = 1`.
private example :
    let ct : Ciphertext 1 97 := ⟨1, 1⟩
    let test : RefreshModQView 1 97 2 (Negacyclic ℤ 1) Finset.univ → Bool := fun p =>
      decide (combine Finset.univ ct p.2 -
        castPoly (∑ i : Fin 2, (p.1 ⟨i, Finset.mem_univ i⟩).2.1) +
        castPoly (∑ i : Fin 2, (p.1 ⟨i, Finset.mem_univ i⟩).2.2) = 0)
    Cslib.Crypto.Game.advantage
      ((refreshModQRealView 1 1 1 (1 : Negacyclic (ZMod 97) 1) ct Finset.univ).map test)
      ((refreshModQRealView 1 1 1 (0 : Negacyclic (ZMod 97) 1) ct Finset.univ).map test) = 1 := by
  intro ct test
  have hunmask : ∀ (s : Negacyclic (ZMod 97) 1) (shares : Fin 2 → Negacyclic (ZMod 97) 1)
      (u e₀ : ↥(Finset.univ : Finset (Fin 2)) → Negacyclic ℤ 1),
      ∑ i, shares i = s →
      test (fun i : (Finset.univ : Finset (Fin 2)) =>
          (shares i.val, u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
        fun i => refreshShare0 1 ct (shares i) (u ⟨i, Finset.mem_univ i⟩)
          (e₀ ⟨i, Finset.mem_univ i⟩)) = decide (ct.phase s = 0) := fun s shares u e₀ hs => by
    have hps := combine_scaled_eq Finset.univ 1 s shares hs ct (fun i => e₀ ⟨i, Finset.mem_univ i⟩)
    simp only [test, combine, refreshShare0, Finset.sum_sub_distrib, ← map_sum, one_smul,
      Nat.cast_one] at hps ⊢
    rw [show ct.body - (∑ i, partialScaled 1 ct (shares i) (e₀ ⟨i, Finset.mem_univ i⟩) -
          castPoly (∑ i, u ⟨i, Finset.mem_univ i⟩)) - castPoly (∑ i, u ⟨i, Finset.mem_univ i⟩) +
          castPoly (∑ i, e₀ ⟨i, Finset.mem_univ i⟩) =
        (ct.body - ∑ i, partialScaled 1 ct (shares i) (e₀ ⟨i, Finset.mem_univ i⟩)) +
          castPoly (∑ i, e₀ ⟨i, Finset.mem_univ i⟩) by abel, hps, sub_add_cancel]
  have hmap : ∀ (s : Negacyclic (ZMod 97) 1),
      (refreshModQRealView 1 1 1 s ct Finset.univ).map test = PMF.pure (decide (ct.phase s = 0)) :=
    by
      intro s
      ext b
      rw [refreshModQRealView, refreshModQRealViewWith, _root_.PMF.map_bind, _root_.PMF.bind_apply,
        show (_root_.PMF.pure (decide (ct.phase s = 0))) b =
          ∑' shares, (ProbComp.eval (ProbComp.sampleAdditiveShares 2 s)) shares *
            _root_.PMF.pure (decide (ct.phase s = 0)) b by
          rw [← _root_.PMF.bind_apply, _root_.PMF.bind_const]]
      refine tsum_congr fun shares => ?_
      by_cases hsh : shares ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares 2 s)).support
      · congr 1
        refine congrArg (fun p : PMF Bool => p b) ((_root_.PMF.map_bind _ _ _).trans <|
          (congrArg _ (funext fun u => ?_)).trans (_root_.PMF.bind_const _ _))
        dsimp only [id_eq]
        rw [_root_.PMF.map_comp,
          show test ∘ _ = Function.const _ (decide (ct.phase s = 0)) from
            funext fun e₀ => hunmask s shares u e₀ (ProbComp.sum_sampleAdditiveShares s hsh),
          PMF.map_const]
      · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr hsh, zero_mul, zero_mul]
  have h0 : ct.phase (1 : Negacyclic (ZMod 97) 1) = 0 := by simp [Ciphertext.phase, ct]
  have h1ne : ct.phase (0 : Negacyclic (ZMod 97) 1) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Negacyclic (ZMod 97) 1 => p.coeffs 0) h
    simp only [Ciphertext.phase, ct, mul_zero, sub_zero, Negacyclic.coeffs_one, Fin.val_zero,
      ↓reduceIte, Negacyclic.coeffs_zero, Pi.zero_apply] at hc
    exact (by decide : (1 : ZMod 97) ≠ 0) hc
  rw [hmap 1, hmap 0, decide_eq_true h0, decide_eq_false h1ne]
  simp [Cslib.Crypto.Game.advantage, Cslib.Crypto.Game.succProbability]

-- Witness 4: Closed `ε < 1` instantiations of both `refreshModQView_closeTo_of_ne_univ` and
-- `bfvRefreshModQView_closeTo_of_ne_univ` at `d = 2, n = 2, C = {0}` (honest pivot
-- `canonicalHonest C hC = 1`), `q = 97, t = 3` (`3 ∤ 97`), nonzero secret `s = ![1, 2]`, and
-- nonzero error `e = ![1, -1]` (`B_u = 3, B₀ = 1` for generic refresh; `B₀ = 3` for BFV refresh).
private example :
    let C : Finset (Fin 2) := {0}
    let hC : C ≠ Finset.univ := by decide
    let s : Negacyclic (ZMod 97) 2 := Negacyclic.ofCoeffs ![1, 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let ct : Ciphertext 2 97 := ⟨1, s + castPoly e⟩
    let ct_bfv : Ciphertext 2 97 := BFV.encrypt 3 s 1 e m
    canonicalHonest C hC = 1 ∧ s ≠ 0 ∧ ¬ (3 ∣ 97) ∧
      ((((2 * 1 : ℕ) : ℝ≥0) / (2 * 3 + 1 : ℝ≥0) : ℝ≥0) : ENNReal) < 1 ∧
      ((((2 * (1 + 97 % 3) : ℕ) : ℝ≥0) / (2 * 3 + 1 : ℝ≥0) : ℝ≥0) : ENNReal) < 1 ∧
      CloseTo (refreshModQRealView 1 3 1 s ct C) (refreshModQSimView 1 3 1 ct C hC)
        ((((2 * 1 : ℕ) : ℝ≥0) / (2 * 3 + 1 : ℝ≥0) : ℝ≥0)) ∧
      CloseTo (bfvRefreshModQRealView 3 3 s ct_bfv C) (bfvRefreshModQSimView 3 3 ct_bfv C hC)
        ((((2 * (1 + 97 % 3) : ℕ) : ℝ≥0) / (2 * 3 + 1 : ℝ≥0) : ℝ≥0)) := by
  intro C hC s e m ct ct_bfv
  have h1 : canonicalHonest C hC = 1 := by
    have hm := canonicalHonest_mem_sdiff C hC
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hm
    rcases Fin.eq_zero_or_eq_succ (canonicalHonest C hC) with h | ⟨j, h⟩
    · exact absurd h hm
    · rw [h, Fin.eq_zero j]
      rfl
  have he : ∀ k : Fin 2, |e.coeffs k| ≤ (1 : ℤ) := fun k => by fin_cases k <;> decide
  have hε1 : ((((2 * 1 : ℕ) : ℝ≥0) / (2 * 3 + 1 : ℝ≥0) : ℝ≥0) : ENNReal) < 1 := by
    rw [show (1 : ENNReal) = ((1 : ℝ≥0) : ENNReal) from rfl, ENNReal.coe_lt_coe]
    norm_num
  have hε2 : ((((2 * (1 + 97 % 3) : ℕ) : ℝ≥0) / (2 * 3 + 1 : ℝ≥0) : ℝ≥0) : ENNReal) < 1 := by
    rw [show (1 : ENNReal) = ((1 : ℝ≥0) : ENNReal) from rfl, ENNReal.coe_lt_coe,
      show 97 % 3 = 1 by decide]
    norm_num
  have hsim1 := refreshModQView_closeTo_of_ne_univ (B_v := 1) 1 3 1 s ct e
    (by simp [Ciphertext.phase, ct]) he C hC
  have hsim2 := bfvRefreshModQView_closeTo_of_ne_univ (B_e := 1) 3 s ct_bfv
    m e (BFV.phase_encrypt 3 s 1 e m) he C hC
  exact ⟨h1, by decide, by decide, hε1, hε2, hsim1, hsim2⟩

end Cslib.Crypto.RLWE.ThresholdFHE
