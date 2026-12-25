/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baby-Step / Giant-Step Linear Transforms for Packed CKKS

Canonical-embedding correctness and phase/error analysis of the shared scheme-agnostic baby-step /
giant-step (BSGS) homomorphic diagonal transform `RLWE.bsgsDiag` and plaintext action
`RLWE.bsgsPoly` (`CslibFrontier/Crypto/Computational/RLWE/BSGS.lean`) over the `h = 2 ^ m / 2`
complex slots of `CslibFrontier.Crypto.Computational.RLWE.CKKS` (`Negacyclic (ZMod q) (2 ^ m)`),
requiring key-switching validity only on the `(n₁ - 1) + (n₂ - 1)` nonzero shifts `j > 0` and
`i > 0` rather than all `h = n₂ * n₁` diagonals of `CKKS.diagLinear` (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b]):

1. **Exact plaintext BSGS identity (`canonicalEmbed_bsgsPoly_eq_mulVec`):** proves over `ℂ` that
   `canonicalEmbed (bsgsPoly preDiag p) = M *ᵥ canonicalEmbed p` whenever `preDiag i j` encodes
   diagonal `i * n₁ + j` pre-rotated backward by `-i * n₁`, i.e.,
   `canonicalEmbed (preDiag i j) r = M (r - i * n₁) (r + j)`.
2. **Exact and approximate-diagonal homomorphic phase/error bounds (`bsgsDiag_phase_and_error_le`,
   `bsgsDiag_approx_phase_and_error_le`):** proves exact phase identities and rotation-aware
   worst-case canonical-embedding error bounds for `RLWE.bsgsDiag` reflecting that `j = 0` baby
   steps incur zero baby-step key-switching error, `i = 0` incurs zero giant-step key-switching
   error, and giant-step key-switching error adds `((n₂ - 1) : ℝ) * B_ks` unmultiplied by `‖M‖`,
   generalizing directly to approximate rounded diagonal encodings within `ε_diag` (as produced by
   `CKKS.encode`).

## Scope

* All results are deterministic algebraic identities and worst-case canonical-embedding error
  bounds over `Negacyclic (ZMod q) (2 ^ m)` (`d = 2 ^ m`). Because every odd integer `g` is
  coprime to `2 ^ m`, each substitution endomorphism `galoisAutomorph g hg` on power-of-two ring
  dimension `2 ^ m` is a ring automorphism; specifically, powers `g = 5 ^ k` implement cyclic slot
  rotation (`canonicalEmbed_automorph_five_pow`), whereas `g = 2 * 2 ^ m - 1` conjugates slots on
  real/integer-coefficient polynomials (`embedInt_automorph_neg_one`; on general `Negacyclic ℂ`,
  constant `I` is fixed by substitution rather than conjugated).
* This module reuses `RLWE.bsgsDiag` and `RLWE.bsgsPoly` from
  `CslibFrontier/Crypto/Computational/RLWE/BSGS.lean` (shared with
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` for CRT BFV/BGV). No
  asymptotic runtime claim or compiled benchmark certificate is made. At `m = 0` (`n₂ * n₁ = 0`,
  including asymmetric factorizations such as `(n₁, n₂) = (5, 0)` or `(0, 5)`), `bsgsDiag`
  evaluates to `⟨0, 0⟩`, while at `m = 1, n₁ = n₂ = 1` key switching is skipped at `j = 0` and
  `i = 0`; accordingly `hph` and all active-key/modulus hypotheses are gated on `1 ≤ m →` (with
  `hq` additionally gated on `1 < n₁ ∨ 1 < n₂` and key validity/bounds gated on `0 < j.val` and
  `0 < i.val`), requiring no `[NeZero q]` instance or unused premises in either degenerate regime.
* Contrast with `CKKS.diagLinear` (`CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`, `h`
  rotation keys and `‖M‖`-weighted key-switching noise on every diagonal) and
  `CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear` (CRT mod-`t` `ℓ_∞` bounds for
  `bsgsDiag`). Hoisting, RNS/hybrid key switching, post-transform rescaling, and probabilistic
  noise laws are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.bsgsDiagApproxErrBound`: rotation-aware slotwise canonical-embedding
  error bound for approximate `RLWE.bsgsDiag`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.bsgsDiagApproxErrBound_nonneg`: nonnegativity of
  `bsgsDiagApproxErrBound` under minimal nonnegativity guards on `ε_diag`, `B_msg`, and `B_err`.

* `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_bsgsPoly_eq_mulVec`: exact plaintext BSGS
  canonical-embedding identity recovering `M *ᵥ canonicalEmbed p`.
* `Cslib.Crypto.RLWE.CKKS.bsgsDiag_phase_and_error_le`: exact phase and rotation-aware
  canonical-embedding error bound for `RLWE.bsgsDiag` under exact pre-rotated integer diagonals.
* `Cslib.Crypto.RLWE.CKKS.bsgsDiag_approx_phase_and_error_le`: phase and canonical-embedding
  error bound for `RLWE.bsgsDiag` when `preDiag i j` approximates `M_target` within `ε_diag`.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, LNCS,
  pp. 360--384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS vol. 10624,
  pp. 409--437, Springer, 2017.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS vol. 7237,
  pp. 465--482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS vol. 7417,
  pp. 850--867, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE
open scoped _root_.Matrix

/-! ### Private Algebraic and Rotation-Step Helpers -/

private theorem bsgs_slot_eq {m n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)) :
    let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
      Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) r)
    let iS : Fin (2 ^ m / 2) :=
      ⟨i.val * n₁, hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩
    let jS : Fin (2 ^ m / 2) :=
      ⟨j.val, lt_of_lt_of_le j.isLt (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩
    let s : Fin (2 ^ m / 2) := ⟨(r.val + i.val * n₁) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
    let k : Fin (2 ^ m / 2) := finCongr hn (finProdFinEquiv (i, j))
    s = r + iS ∧ s - iS = r ∧ s + jS = r + k ∧
      (⟨(s.val + j.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ : Fin (2 ^ m / 2)) =
        r + k := by
  have hpos : 0 < 2 ^ m / 2 := Nat.zero_lt_of_lt r.isLt
  have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt hpos⟩
  have hs : (⟨(r.val + i.val * n₁) % (2 ^ m / 2), Nat.mod_lt _ hpos⟩ : Fin (2 ^ m / 2)) =
      r + ⟨i.val * n₁, hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩ :=
    Fin.ext (by simp [Fin.add_def])
  have hsj : (⟨(r.val + i.val * n₁) % (2 ^ m / 2), Nat.mod_lt _ hpos⟩ : Fin (2 ^ m / 2)) +
      ⟨j.val, lt_of_lt_of_le j.isLt (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩ =
      r + finCongr hn (finProdFinEquiv (i, j)) :=
    Fin.ext (by simp [Fin.add_def, add_comm, add_left_comm, mul_comm])
  exact ⟨hs, by rw [hs, add_sub_cancel_right], hsj,
    Fin.ext (by simpa [Fin.add_def] using congrArg Fin.val hsj)⟩

private theorem rotStep_ckks_phase_and_error_le {m q : ℕ} (b ℓ B_ksk : ℕ)
    (n step : ℕ) (hq : 1 < n → 0 < q ∧ q ≤ 2 ^ (ℓ * b)) (i : Fin n)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (keys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hk : ∀ u : Fin n, 0 < u.val →
      IsKSK b s (galoisAutomorph (5 ^ (u.val * step)) (Odd.pow odd_five) s) (keys u) (e_ksk u))
    (he_bd : ∀ u : Fin n, 0 < u.val → ∀ j r, |(e_ksk u j).coeffs r| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (msg + err)) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (rotStep b ℓ (i.val * step) (keys i) ct).phase s =
        castPoly (galoisAutomorph (5 ^ (i.val * step)) (Odd.pow odd_five) msg +
          (galoisAutomorph (5 ^ (i.val * step)) (Odd.pow odd_five) err - e_ks)) ∧
      ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e_ks r‖ ≤
        if i.val = 0 then 0
        else ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
          ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
  by_cases h : i.val = 0
  · refine ⟨0, ?_, fun r => by simp [h]⟩
    simp only [h, zero_mul, rotStep_zero, pow_zero, galoisAutomorph_one, sub_zero, hph]
  · by_cases hs : step = 0
    · refine ⟨0, ?_, fun r => ?_⟩
      · simp only [hs, mul_zero, rotStep_zero, pow_zero, galoisAutomorph_one, sub_zero, hph]
      · simp only [map_zero, Pi.zero_apply, norm_zero, h, ↓reduceIte]
        positivity
    · have ⟨hq_pos, hq_le⟩ := hq (by omega)
      have _ : NeZero q := ⟨Nat.ne_of_gt hq_pos⟩
      have hpos : 0 < i.val := Nat.pos_of_ne_zero h
      obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hq_le _
        (Odd.pow odd_five) s _ _ (hk i hpos) (he_bd i hpos) ct
      refine ⟨_, ?_, fun r => by
        simp only [h, ↓reduceIte]
        exact norm_embedInt_ks_le (pow_ne_zero m two_ne_zero) _ hks_bd r⟩
      rw [rotStep_of_ne_zero b ℓ (Nat.mul_ne_zero h hs), hks_ph, hph, ← mapPoly_galoisAutomorph]
      simp only [castPoly, map_add, map_sub, add_sub_assoc]

/-! ### 1. Exact Plaintext BSGS Canonical-Embedding Identity -/

/-- Exact plaintext-level BSGS canonical-embedding identity over `ℂ`: when `n₂ * n₁ = 2 ^ m / 2`
and `preDiag i j` encodes diagonal `i * n₁ + j` pre-rotated backward by `-i * n₁`, i.e.,
`canonicalEmbed (preDiag i j) r = M (r - i * n₁) (r + j)`, applying `canonicalEmbed` to
`RLWE.bsgsPoly preDiag p` equals `M *ᵥ canonicalEmbed p`. -/
theorem canonicalEmbed_bsgsPoly_eq_mulVec {m n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℂ (2 ^ m))
    (hdiag : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (preDiag i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (p : Negacyclic ℂ (2 ^ m)) :
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (bsgsPoly preDiag p) =
      M.mulVec (canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p) := by
  rw [bsgsPoly_eq_nested, diagMatVec_eq_mulVec]
  funext r
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) r)
  let e : Fin n₂ × Fin n₁ ≃ Fin (2 ^ m / 2) := finProdFinEquiv.trans (finCongr hn)
  simp only [map_sum, Finset.sum_apply, canonicalEmbed_automorph_five_pow hm, map_mul,
    Pi.mul_apply, hdiag, diagMatVec_apply]
  have hterm (i : Fin n₂) (j : Fin n₁) :
      let s : Fin (2 ^ m / 2) :=
        ⟨(r.val + i.val * n₁) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
      M (s - ⟨i.val * n₁,
          hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
        (s + ⟨j.val, lt_of_lt_of_le j.isLt
          (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩) *
        canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p
          ⟨(s.val + j.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ =
        M r (r + e (i, j)) *
          canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p (r + e (i, j)) := by
    dsimp only
    obtain ⟨_, hsub, hadd, hidx⟩ := bsgs_slot_eq hn i j r
    rw [hsub, hadd, hidx]
    rfl
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e (fun x => M r (r + e x) *
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p (r + e x))
    (fun k => M r (r + k) * canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p (r + k))
    fun _ => rfl

/-! ### 2. Homomorphic BSGS Phase and Canonical-Embedding Error Bounds -/

/-- Homomorphic `RLWE.bsgsDiag` phase and rotation-aware canonical-embedding error bound under
exact pre-rotated integer diagonals `preDiag i j`: key switching is skipped at `j = 0` and
`i = 0`, and the `n₂ - 1` giant-step key switches contribute `((n₂ - 1) : ℝ) * B_ks` unmultiplied
by `‖M‖`. At `m = 0` (`n₂ * n₁ = 0`) all key, modulus, and phase hypotheses are vacuously gated by
`1 ≤ m →`; at `m = 1, n₁ = n₂ = 1` no key switching occurs. -/
theorem bsgsDiag_phase_and_error_le {m q n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk : ℕ) (hq : 1 ≤ m → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 1 ≤ m → ∀ j : Fin n₁, 0 < j.val →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (hgiant : 1 ≤ m → ∀ i : Fin n₂, 0 < i.val →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s)
        (giantKeys i) (e_giant i))
    (he_baby : 1 ≤ m → ∀ j : Fin n₁, 0 < j.val → ∀ k r, |(e_baby j k).coeffs r| ≤ B_ksk)
    (he_giant : 1 ≤ m → ∀ i : Fin n₂, 0 < i.val → ∀ k r, |(e_giant i k).coeffs r| ≤ B_ksk)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m)) {B_err : ℝ}
    (hph : 1 ≤ m → ct.phase s = castPoly (msg + err))
    (hBerr : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err r‖ ≤ B_err) :
    let hd := pow_ne_zero m two_ne_zero
    let B_ks := ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
    ∃ msg_out err_out : Negacyclic ℤ (2 ^ m),
      (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct).phase s =
        castPoly (msg_out + err_out) ∧
      embedInt hd msg_out = M.mulVec (embedInt hd msg) ∧
      ∀ r : Fin (2 ^ m / 2), ‖embedInt hd err_out r‖ ≤
        (∑ c : Fin (2 ^ m / 2), ‖M r c‖) * B_err +
          (∑ i : Fin n₂, ∑ j : Fin n₁,
            if j.val = 0 then 0 else ‖M r (r + finCongr hn (finProdFinEquiv (i, j)))‖) * B_ks +
          ((n₂ - 1 : ℕ) : ℝ) * B_ks := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, 0, ?_, funext fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    rcases Nat.mul_eq_zero.mp hn with rfl | rfl <;> simp [bsgsDiag, rotStep, Ciphertext.phase]
  choose e_b hbaby_ph hbaby_bd using fun j : Fin n₁ => by
    simpa only [mul_one] using rotStep_ckks_phase_and_error_le b ℓ B_ksk n₁ 1
      (fun h => hq hm (Or.inl h)) j s babyKeys e_baby (by simpa only [mul_one] using hbaby hm)
      (he_baby hm) ct msg err (hph hm)
  let inner (i : Fin n₂) : Ciphertext (2 ^ m) q :=
    ⟨∑ j : Fin n₁, ((rotStep b ℓ j.val (babyKeys j) ct).mulConst (castPoly (preDiag i j))).mask,
     ∑ j : Fin n₁, ((rotStep b ℓ j.val (babyKeys j) ct).mulConst (castPoly (preDiag i j))).body⟩
  let m_in (i : Fin n₂) :=
    ∑ j : Fin n₁, preDiag i j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) msg
  let e_in (i : Fin n₂) :=
    ∑ j : Fin n₁, preDiag i j * (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) err - e_b j)
  have hinner (i : Fin n₂) : (inner i).phase s = castPoly (m_in i + e_in i) := by
    simp only [Ciphertext.phase, inner, m_in, e_in, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [← Ciphertext.phase, Ciphertext.phase_mulConst, hbaby_ph j, ← map_mul, mul_add],
      ← map_sum, Finset.sum_add_distrib]
  choose e_g hgiant_ph hgiant_bd using fun i : Fin n₂ =>
    rotStep_ckks_phase_and_error_le b ℓ B_ksk n₂ n₁ (fun h => hq hm (Or.inr h)) i s giantKeys
      e_giant (hgiant hm) (he_giant hm) (inner i) (m_in i) (e_in i) (hinner i)
  refine ⟨bsgsPoly preDiag msg,
    ∑ i : Fin n₂, (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (e_in i) - e_g i),
    ?_, ?_, fun r => ?_⟩
  · simp only [Ciphertext.phase, bsgsDiag, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => by rw [← Ciphertext.phase, hgiant_ph i],
      ← map_sum, Finset.sum_add_distrib]
    simp only [bsgsPoly_eq_nested, m_in]
  · rw [funext (embedInt_apply _ _), funext (embedInt_apply _ _)]
    simpa only [mapPoly_bsgsPoly] using
      canonicalEmbed_bsgsPoly_eq_mulVec hn M (fun i j => mapPoly (Int.castRingHom ℂ)
        (preDiag i j)) (fun i j r => (embedInt_apply _ _ _).symm.trans (hM i j r)) _
  · have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)⟩
    simp only [Finset.sum_sub_distrib, map_sub, Pi.sub_apply, map_sum, Finset.sum_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ => hgiant_bd i r).trans_eq
        (by rw [sum_ite_val_eq_zero, nsmul_eq_mul]))))
    rw [← Fintype.sum_equiv (Equiv.addLeft r) (fun k => ‖M r (r + k)‖) _ (fun _ => rfl),
      ← Fintype.sum_equiv (finProdFinEquiv.trans (finCongr hn)) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow hm, e_in,
      map_sum, Finset.sum_apply, Equiv.trans_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    obtain ⟨_, hsub, hadd, _⟩ := bsgs_slot_eq hn i j r
    rw [map_mul, map_mul, Pi.mul_apply, norm_mul, ← embedInt_apply, hM, hsub, hadd, map_sub,
      map_sub, Pi.sub_apply, show ∀ a b c : ℝ, a * b + (if j.val = 0 then 0 else a) * c =
        a * (b + if j.val = 0 then 0 else c) from fun _ _ _ => by split_ifs <;> ring]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (by simpa only
      [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow hm] using hBerr _)
      (by simpa only [← embedInt_apply] using hbaby_bd j _))) (norm_nonneg _)

/-- Rotation-aware slotwise canonical-embedding error bound matching
`bsgsDiag_approx_phase_and_error_le` for approximate pre-rotated diagonals with error `ε_diag`,
message embedding bound `B_msg`, input error embedding bound `B_err`, and key-switching error bound
`B_ksk`. -/
@[expose] noncomputable def bsgsDiagApproxErrBound {m n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk : ℕ) (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (ε_diag B_msg B_err : ℝ) (r : Fin (2 ^ m / 2)) : ℝ :=
  let h := ((2 ^ m / 2 : ℕ) : ℝ)
  let B_ks := ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
    ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
  h * ε_diag * B_msg +
    ((∑ c : Fin (2 ^ m / 2), ‖M_target r c‖) + h * ε_diag) * B_err +
    ((∑ i : Fin n₂, ∑ j : Fin n₁,
      if j.val = 0 then 0
      else ‖M_target r (r + finCongr hn (finProdFinEquiv (i, j)))‖) +
      ((n₂ * (n₁ - 1) : ℕ) : ℝ) * ε_diag + ((n₂ - 1 : ℕ) : ℝ)) * B_ks

/-- Nonnegativity of `bsgsDiagApproxErrBound` whenever `0 ≤ ε_diag`, `0 ≤ B_msg` when `ε_diag ≠ 0`,
and `0 ≤ B_err` when `ε_diag ≠ 0` or row `r` of `M_target` is nonzero. -/
theorem bsgsDiagApproxErrBound_nonneg {m n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk : ℕ) (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    {ε_diag B_msg B_err : ℝ} {r : Fin (2 ^ m / 2)} (hε : 0 ≤ ε_diag)
    (hM : ε_diag ≠ 0 → 0 ≤ B_msg) (hE : (ε_diag ≠ 0 ∨ ∃ c, M_target r c ≠ 0) → 0 ≤ B_err) :
    0 ≤ bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err r := by
  unfold bsgsDiagApproxErrBound
  have ht1 : 0 ≤ ((2 ^ m / 2 : ℕ) : ℝ) * ε_diag * B_msg := by
    rcases eq_or_ne ε_diag 0 with rfl | hε0
    · simp
    · exact mul_nonneg (by positivity) (hM hε0)
  have ht2 : 0 ≤ ((∑ c : Fin (2 ^ m / 2), ‖M_target r c‖) +
      ((2 ^ m / 2 : ℕ) : ℝ) * ε_diag) * B_err := by
    by_cases h : ε_diag ≠ 0 ∨ ∃ c, M_target r c ≠ 0
    · exact mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (by positivity)) (hE h)
    · push Not at h
      simp [h.1, h.2]
  exact add_nonneg (add_nonneg ht1 ht2) (mul_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by positivity)) (by positivity)) (by positivity))

/-- Homomorphic `RLWE.bsgsDiag` phase and canonical-embedding error bound when `preDiag i j`
approximates diagonal `i * n₁ + j` of `M_target` (pre-rotated by `-i * n₁`) within `ε_diag`,
directly applicable to rounded `CKKS.encode` diagonals. -/
theorem bsgsDiag_approx_phase_and_error_le {m q n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk : ℕ) (hq : 1 ≤ m → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 1 ≤ m → ∀ j : Fin n₁, 0 < j.val →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (hgiant : 1 ≤ m → ∀ i : Fin n₂, 0 < i.val →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s)
        (giantKeys i) (e_giant i))
    (he_baby : 1 ≤ m → ∀ j : Fin n₁, 0 < j.val → ∀ k r, |(e_baby j k).coeffs r| ≤ B_ksk)
    (he_giant : 1 ≤ m → ∀ i : Fin n₂, 0 < i.val → ∀ k r, |(e_giant i k).coeffs r| ≤ B_ksk)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : 1 ≤ m → ct.phase s = castPoly (msg + err))
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBerr : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err r‖ ≤ B_err) :
    let hd := pow_ne_zero m two_ne_zero
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct).phase s = castPoly v_out ∧
      ∀ r : Fin (2 ^ m / 2),
        ‖embedInt hd v_out r - M_target.mulVec (embedInt hd msg) r‖ ≤
          bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err r := by
  let hd := pow_ne_zero m two_ne_zero
  let e : Fin n₂ × Fin n₁ ≃ Fin (2 ^ m / 2) := finProdFinEquiv.trans (finCongr hn)
  let iOff (p : Fin n₂ × Fin n₁) : Fin (2 ^ m / 2) :=
    ⟨p.1.val * n₁, hn ▸ Nat.mul_lt_mul_of_pos_right p.1.isLt (Nat.zero_lt_of_lt p.2.isLt)⟩
  let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ := Matrix.of fun r c =>
    embedInt hd (preDiag (e.symm (c - r)).1 (e.symm (c - r)).2) (r + iOff (e.symm (c - r)))
  have hM (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)) : embedInt hd (preDiag i j) r =
      M (r - iOff (i, j)) (r + ⟨j.val, lt_of_lt_of_le j.isLt
        (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩) := by
    have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)⟩
    obtain ⟨hs, _, hadd, _⟩ := bsgs_slot_eq hn i j (r - iOff (i, j))
    rw [hs, sub_add_cancel] at hadd
    have hcr : (r + ⟨j.val, _⟩) - (r - iOff (i, j)) = e (i, j) :=
      (congrArg (· - (r - iOff (i, j))) hadd).trans (add_sub_cancel_left _ _)
    simp only [M, Matrix.of_apply, hcr, Equiv.symm_apply_apply, sub_add_cancel]
  obtain ⟨msg_out, err_out, hphase, hmsg_eq, herr_bd⟩ := bsgsDiag_phase_and_error_le hn
    b ℓ B_ksk hq s babyKeys giantKeys e_baby e_giant hbaby hgiant he_baby he_giant
    preDiag M hM ct msg err hph hBerr
  refine ⟨msg_out + err_out, hphase, fun r => ?_⟩
  have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)⟩
  have hdiff (c : Fin (2 ^ m / 2)) : ‖M r c - M_target r c‖ ≤ ε_diag := by
    let p := e.symm (c - r)
    obtain ⟨hs, hsub, hadd, _⟩ := bsgs_slot_eq hn p.1 p.2 r
    rw [hs] at hsub hadd
    have hadd' : _ = c :=
      hadd.trans ((congrArg (r + ·) (e.apply_symm_apply (c - r))).trans (add_sub_cancel _ _))
    simpa only [M, Matrix.of_apply, iOff, p, hsub, hadd'] using happrox p.1 p.2 (r + iOff p)
  have hrow := sum_norm_row_le_of_approx M M_target r hdiff
  have hbaby_row : (∑ i : Fin n₂, ∑ j : Fin n₁, if j.val = 0 then 0 else ‖M r (r + e (i, j))‖) ≤
      (∑ i : Fin n₂, ∑ j : Fin n₁, if j.val = 0 then 0 else ‖M_target r (r + e (i, j))‖) +
        ((n₂ * (n₁ - 1) : ℕ) : ℝ) * ε_diag :=
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      show (if j.val = 0 then (0 : ℝ) else ‖M r (r + e (i, j))‖) ≤
          (if j.val = 0 then 0 else ‖M_target r (r + e (i, j))‖) +
            (if j.val = 0 then 0 else ε_diag) by
        split_ifs
        · simp
        · linarith [norm_sub_norm_le (M r (r + e (i, j))) (M_target r (r + e (i, j))),
            hdiff (r + e (i, j))]).trans_eq (by
      simp_rw [Finset.sum_add_distrib, sum_ite_val_eq_zero, nsmul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_assoc])
  have hmv := norm_mulVec_sub_le_of_approx M M_target (embedInt hd msg) r hdiff hmsg
  have herr_r := (herr_bd r).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hrow ((norm_nonneg _).trans (hBerr r)))
    (mul_le_mul_of_nonneg_right hbaby_row (by positivity))) le_rfl)
  simp only [add_assoc, ← add_mul, e, Equiv.trans_apply] at herr_r
  simp only [map_add, Pi.add_apply, hmsg_eq, ← sub_add_eq_add_sub, bsgsDiagApproxErrBound]
  exact (norm_add_le _ _).trans (by linarith [hmv, herr_r])

/-! ### 3. Concrete Non-Circulant Witness (`m = 3`, `N = 4` Slots, `n₁ = n₂ = 2`) -/

-- Witness: Non-collapsed `m = 3` (`d = 8`, `N = 4` complex slots, `n₁ = n₂ = 2`, only `2` active
-- rotation keys), dense non-circulant `4 × 4` matrix `M_target` (`M_target 0 2 ≠ M_target 2 0`,
-- exercising the pre-rotation index `r - i * n₁` via non-constant diagonal `preDiag 1 0 = 2 • X`)
-- with nonzero approximation error `ε_diag = 1 / 100`, non-constant `msg`, and nonzero `err` /
-- KSK noise (`B_err = B_ksk = 1`), proving end-to-end CKKS decryption error `≤ 1 / 5` on `Δ = 10⁵`.
private example :
    let hd := pow_ne_zero 3 two_ne_zero
    let preDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 :=
      ![![(10 : ℤ) • 1, (3 : ℤ) • 1],
        ![Negacyclic.ofCoeffs ![0, 2, 0, 0, 0, 0, 0, 0], (1 : ℤ) • 1]]
    let M_target : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r c =>
      let k := c - r
      embedInt hd (preDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)
        (r + ⟨k.val / 2 * 2, by omega⟩) + (1 / 100 : ℂ)
    let s : Negacyclic (ZMod 16777216) 8 :=
      castPoly (Negacyclic.ofCoeffs ![1, 1, 0, 0, 0, 0, 0, 0])
    let babyKeys : Fin 2 → KeySwitchKey 8 16777216 12 := fun j =>
      kskEncrypt 2 s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (fun _ => 1)
        (fun _ => (1 : ℤ) • 1)
    let giantKeys : Fin 2 → KeySwitchKey 8 16777216 12 := fun i =>
      kskEncrypt 2 s (galoisAutomorph (5 ^ (i.val * 2)) (Odd.pow odd_five) s) (fun _ => 1)
        (fun _ => (1 : ℤ) • 1)
    let msg : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![100000, 10000, 0, 0, 0, 0, 0, 0]
    M_target 0 1 ≠ 0 ∧ M_target 0 2 ≠ M_target 2 0 ∧
      ∀ r : Fin 4,
        ‖decrypt hd 100000 s (bsgsDiag 2 12 2 2 babyKeys giantKeys preDiag
            ⟨1, s + castPoly (msg + (1 : ℤ) • 1)⟩) r -
          (100000 : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) r‖ ≤ 1 / 5 := by
  intro hd preDiag M_target s babyKeys giantKeys msg
  have happrox (i j : Fin 2) (r : Fin 4) : ‖embedInt hd (preDiag i j) r -
      M_target (r - ⟨i.val * 2, by omega⟩) (r + ⟨j.val, by omega⟩)‖ ≤ (1 / 100 : ℝ) := by
    have hcr : (r + ⟨j.val, by omega⟩ : Fin 4) - (r - ⟨i.val * 2, by omega⟩) =
        ⟨i.val * 2 + j.val, by omega⟩ := by fin_cases i <;> fin_cases j <;> fin_cases r <;> decide
    simp [M_target, hcr, show (i.val * 2 + j.val) / 2 = i.val by omega,
      show (i.val * 2 + j.val) % 2 = j.val by omega]
  have hmsg (r : Fin 4) : ‖embedInt hd msg r‖ ≤ (110000 : ℝ) :=
    (embedInt_apply hd msg r ▸ norm_canonicalEmbed_le_sum 8 hd _ r).trans
      (by norm_num [Fin.sum_univ_eight, msg, coeffs_mapPoly])
  obtain ⟨v_out, hph, herr_bd⟩ := bsgsDiag_approx_phase_and_error_le (m := 3) (q := 16777216)
    (n₁ := 2) (n₂ := 2) rfl 2 12 1 (fun _ _ => by decide) s babyKeys giantKeys
    (fun _ _ => (1 : ℤ) • 1) (fun _ _ => (1 : ℤ) • 1) (fun _ _ _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ _ _ r => by fin_cases r <;> decide)
    (fun _ _ _ _ r => by fin_cases r <;> decide) preDiag M_target (ε_diag := 1 / 100)
    (B_msg := 110000) (B_err := 1) happrox ⟨1, s + castPoly (msg + (1 : ℤ) • 1)⟩ msg
    ((1 : ℤ) • 1) (fun _ => by simp [Ciphertext.phase]) hmsg (fun _ => by simp)
  let dVal : Fin 4 → ℝ := ![10, 3, 2, 1]
  have hpre (k : Fin 4) : ∑ t : Fin 8, ‖(mapPoly (Int.castRingHom ℂ)
      (preDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)).coeffs t‖ ≤ dVal k := by
    fin_cases k <;> norm_num [Fin.sum_univ_eight, preDiag, dVal, coeffs_mapPoly]
  have hbd (r c : Fin 4) : ‖M_target r c‖ ≤ dVal (c - r) + 1 / 100 :=
    (norm_add_le _ _).trans (add_le_add ((embedInt_apply hd _ _ ▸
      norm_canonicalEmbed_le_sum 8 hd _ _).trans (hpre (c - r))) (by norm_num))
  have hrow (r : Fin 4) : ∑ c : Fin 4, ‖M_target r c‖ ≤ 17 := (Finset.sum_le_sum fun c _ =>
    hbd r c).trans (by fin_cases r <;> norm_num [Fin.sum_univ_four, dVal])
  have herr20k (r : Fin 4) :
      ‖embedInt hd v_out r - M_target.mulVec (embedInt hd msg) r‖ ≤ 20000 :=
    (herr_bd r).trans (by
      have h01 := add_le_add (hbd r (r + 1)) (hbd r (r + 3))
      norm_num [bsgsDiagApproxErrBound, add_sub_cancel_left, finProdFinEquiv, dVal] at h01 ⊢
      linarith [show ∑ c : Fin (2 ^ 3 / 2), ‖M_target r c‖ ≤ 17 from hrow r])
  have hnowrap (i : Fin 8) : |(v_out.coeffs i : ℝ)| < (16777216 : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx (m := 3) (by decide) (Δ := 1) (M := 1870000) (E := 20000)
      (by norm_num) v_out (M_target.mulVec (embedInt hd msg)) (fun r =>
        (norm_sum_le Finset.univ fun c => M_target r c * embedInt hd msg c).trans
          (((Finset.sum_le_sum fun c _ => (norm_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left (hmsg c) (norm_nonneg _))).trans_eq
            (Finset.sum_mul _ _ _).symm).trans (by linarith [hrow r])))
      (fun r => by simpa only [Complex.ofReal_one, one_mul] using herr20k r) i).trans_lt
      (by norm_num)
  have hnc : M_target 0 2 ≠ M_target 2 0 := fun heq => by
    have hev (x : Fin 4) : embedInt hd (preDiag 1 0) x = 2 * root 8 x := by
      rw [embedInt_apply (d := 8), canonicalEmbed_apply]
      simp [Fin.sum_univ_eight, preDiag, coeffs_mapPoly]
    rw [show M_target 0 2 = embedInt hd (preDiag 1 0) (2 : Fin 4) + 1 / 100 from rfl,
      show M_target 2 0 = embedInt hd (preDiag 1 0) (0 : Fin 4) + 1 / 100 from rfl, hev, hev] at heq
    exact absurd (root_injective (m := 3) (by decide)
      (show root 8 (2 : Fin 4) = root 8 (0 : Fin 4) by linear_combination heq / 2)) (by decide)
  refine ⟨by norm_num [M_target, preDiag, embedInt_apply], hnc, fun r =>
    (decrypt_approx_error_le hd (Δ := 100000) (by norm_num) s _ v_out
      (fun r => (100000 : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) r) (B := 20000) hph hnowrap
      (fun r => by simpa [← mul_assoc] using herr20k r) r).trans (by norm_num)⟩

end Cslib.Crypto.RLWE.CKKS
