/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.WatersIBE.Coupling
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Adaptive-ID IND-ID-CPA Security of Waters-Style IBE under Decision BDH

This module formalizes an **unregistered development step** toward standard-model adaptive-ID
IND-ID-CPA security for the Waters-style IBE schemes in `WatersIBE.Scheme` under the Decision
Bilinear Diffie–Hellman assumption (`PairingGroupFamily.DecisionBDH`), following Waters
(EUROCRYPT 2005) with the non-aborting partition analysis of Bellare and Ristenpart
(EUROCRYPT 2009); primary-source verification of exact section/theorem locators and
`register_result` / `references.bib` registration remain open under `#5293`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE`: adaptive-ID
  IND-ID-CPA security (`Encryption.IBESemanticOn`) of `watersEncodedIBE` for canonical `G_T`
  messages accepted by a polynomial-time sound membership test `isElemT`.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE`: adaptive-ID IND-ID-CPA
  security of single-bit `watersBitIBE`.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE`: adaptive-ID IND-ID-CPA
  security of bitwise equal-length-word `watersWordIBE` via a coordinate hybrid reduction.

## Deviations from Waters (2005) and Bellare–Ristenpart (2009)

* **Deterministic group schedule:** `DecisionBDH` and the IBE schemes take a deterministic
  polynomial-time description schedule `d : ℕ → P.G₀.Desc` (`PMF.pure (d n)`) rather than a
  randomized PPT group generator.
* **Asymmetric pairing layout and unused `G₀`-side `mpk` vector:** the scheme and reduction work
  over an asymmetric `PairingGroupFamily` `G₀ × G₁ → G_T` with secret keys in `G₀ × G₀` and
  ciphertexts in `G_T × G₁ × G₁`; `packMPK` includes the `G₀`-side hash vector `(u'_0, u₀)` even
  though encryption only reads `(u'_1, u₁)`.
* **Approximate exponent sampling:** setup, key extraction, encryption, and the DBDH simulator draw
  exponents via `P.G₀.sampleExp n (d n)`, which has `1 / 2 ^ n` statistical-distance slack from
  exact uniform on `ZMod q` (including `0 mod q`), rather than exact uniform sampling.
* **Fixed-length bitstring identities and message encoding:** identities are length-`ℓ n`
  bitstrings, `watersEncodedIBE` checks message validity with an explicit `isElemT` predicate, and
  `watersWordIBE` encrypts arbitrary `List Bool` messages bitwise via `0` vs `P.GT.generator`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; primary source not locally inspected for section/theorem locators; tracked in
  `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  primary source not locally inspected for section/theorem locators; tracked in `#5293`).
-/

public section

namespace Cslib.Crypto

open Cslib Probability Turing.MultiTapeTM Encryption WatersIBE
open scoped ENNReal NNReal PairingGroupFamily

/-! ### Part 1: Decoupling Bounds and Adaptive Encoded-Message Security -/

private theorem poly_monomial_bound (f : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ C D, ∀ n, f n ≤ C * (n + 1) ^ D := by
  obtain ⟨C, D, hle⟩ := hf.polyBounded_length.exists_le
  exact ⟨C, D, fun n => by simpa only [encUnary_apply, List.length_replicate] using hle n⟩

private theorem waters_poly_div_two_pow_eventually_le (C D C' D' : ℕ) :
    ∀ᶠ n in Filter.atTop,
      ((C * (n + 1) ^ D : ℕ) : ℝ≥0) / 2 ^ n ≤
        ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0)⁻¹ := by
  have hneg := negligible_iff_eventually_lt_inv_pow.mp
    (negligible_geometric (by norm_num : (2⁻¹ : ℝ≥0) < 1)) (D + D' + 1)
  filter_upwards [hneg, Filter.eventually_ge_atTop (C * 2 ^ (D + D') * 8 * (C' + 1) + 1)]
    with n hlt hn
  have h2_lt : ((n : ℝ≥0) ^ (D + D' + 1)) < 2 ^ n := by
    rw [inv_pow, one_div, inv_lt_inv₀ (pow_pos (by norm_num) _)
      (pow_pos (by exact_mod_cast (by omega : 1 ≤ n)) _)] at hlt
    exact hlt
  have hpowLe : (n + 1) ^ D * (n + 1) ^ D' ≤ 2 ^ (D + D') * n ^ (D + D') := by
    rw [← pow_add, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) _
  have hmul : (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D') ≤ n * n ^ (D + D') :=
    calc _ = C * (8 * (C' + 1)) * ((n + 1) ^ D * (n + 1) ^ D') := by rw [Nat.mul_mul_mul_comm]
      _ ≤ C * (8 * (C' + 1)) * (2 ^ (D + D') * n ^ (D + D')) := Nat.mul_le_mul_left _ hpowLe
      _ = C * 2 ^ (D + D') * 8 * (C' + 1) * n ^ (D + D') := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc C 8, Nat.mul_right_comm (C * 8) (C' + 1),
            Nat.mul_right_comm C 8]
      _ ≤ n * n ^ (D + D') := Nat.mul_le_mul_right _ (by omega)
  have hpowN : (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D') ≤ 2 ^ n := by
    have h1 : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) * ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) < 2 ^ n :=
      (by exact_mod_cast hmul : _ ≤ ((n * n ^ (D + D') : ℕ) : ℝ≥0)).trans_lt
        (by simpa only [Nat.cast_mul, Nat.cast_pow, pow_succ'] using h2_lt)
    exact_mod_cast h1.le
  rw [div_le_iff₀ (pow_pos (by norm_num) _),
    le_inv_mul_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 7) (Nat.succ_pos _))
      (Nat.pow_pos (Nat.succ_pos _)))), mul_comm]
  exact_mod_cast hpowN

private theorem waters_group_order_eventually_gt (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n)) (C D : ℕ) :
    ∀ᶠ n in Filter.atTop, C * (n + 1) ^ D < P.G₀.order (d n) := by
  have hneg := negligible_iff_eventually_lt_inv_pow.mp hDBDH.negligible_inv_order (D + 1)
  filter_upwards [hneg, Filter.eventually_ge_atTop (C * 2 ^ D + 1)] with n hlt hn
  have hq_pos : (0 : ℝ≥0) < P.G₀.order (d n) := by exact_mod_cast (P.G₀.prime_order (d n)).pos
  have hn_pos : (0 : ℝ≥0) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlt' : (n : ℝ≥0) ^ (D + 1) < P.G₀.order (d n) := by
    rwa [one_div, inv_lt_inv₀ hq_pos (pow_pos hn_pos _)] at hlt
  have hleN : C * (n + 1) ^ D ≤ n ^ (D + 1) :=
    calc C * (n + 1) ^ D ≤ C * (2 * n) ^ D := by gcongr; omega
      _ = (C * 2 ^ D) * n ^ D := by rw [mul_pow, ← Nat.mul_assoc]
      _ ≤ n * n ^ D := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (D + 1) := by rw [pow_succ']
  exact_mod_cast lt_of_le_of_lt (by exact_mod_cast hleN : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) ≤ _) hlt'

private theorem waters_ibe_unif_adv_lo (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k n : ℕ) (hn1 : 1 ≤ n)
    (hnadv : 1 / (n : ℝ≥0) ^ k ≤ Game.advantage
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval)
    (herr1 : (2 * ((4 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0)) / 2 ^ n ≤
      ((8 * (n + 1) ^ k : ℕ) : ℝ≥0)⁻¹) :
    ((3 : ℝ≥0) / 4) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) := by
  have hstep {a b c d : Game} {e x : ℝ≥0}
      (hlo : x ≤ Game.advantage a b) (h0 : Game.advantage a c ≤ e) (h1 : Game.advantage b d ≤ e)
      (he : 2 * e ≤ (4 : ℝ≥0)⁻¹ * x) : ((3 : ℝ≥0) / 4) * x ≤ Game.advantage c d := by
    have htri := (Game.advantage_triangle a d b).trans (add_le_add
      ((Game.advantage_triangle a c d).trans (add_le_add h0 le_rfl))
      ((Game.advantage_comm d b).trans_le h1))
    have hsum := hlo.trans (htri.trans ((le_of_eq (by
      rw [add_right_comm, ← two_mul, add_comm (2 * e)])).trans (add_le_add le_rfl he)))
    exact le_of_add_le_add_right (a := (4 : ℝ≥0)⁻¹ * x) <|
      (show ((3 : ℝ≥0) / 4) * x + (4 : ℝ≥0)⁻¹ * x = x by
        rw [← add_mul, show (3 : ℝ≥0) / 4 + 4⁻¹ = 1 by norm_num, one_mul]).trans_le hsum
  have hdr_le : 2 * (((4 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / 2 ^ n) ≤
      (4 : ℝ≥0)⁻¹ * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ := by
    rw [← mul_div_assoc]
    refine herr1.trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) (by norm_num)) bot_le
  exact hstep ((inv_anti₀ (pow_pos (by exact_mod_cast hn1 : (0 : ℝ≥0) < n) k)
      (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) k :
        (n : ℝ≥0) ^ k ≤ (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0))).trans
      (by simpa only [one_div] using hnadv))
    (advantage_privateIBEGameOn_watersIBEUnifGame_le_at P hisElem_sound (B.at n) false)
    (advantage_privateIBEGameOn_watersIBEUnifGame_le_at P hisElem_sound (B.at n) true)
    hdr_le

private theorem waters_dbdh_step_at_n (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k cLm dLm n : ℕ)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hm_gt : 8 * (B.qChoose n + B.qGuess n + 1) * (n + 1) ^ k <
      Cslib.Probability.dyadicSize (M_bound n))
    (hLm_le : Cslib.Probability.dyadicSize (ℓ n) * Cslib.Probability.dyadicSize (M_bound n) ≤
      cLm * (n + 1) ^ dLm)
    (hunif_lo : ((3 : ℝ≥0) / 4) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n))
    (herr2 : 2 * (((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ) / 2 ^ n) ≤
      (((8 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹) :
    ((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
      Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) := by
  let L := Cslib.Probability.dyadicSize (ℓ n)
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
  let step : ℝ := (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹
  have hLpos : 0 < L := Cslib.Probability.dyadicSize_pos _
  have hmpos : 0 < m := Cslib.Probability.dyadicSize_pos _
  have hdec := waters_decouple_window_at P hisElem_sound (M_bound := M_bound) (B.at n) hq
  have hsumHi := waters_dbdh_adv_sum_hi_at P M_bound hisElem_sound (B.at n)
  have hδ_le : (((B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) : ℝ) ≤
      (8 : ℝ)⁻¹ * step := by
    have h1 : (B.qChoose n + B.qGuess n) * (8 * (n + 1) ^ k) ≤ m := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.le_succ _))).trans hm_gt.le
    have h2 : ((B.qChoose n + B.qGuess n : ℕ) : ℝ) / (m : ℝ) ≤
        (8 : ℝ)⁻¹ * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hmpos), ← mul_inv, mul_comm,
        le_mul_inv_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos n))))]
      exact_mod_cast h1
    simpa only [step, γ, Nat.cast_mul, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv,
      NNReal.coe_natCast, div_eq_mul_inv, mul_inv, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg γ)
  have hgamma_floor : (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ ≤ (γ : ℝ) := by
    simpa only [γ, NNReal.coe_inv, NNReal.coe_natCast] using inv_anti₀
      (Nat.cast_pos.mpr (Nat.mul_pos hLpos hmpos))
      (Nat.cast_le.mpr (hLm_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
  have hinv_le (a : ℕ) : (((a * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹ ≤
      (a : ℝ)⁻¹ * step := by
    rw [show a * (cLm + 1) * (n + 1) ^ (dLm + k) = a * (((cLm + 1) * (n + 1) ^ dLm) * (n + 1) ^ k)
        from by rw [pow_add, Nat.mul_assoc a, ← Nat.mul_assoc (cLm + 1)],
      Nat.cast_mul a, Nat.cast_mul ((cLm + 1) * (n + 1) ^ dLm), mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hgamma_floor (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have herr2' : 2 * (((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ) / 2 ^ n) ≤ (8 : ℝ)⁻¹ * step :=
    herr2.trans (by simpa only [Nat.cast_ofNat] using hinv_le 8)
  have h64 : (((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ * step :=
    (hinv_le 64).trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ (by norm_num) (by norm_num))
      (mul_nonneg (NNReal.coe_nonneg γ) (inv_nonneg.mpr (Nat.cast_nonneg _))))
  have h1 : (3 : ℝ) / 4 * step ≤
      (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) :=
    (le_of_eq (mul_left_comm ((3 : ℝ) / 4) (γ : ℝ) _)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
        NNReal.coe_ofNat, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr hunif_lo)
        (NNReal.coe_nonneg γ))
  dsimp only [L, m, γ, WatersAdvBounds.at] at h1 hdec hδ_le h64 herr2' hsumHi ⊢
  rw [NNReal.coe_div] at hdec
  have hhalf := le_of_add_le_add_right (a := (8 : ℝ)⁻¹ * step + (8 : ℝ)⁻¹ * step) <|
    (show (2 : ℝ)⁻¹ * step + ((8 : ℝ)⁻¹ * step + (8 : ℝ)⁻¹ * step) = (3 : ℝ) / 4 * step by
      rw [← add_mul, ← add_mul, show (2 : ℝ)⁻¹ + ((8 : ℝ)⁻¹ + 8⁻¹) = 3 / 4 by norm_num]).trans_le
      ((h1.trans (hdec.trans (add_le_add hsumHi hδ_le))).trans
        ((add_assoc _ _ _).le.trans (add_le_add le_rfl (add_le_add herr2' le_rfl))))
  exact NNReal.coe_le_coe.mp (by
    simpa only [NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast] using h64.trans hhalf)

private theorem waters_dbdh_pigeonhole {f0 f1 : ℕ → ℝ≥0} {A E : ℕ}
    (hsum : ∃ᶠ n in Filter.atTop, ((64 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f0 n + f1 n) :
    (∃ᶠ n in Filter.atTop, ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f0 n) ∨
      (∃ᶠ n in Filter.atTop, ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f1 n) := by
  rw [← Filter.frequently_or_distrib]
  refine hsum.mono fun n hn => ?_
  have h64' : (((64 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹) =
      ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ + ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ := by
    rw [← two_mul,
      show 128 * A * (n + 1) ^ E = 2 * (64 * A * (n + 1) ^ E) from by
        rw [show (128 : ℕ) = 2 * 64 from rfl, Nat.mul_assoc 2, Nat.mul_assoc 2],
      Nat.cast_mul 2, Nat.cast_ofNat, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num),
      one_mul]
  by_contra hboth
  push Not at hboth
  exact lt_irrefl _ ((h64'.symm.trans_le hn).trans_lt (add_lt_add hboth.1 hboth.2))

private theorem waters_ibe_sumFreq_exists (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k : ℕ)
    (hfreq : ∃ᶠ (n : ℕ) in Filter.atTop,
      1 / (n : ℝ≥0) ^ k ≤ Game.advantage
        (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
        (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n).eval)
    (M_bound : ℕ → ℕ)
    (hM_def : M_bound = fun n => 8 * (B.qChoose n + B.qGuess n + 1) * (n + 1) ^ k)
    (hM_cpt : ComputableInPolyTime M_bound encUnary encUnary) :
    ∃ cLm dLm : ℕ, ∃ᶠ n in Filter.atTop,
      ((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0)⁻¹ ≤
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) := by
  let Q (n : ℕ) : ℕ := B.qChoose n + B.qGuess n
  obtain ⟨cL, dL, hℓb⟩ := poly_monomial_bound ℓ hℓ
  obtain ⟨cQ, dQ, hQb⟩ := poly_monomial_bound Q (B.hQ_choose_cpt.unary_add' B.hQ_guess_cpt)
  obtain ⟨cDyL, dDyL, hDyLb⟩ := poly_monomial_bound (fun n => Cslib.Probability.dyadicSize (ℓ n))
    (ComputableInPolyTime.unary_dyadicSize.comp hℓ)
  obtain ⟨cDyM, dDyM, hDyMb⟩ := poly_monomial_bound
    (fun n => Cslib.Probability.dyadicSize (M_bound n))
    (ComputableInPolyTime.unary_dyadicSize.comp hM_cpt)
  let cLm := cDyL * cDyM
  let dLm := dDyL + dDyM
  have hOrd := waters_group_order_eventually_gt P hDBDH ((cDyL + cL + 1) * cDyM)
    (max dDyL dL + dDyM)
  have hErr1 := waters_poly_div_two_pow_eventually_le (2 * (4 + cL + cQ)) (max dL dQ) 0 k
  have hErr2 := waters_poly_div_two_pow_eventually_le (2 * (1 + cL + cQ)) (max dL dQ)
    cLm (dLm + k)
  refine ⟨cLm, dLm, (hfreq.and_eventually ((Filter.eventually_ge_atTop 1).and
    (hOrd.and (hErr1.and hErr2)))).mono fun n ⟨hnadv, hn1, hord, herr1, herr2⟩ => ?_⟩
  have hsum3 {a b c ca cb cc da db dc D : ℕ} (ha : a ≤ ca * (n + 1) ^ da)
      (hb : b ≤ cb * (n + 1) ^ db) (hc : c ≤ cc * (n + 1) ^ dc)
      (hda : da ≤ D) (hdb : db ≤ D) (hdc : dc ≤ D) :
      a + b + c ≤ (ca + cb + cc) * (n + 1) ^ D := by
    have ha' := ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n + 1) hda))
    have hb' := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n + 1) hdb))
    have hc' := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n + 1) hdc))
    simp only [Nat.add_mul]
    omega
  have hcast (k₀ : ℕ) : (2 * ((k₀ + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0)) ≤
      ((2 * (k₀ + cL + cQ) * (n + 1) ^ max dL dQ : ℕ) : ℝ≥0) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, Nat.mul_assoc 2]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (by
      simpa only [Nat.add_assoc] using hsum3
        (show k₀ ≤ k₀ * (n + 1) ^ 0 by simp) (hℓb n) (hQb n)
        (Nat.zero_le _) (le_max_left dL dQ) (le_max_right dL dQ)))
  have hLm_le : Cslib.Probability.dyadicSize (ℓ n) * Cslib.Probability.dyadicSize (M_bound n) ≤
      cLm * (n + 1) ^ dLm :=
    (Nat.mul_le_mul (hDyLb n) (hDyMb n)).trans_eq (by rw [pow_add, Nat.mul_mul_mul_comm])
  have hq_lt : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n) :=
    lt_of_le_of_lt ((Nat.mul_le_mul
      (hsum3 (hDyLb n) (hℓb n) (by simp : 1 ≤ 1 * (n + 1) ^ 0)
        (le_max_left dDyL dL) (le_max_right dDyL dL) (Nat.zero_le _))
      (hDyMb n)).trans_eq (by rw [pow_add, Nat.mul_mul_mul_comm])) hord
  exact waters_dbdh_step_at_n P M_bound hisElem_sound B k cLm dLm n hq_lt
    (hM_def ▸ Cslib.Probability.lt_dyadicSize _) hLm_le
    (waters_ibe_unif_adv_lo P hisElem_sound B k n hn1 hnadv
      ((div_le_div_of_nonneg_right (hcast 4) bot_le).trans
        (by simpa only [zero_add, mul_one] using herr1)))
    (by simpa only [← mul_div_assoc, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv] using
      NNReal.coe_le_coe.mpr ((div_le_div_of_nonneg_right (hcast 1) bot_le).trans herr2))

namespace PairingGroupFamily

/-- **Adaptive-ID IND-ID-CPA security of `watersEncodedIBE`** under `P.DecisionBDH` (unregistered
development step toward Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009; primary-
source locator verification and registration tracked in `#5293`). Applies over any deterministic
polynomial-time group schedule `d`, identity-length schedule `ℓ`, and polynomial-time sound `G_T`
membership test `isElemT`. -/
theorem DecisionBDH.ibeSemanticOn_watersEncodedIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_cpt : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m) :
    Encryption.IBESemanticOn (watersValidEncoded P d ℓ isElemT) encBits
      (watersEncodedIBE P d ℓ) := by
  have hnot_neg_witness {f : ℕ → ℝ≥0} (hnot : ¬ Negligible f) :
      ∃ k : ℕ, ∃ᶠ (n : ℕ) in Filter.atTop, 1 / (n : ℝ≥0) ^ k ≤ f n := by
    by_contra hno
    push Not at hno
    exact hnot (negligible_iff_eventually_lt_inv_pow.mpr hno)
  intro adv hadv
  by_contra hnot
  obtain ⟨B⟩ := watersAdvBounds_exists P hd hℓ hadv
  obtain ⟨k, hfreq⟩ := hnot_neg_witness hnot
  let M_bound (n : ℕ) : ℕ := 8 * (B.qChoose n + B.qGuess n + 1) * (n + 1) ^ k
  have hM_cpt : ComputableInPolyTime M_bound encUnary encUnary :=
    ((ComputableInPolyTime.const 8).unary_mul'
      ((B.hQ_choose_cpt.unary_add' B.hQ_guess_cpt).unary_add'
        (ComputableInPolyTime.const 1))).unary_mul'
      ((ComputableInPolyTime.unary_pow k).comp
        (ComputableInPolyTime.id'.unary_add' (ComputableInPolyTime.const 1)))
  obtain ⟨cLm, dLm, hsumFreq⟩ :=
    waters_ibe_sumFreq_exists P hDBDH hℓ hisElem_sound B k hfreq M_bound rfl hM_cpt
  have hpoly : PolynomiallyBoundedNNReal fun n =>
      ((128 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0) :=
    PolynomiallyBoundedNNReal.natCast (by fun_prop)
  have hpos (n : ℕ) : (0 : ℝ≥0) < ((128 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 127) (Nat.succ_pos _))
      (Nat.pow_pos (Nat.succ_pos _)))
  have hnot_dbdh {g₀ g₁ : P.DBDHDistinguisher → ℕ → Game}
      (hInd : Game.Indistinguishable g₀ g₁ PairingGroupFamily.DBDHDistinguisher.IsPPT)
      (D : P.DBDHDistinguisher) (hD : D.IsPPT) {P_ : ℕ → ℝ≥0}
      (hP : PolynomiallyBoundedNNReal P_)
      (hfreqD : ∃ᶠ n in Filter.atTop, 0 < P_ n ∧ (P_ n)⁻¹ ≤ Game.advantage (g₀ D n) (g₁ D n)) :
      False :=
    not_negligible_of_frequently_inv_le hP hfreqD (hInd D hD)
  rcases waters_dbdh_pigeonhole hsumFreq with hF | hT
  · exact hnot_dbdh hDBDH (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false)
      (isPPT_watersDBDHDistinguisher P hd hℓ hM_cpt hisElem_cpt hadv false) hpoly
      (hF.mono fun n hn => ⟨hpos n, hn⟩)
  · exact hnot_dbdh hDBDH (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true)
      (isPPT_watersDBDHDistinguisher P hd hℓ hM_cpt hisElem_cpt hadv true) hpoly
      (hT.mono fun n hn => ⟨hpos n, hn⟩)

/-! ### Part 2: Single-Bit Waters IBE Security (`watersBitIBE`) -/

/-- Canonical element test recognizing encoded `0` and `P.GT.generator` words. -/
@[expose] def watersBitIsElem (P : PairingGroupFamily) : P.G₀.Desc × List Bool → Bool :=
  fun p => (p.2 == bitToGTWord P p.1 false) || (p.2 == bitToGTWord P p.1 true)

/-- Soundness of `watersBitIsElem`: every accepted word encodes `0` or `P.GT.generator`. -/
theorem watersBitIsElem_sound (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (w : List Bool) (hw : watersBitIsElem P (dn, w) = true) :
    ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m := by
  rcases Bool.or_eq_true_iff.mp hw with h | h <;> rw [beq_iff_eq] at h
  · exact ⟨0, h⟩
  · exact ⟨P.GT.generator dn, h⟩

/-- `watersBitIsElem` is computable in polynomial time. -/
theorem watersBitIsElem_cpt (P : PairingGroupFamily) :
    ComputableInPolyTime (watersBitIsElem P) (encProd P.G₀.encDesc encBits) encBool := by
  realize_ppt [watersBitIsElem]

private theorem watersBitIsElem_bitToGTWord (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (b : Bool) : watersBitIsElem P (dn, bitToGTWord P dn b) = true := by
  cases b <;> simp [watersBitIsElem, bitToGTWord]

/-- Lift a single-bit adaptive IBE adversary into an encoded-message Waters adversary via
`bitToGTWord`. -/
@[expose] def watersBitToEncodedAdv (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (adv : Encryption.IBEAdversaryOf Bool) : Encryption.IBEAdversaryOf (List Bool) where
  choose n mpk :=
    (fun ((ident, m₀, m₁), st) =>
      ((ident, bitToGTWord P (d n) m₀, bitToGTWord P (d n) m₁), st)) <$>
      adv.choose n mpk
  guess := adv.guess

/-- `watersBitToEncodedAdv` preserves uniform strict-PPT certificates. -/
theorem isPPT_watersBitToEncodedAdv (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {adv : Encryption.IBEAdversaryOf Bool}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBool adv) :
    Encryption.IBEAdversaryOf.IsPPT encBits (watersBitToEncodedAdv P d adv) where
  choose := by
    have _ := hadv.choose.on
    exact (by realize_ppt [watersBitToEncodedAdv, encIBEChoice] :
      IsOraclePPTOn (encProd encUnary encBits) (encIBEChoice encBits)
        (fun p => (watersBitToEncodedAdv P d adv).choose p.1 p.2)).isOraclePPT
  guess := hadv.guess

/-- Exact game equivalence between `watersBitIBE` and `watersEncodedIBE` on
`watersBitToEncodedAdv`. -/
theorem eval_privateIBEGameOn_watersBitIBE_eq (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf Bool) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        adv.toPrivate bit n) =
      ProbComp.eval (Encryption.privateIBEGameOn
        (watersValidEncoded P d ℓ (watersBitIsElem P)) (watersEncodedIBE P d ℓ)
        (watersBitToEncodedAdv P d adv).toPrivate bit n) := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersBitToEncodedAdv, watersBitIBE, watersEncodedIBE, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  simp only [Functor.map_map, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
  rcases out₁ with ⟨⟨⟨ident, b₀, b₁⟩, state⟩, log₁⟩
  dsimp only [Prod.map]
  simp only [watersValidEncoded, watersValid, watersBitIsElem_bitToGTWord, Bool.and_true]
  by_cases hv : (ident.length == ℓ n) && (ident.length == ℓ n)
  · simp only [hv, ↓reduceIte]; cases bit <;> rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private theorem ibeSemanticOn_of_advantage_le {Msg₁ Msg₂ : Type}
    {v₁ : ℕ → List Bool → List Bool × Msg₁ → List Bool × Msg₁ → Bool}
    {v₂ : ℕ → List Bool → List Bool × Msg₂ → List Bool × Msg₂ → Bool}
    {enc₁ : Msg₁ ↪ List Bool} {enc₂ : Msg₂ ↪ List Bool}
    {E₁ : WordIBE Msg₁} {E₂ : WordIBE Msg₂}
    (hSec : Encryption.IBESemanticOn v₂ enc₂ E₂)
    (hstep : ∀ a : Encryption.IBEAdversaryOf Msg₁, a.IsPPT enc₁ →
      ∃ (b : Encryption.IBEAdversaryOf Msg₂) (p : ℕ → ℕ),
        b.IsPPT enc₂ ∧ PolynomiallyBounded p ∧ ∀ n,
          Game.advantage (ProbComp.eval (Encryption.privateIBEGameOn v₁ E₁ a.toPrivate false n))
            (ProbComp.eval (Encryption.privateIBEGameOn v₁ E₁ a.toPrivate true n)) ≤
          p n * Game.advantage
            (ProbComp.eval (Encryption.privateIBEGameOn v₂ E₂ b.toPrivate false n))
            (ProbComp.eval (Encryption.privateIBEGameOn v₂ E₂ b.toPrivate true n))) :
    Encryption.IBESemanticOn v₁ enc₁ E₁ := fun a ha => by
  obtain ⟨b, p, hb, hp, hle⟩ := hstep a ha
  exact negligible_of_le ((hSec b hb).polynomiallyBounded_mul hp) hle

/-- **Adaptive-ID IND-ID-CPA security of `watersBitIBE`** under `P.DecisionBDH` (unregistered
development step toward Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009; primary-
source locator verification and registration tracked in `#5293`). -/
theorem DecisionBDH.ibeSemanticOn_watersBitIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValid ℓ) encBool (watersBitIBE P d ℓ) :=
  ibeSemanticOn_of_advantage_le
    (DecisionBDH.ibeSemanticOn_watersEncodedIBE P hDBDH hd hℓ
      (watersBitIsElem_cpt P) (watersBitIsElem_sound P))
    fun adv hadv => ⟨watersBitToEncodedAdv P d adv, fun _ => 1,
      isPPT_watersBitToEncodedAdv P hd hadv, PolynomiallyBounded.const 1, fun n => by
        rw [Nat.cast_one, one_mul, eval_privateIBEGameOn_watersBitIBE_eq P d ℓ adv false n,
          eval_privateIBEGameOn_watersBitIBE_eq P d ℓ adv true n]⟩

/-! ### Part 3: Arbitrary Bitstring Waters IBE Security (`watersWordIBE`) -/

private structure WatersWordState where
  active : Bool
  front : List Bool
  back : List Bool
  stateA : List Bool

private dec_structure encWatersWordState watersWordStateDec : WatersWordState where
  active : Decoder.bool, front : Decoder.bits, back : Decoder.bits, stateA : Decoder.bits

private def watersValidBoundedWord (ℓ maxLen : ℕ → ℕ) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n mpk p₀ p₁ => watersValidWord ℓ n mpk p₀ p₁ && decide (p₀.2.length ≤ maxLen n)

private noncomputable def watersWordSetupAndChoose (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) (n : ℕ) :
    ProbComp ((List Bool × List Bool) ×
      (((List Bool × List Bool × List Bool) × List Bool) × List (List Bool))) := do
  let keys ← watersSetup P d ℓ n
  let out₁ ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
    (adv.choose n keys.1)).run []
  return (keys, out₁)

private noncomputable def watersWordHybridTail (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    ProbComp Bool :=
  if watersValidBoundedWord ℓ maxLen n keys.1
      (choiceId out₁, choiceMsg₀ out₁) (choiceId out₁, choiceMsg₁ out₁) then do
    let ct ← (watersWordIBE P d ℓ n).encrypt keys.1 (choiceId out₁)
      ((choiceMsg₁ out₁).take split ++ (choiceMsg₀ out₁).drop split)
    let out₂ ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
      (adv.guess n (choiceState out₁) ct)).run out₁.2
    return out₂.1 && !(out₂.2.contains (choiceId out₁))
  else
    return false

private noncomputable def watersWordHybridGameOn (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) : ProbComp Bool := do
  let p ← watersWordSetupAndChoose P d ℓ adv n
  watersWordHybridTail P d ℓ maxLen adv split n p.1 p.2

private theorem exists_watersWord_maxLen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    ∃ maxLen : ℕ → ℕ, ComputableInPolyTime maxLen encUnary encUnary ∧
      PolynomiallyBounded maxLen ∧
      ∀ n keys, keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support →
        ∀ ident m₀ m₁ st log₁, (((ident, m₀, m₁), st), log₁) ∈
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
            (adv.choose n keys.1) []).support →
          m₀.length ≤ maxLen n := by
  obtain ⟨cS, dS, hSetupLen⟩ := (isPPTOn_watersSetup P hd hℓ).length_le
  obtain ⟨cC, dC, hChooseLen⟩ := hadv.choose.on.length_le
  let maxLen (n : ℕ) : ℕ := cC * (2 * n + 2 + cS * (n + 1) ^ dS) ^ dC
  have hmax_cpt : ComputableInPolyTime maxLen encUnary encUnary := by fun_prop
  refine ⟨maxLen, hmax_cpt, hmax_cpt.polynomiallyBounded,
    fun n keys hkeys ident m₀ m₁ st log₁ hout => ?_⟩
  have hS := hSetupLen n keys hkeys
  simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at hS
  have hin : (encProd encUnary encBits (n, keys.1)).length + 1 ≤
      2 * n + 2 + cS * (n + 1) ^ dS := by
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  exact (by
      simp only [Encryption.encIBEChoice, length_encProd, encBits_apply]
      omega : m₀.length ≤ (Encryption.encIBEChoice encBits ((ident, m₀, m₁), st)).length).trans <|
    (hChooseLen (n, keys.1) _ _ [] log₁ ((ident, m₀, m₁), st) hout).trans
      (Nat.mul_le_mul_left cC (Nat.pow_le_pow_left hin dC))

private theorem eval_privateIBEGameOn_watersWordIBE_eq_hybrid (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ)
    (hmax : ∀ keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support,
      ∀ ident m₀ m₁ st log₁, (((ident, m₀, m₁), st), log₁) ∈
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
          (adv.choose n keys.1) []).support →
        m₀.length ≤ maxLen n) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
        adv.toPrivate bit n) =
      ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv (if bit then maxLen n else 0) n) := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordHybridGameOn, watersWordSetupAndChoose, watersWordHybridTail, watersWordIBE,
    ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, state⟩, log₁⟩
  have hm₀ : m₀.length ≤ maxLen n := hmax keys hkeys ident m₀ m₁ state log₁ hout₁
  dsimp only [Function.comp_def, Prod.map, watersValidBoundedWord, watersValidWord,
    choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  simp only [Bool.and_self, hm₀, decide_true, Bool.and_true]
  by_cases hv : (ident.length == ℓ n) && (m₀.length == m₁.length)
  · simp only [hv, ↓reduceIte]
    have hmlen : m₀.length = m₁.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hv).2
    have hmEq : (if bit then m₁ else m₀) =
        m₁.take (if bit then maxLen n else 0) ++ m₀.drop (if bit then maxLen n else 0) := by
      cases bit
      · simp
      · simp [List.take_of_length_le (hmlen ▸ hm₀), List.drop_of_length_le hm₀]
    rw [← hmEq]
    simp only [ite_self, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))
    simp only [ProbComp.eval_pure, Bool.and_assoc, Bool.and_self]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Bitwise coordinate-hybrid reduction mapping an arbitrary-word adaptive IBE adversary against
`watersWordIBE` into a single-bit adversary against `watersBitIBE` (`maxLen n` cap). -/
noncomputable def watersWordToBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) :
    Encryption.IBEAdversaryOf Bool where
  choose n mpk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (maxLen n))
    let ((ident, m₀, m₁), stateA) ← adv.choose n mpk
    let active := (ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)
    if active then
      let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
        (m₁.take split).mapM (fun b => (watersBitIBE P d ℓ n).encrypt mpk ident b))
      let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
        (m₀.drop (split + 1)).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt mpk ident b))
      return ((ident, m₀.getD split false, m₁.getD split false),
        encWatersWordState ⟨true, frontBits, backBits, stateA⟩)
    else
      return (([], false, false), encWatersWordState ⟨false, [], [], []⟩)
  guess n state ct :=
    let dec := watersWordStateDec.decode state
    if dec.active then
      adv.guess n dec.stateA
        (true :: (dec.front ++ Encoding.encList encBits [ct] ++ dec.back))
    else
      pure false

/-- `watersWordToBit` preserves uniform strict-PPT certificates whenever `maxLen` is computable
in polynomial time. -/
theorem isPPT_watersWordToBit (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ maxLen : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    Encryption.IBEAdversaryOf.IsPPT encBool (watersWordToBit P d ℓ maxLen adv) where
  choose := by
    let E2 :=
      encProd (encProd (encProd encUnary encBits) encUnary) (Encryption.encIBEChoice encBits)
    have hfront : IsPPTOn E2 (encList encBits)
        (fun q : ((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool) =>
          (q.2.1.2.2.take q.1.2).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1).encrypt q.1.1.2 q.2.1.1 b)) :=
      IsPPTOn.mapMWith (element := encBool) (by realize_ppt [watersBitIBE])
        (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
    have hback : IsPPTOn (encProd E2 encBits) (encList encBits)
        (fun q : (((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool)) ×
            List Bool =>
          (q.1.2.1.2.1.drop (q.1.1.2 + 1)).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1.1).encrypt q.1.1.1.2 q.1.2.1.1 b)) :=
      IsPPTOn.mapMWith (element := encBool) (by realize_ppt [watersBitIBE])
        (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
    have _ : IsPPTOn E2 encBits
        (fun q : ((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool) =>
          (Encoding.encList encBits) <$> (q.2.1.2.2.take q.1.2).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1).encrypt q.1.1.2 q.2.1.1 b)) :=
      isPPTOn_iff_encoded.mp hfront
    have _ : IsPPTOn (encProd E2 encBits) encBits
        (fun q : (((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool)) ×
            List Bool =>
          (Encoding.encList encBits) <$> (q.1.2.1.2.1.drop (q.1.1.2 + 1)).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1.1).encrypt q.1.1.1.2 q.1.2.1.1 b)) :=
      isPPTOn_iff_encoded.mp hback
    have _ := hadv.choose.on
    exact (by realize_ppt [watersWordToBit, encIBEChoice] :
      IsOraclePPTOn (encProd encUnary encBits) (encIBEChoice encBool)
        (fun p => (watersWordToBit P d ℓ maxLen adv).choose p.1 p.2)).isOraclePPT
  guess := by
    have _ := hadv.guess
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        Encoding.encList encBits [p.2.2]) encGuessInput encBits :=
      ComputableInPolyTime.encoding_comp (output := encList encBits) (by realize_ppt)
    realize_ppt [watersWordToBit, encGuessInput]

private noncomputable def watersWordToBitTail (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    ProbComp Bool :=
  if ((choiceId out₁).length == ℓ n) && ((choiceMsg₀ out₁).length == (choiceMsg₁ out₁).length) &&
      decide ((choiceMsg₀ out₁).length ≤ maxLen n) && decide (split < (choiceMsg₀ out₁).length) then
    do
      let front ← ((choiceMsg₁ out₁).take split).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 (choiceId out₁) b)
      let back ← ((choiceMsg₀ out₁).drop (split + 1)).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 (choiceId out₁) b)
      let ct ← (watersBitIBE P d ℓ n).encrypt keys.1 (choiceId out₁)
        (if bit then (choiceMsg₁ out₁).getD split false else (choiceMsg₀ out₁).getD split false)
      let out₂ ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
        (adv.guess n (choiceState out₁)
          (true :: Encoding.encList encBits (front ++ ct :: back)))).run out₁.2
      return out₂.1 && !(out₂.2.contains (choiceId out₁))
  else
    return false

private noncomputable def watersWordToBitAt (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) : ProbComp Bool := do
  let p ← watersWordSetupAndChoose P d ℓ adv n
  watersWordToBitTail P d ℓ maxLen adv bit split n p.1 p.2

private theorem eval_watersWordToBit_branch (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (out : ((List Bool × List Bool × List Bool) × List Bool)) (log₁ : List (List Bool)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (Encryption.ibeKeyOracle (watersBitIBE P d ℓ) n keys.2 q s))
      (let active := (out.1.1.length == ℓ n) && (out.1.2.1.length == out.1.2.2.length) &&
        decide (out.1.2.1.length ≤ maxLen n) && decide (split < out.1.2.1.length)
      if active then do
        let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (out.1.2.2.take split).mapM (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 out.1.1 b))
        let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (out.1.2.1.drop (split + 1)).mapM
            (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 out.1.1 b))
        return ((out.1.1, out.1.2.1.getD split false, out.1.2.2.getD split false),
          encWatersWordState ⟨true, frontBits, backBits, out.2⟩)
      else
        return (([], false, false), encWatersWordState ⟨false, [], [], []⟩))
      log₁).bind
        (fun out₁ => match out₁.1 with
          | ((ident, b₀, b₁), state) =>
            if watersValid ℓ n keys.1 (ident, b₀) (ident, b₁) then
              (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident
                (if bit then b₁ else b₀))).bind fun ct =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (Encryption.ibeKeyOracle (watersBitIBE P d ℓ) n keys.2))
                ((watersWordToBit P d ℓ maxLen adv).guess n state ct)).run out₁.2)).bind
                fun out₂ =>
                  PMF.pure (out₂.1 && !(out₂.2.contains ident) && !(out₂.2.contains ident))
            else
              PMF.pure false) =
      ProbComp.eval (watersWordToBitTail P d ℓ maxLen adv bit split n keys (out, log₁)) := by
  rcases out with ⟨⟨ident, m₀, m₁⟩, stateA⟩
  dsimp only [watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  by_cases hact : (ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)
  · simp only [hact, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure]
    have hval : watersValid ℓ n keys.1 (ident, m₀.getD split false)
        (ident, m₁.getD split false) = true := by
      simp only [Bool.and_eq_true] at hact
      simp only [watersValid, hact.1.1.1, Bool.and_self]
    simp only [ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, hval, ↓reduceIte, watersWordToBit, watersWordStateDec.decode_enc,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine congrArg (PMF.bind _) (funext fun front => congrArg (PMF.bind _) (funext fun back =>
      congrArg (PMF.bind _) (funext fun ct => ?_)))
    unfold Encryption.ibeKeyOracle
    simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.append_assoc,
      watersBitIBE, watersWordIBE, Bool.and_assoc, Bool.and_self]
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind,
      ProbComp.eval_pure]
    by_cases hval : watersValid ℓ n keys.1 ([], false) ([], false) = true
    · simp only [hval, ↓reduceIte, watersWordToBit, watersWordStateDec.decode_enc,
        Bool.false_eq_true, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
        PMF.pure_bind, Bool.false_and, PMF.bind_const]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]

private theorem eval_privateIBEGameOn_watersWordToBit (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        (watersWordToBit P d ℓ maxLen adv).toPrivate bit n) =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (maxLen n)))).bind fun split =>
        if split.val < maxLen n then
          ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv bit split.val n)
        else
          PMF.pure false := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordToBit, watersWordToBitAt, watersWordSetupAndChoose, ProbComp.eval_bind]
  conv_lhs =>
    arg 2; ext keys
    rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun split => ?_)
  dsimp only [Function.comp_def]
  by_cases hs : split.val < maxLen n
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    refine congrArg (PMF.bind _) (funext fun ⟨out, log₁⟩ => ?_)
    have hbr := eval_watersWordToBit_branch P d ℓ maxLen adv bit split.val n keys out log₁
    simp only [watersWordToBit] at hbr
    simp only [ite_self, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]
    exact hbr
  · simp only [hs, ↓reduceIte]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun keys _ => ?_).trans (PMF.bind_const _ _)
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun p _ => ?_).trans (PMF.bind_const _ _)
    have hact : ((p.1.1.1.length == ℓ n) && (p.1.1.2.1.length == p.1.1.2.2.length) &&
        decide (p.1.1.2.1.length ≤ maxLen n) && decide (split.val < p.1.1.2.1.length)) =
        false := by
      cases hle : decide (p.1.1.2.1.length ≤ maxLen n) <;> cases hlt : decide (split.val < _) <;>
        simp_all; omega
    have hbr := eval_watersWordToBit_branch P d ℓ maxLen adv bit split.val n keys p.1 p.2
    simp only [hact, watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁, Bool.false_eq_true,
      ↓reduceIte, watersWordToBit, ProbComp.eval_pure] at hbr
    simp only [hact, Bool.false_eq_true, ↓reduceIte, ite_self, apply_ite ProbComp.eval,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact hbr

/-- Upper bound on the carried encoded state length output by `watersWordToBit.choose`. -/
@[expose] def watersWordStateLen (maxLen bitCTLen stateLenA : ℕ) : ℕ :=
  4 * maxLen * (2 * bitCTLen + 3) + stateLenA + 5

/-- `watersWordToBit.choose` makes no extra key-extraction oracle queries beyond `adv.choose`. -/
theorem isQueryBounded_watersWordToBit_choose (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) {n q : ℕ} {mpk : List Bool}
    (hq : (adv.choose n mpk).IsQueryBounded q) :
    ((watersWordToBit P d ℓ maxLen adv).choose n mpk).IsQueryBounded q := by
  dsimp only [watersWordToBit]
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    hq.bind (m := 0) fun _ => ?_).mono (by omega)
  split_ifs
  · exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ 0

/-- Carried state length of `watersWordToBit.choose` given `bitCTLen` and `stateLenA` bounds. -/
theorem choose_state_watersWordToBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) (n bitCTLen stateLenA : ℕ)
    {mpk : List Bool} {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) {s s' : State}
    {res : (List Bool × Bool × Bool) × List Bool}
    (hmem : (res, s') ∈
      (ProbOracleComp.runWith oracle ((watersWordToBit P d ℓ maxLen adv).choose n mpk) s).support)
    (hStateA : ∀ out st',
      (out, st') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
        out.2.length ≤ stateLenA)
    (hBitCT : ∀ ident b, ident.length = ℓ n →
      ∀ ct ∈ (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt mpk ident b)).support,
        ct.length ≤ bitCTLen) :
    res.2.length ≤ watersWordStateLen (maxLen n) bitCTLen stateLenA := by
  simp only [watersWordToBit, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨split, _⟩, ⟨_, _, hs0⟩, ⟨⟨⟨ident, m₀, m₁⟩, stateA⟩, st1⟩, hout, hmem2⟩
  cases congrArg Prod.snd hs0
  have hlenA : stateA.length ≤ stateLenA := hStateA _ st1 hout
  by_cases hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = true
  · simp only [hact, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, ProbComp.eval_map, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hmem2
    rcases hmem2 with
      ⟨⟨_, _⟩, ⟨_, ⟨ctsF, hctsF, rfl⟩, hFrEq⟩, ⟨_, _⟩, ⟨_, ⟨ctsB, hctsB, rfl⟩, hBkEq⟩, hmk⟩
    cases congrArg Prod.fst hFrEq
    cases congrArg Prod.fst hBkEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hact
    rcases hact with ⟨⟨⟨hid, hmlen⟩, hmle⟩, _⟩
    have hMapEnc : ∀ (bs : List Bool) (cts : List (List Bool)), bs.length ≤ maxLen n →
        cts ∈ (ProbComp.eval (bs.mapM fun b =>
          (watersBitIBE P d ℓ n).encrypt mpk ident b)).support →
        (Encoding.encList encBits cts).length ≤ maxLen n * (2 * bitCTLen + 3) := by
      intro bs cts hbs hcts
      have hfa := (ProbComp.mem_support_mapM_iff _ bs cts).mp hcts
      have hmem : ∀ c ∈ cts, (encBits c).length ≤ bitCTLen := by
        clear hbs hcts
        induction hfa with
        | nil => simp
        | cons hab _ ih =>
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · simpa only [encBits_apply] using hBitCT ident _ hid _ hab
          · exact ih c hc'
      exact (Turing.MultiTapeTM.length_encList_le encBits cts hmem).trans
        (Nat.mul_le_mul (hfa.length_eq ▸ hbs) (by omega))
    have hfrontLe := hMapEnc (m₁.take split) ctsF
      (List.length_take.le.trans ((Nat.min_le_right _ _).trans (hmlen ▸ hmle))) hctsF
    have hbackLe := hMapEnc (m₀.drop (split + 1)) ctsB
      (List.length_drop.le.trans ((Nat.sub_le _ _).trans hmle)) hctsB
    have hstEq : res.2 = encProd encBool (encProd encBits (encProd encBits encBits))
        (true, Encoding.encList encBits ctsF, Encoding.encList encBits ctsB, stateA) :=
      congrArg (fun p => p.1.2) hmk
    rw [hstEq]
    simp only [watersWordStateLen, length_encProd, show (encBool true).length = 1 from rfl,
      encBits_apply]
    rw [Nat.mul_assoc 4]
    omega
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
    rw [congrArg Prod.snd hmem2.1]
    have hlenEnc : (encWatersWordState ⟨false, [], [], []⟩).length ≤ 5 := by decide
    dsimp only [watersWordStateLen]
    omega

/-- `watersWordToBit.guess` preserves `q₂`-query boundedness whenever `adv.guess` is
`IsQueryBounded q₂` on decoded states and reconstructed word ciphertexts up to
`2 * state.length + 2 * ct.length + 4`. -/
theorem isQueryBounded_watersWordToBit_guess (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) (n q₂ : ℕ)
    {state ct : List Bool}
    (hGuess : ∀ stateA ctW : List Bool,
      stateA.length ≤ state.length → ctW.length ≤ 2 * state.length + 2 * ct.length + 4 →
      (adv.guess n stateA ctW).IsQueryBounded q₂) :
    ((watersWordToBit P d ℓ maxLen adv).guess n state ct).IsQueryBounded q₂ := by
  dsimp only [watersWordToBit]
  let dec := watersWordStateDec.decode state
  by_cases ha : dec.active = true
  · simp only [dec, ha, ↓reduceIte]
    have hfront : dec.front.length ≤ state.length :=
      (length_undelimit_le _).trans (length_dropDelimited_le _)
    have hback : dec.back.length ≤ state.length :=
      (length_undelimit_le _).trans ((length_dropDelimited_le _).trans (length_dropDelimited_le _))
    have hstA : dec.stateA.length ≤ state.length :=
      (length_dropDelimited_le _).trans
        ((length_dropDelimited_le _).trans (length_dropDelimited_le _))
    refine hGuess dec.stateA _ hstA ?_
    dsimp only [dec] at hfront hback
    simp only [List.length_cons, List.length_append, Encoding.encList_cons, Encoding.encList_nil,
      List.append_nil, length_delimit, encBits_apply]
    omega
  · simp only [dec, Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]
    exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le q₂)

private theorem watersWordToBitTail_active_eq (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (ident m₀ m₁ stateA : List Bool) (log₁ : List (List Bool))
    (hv : watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) = true)
    (hs : split < m₀.length) :
    ProbComp.eval (watersWordToBitTail P d ℓ maxLen adv bit split n keys
        (((ident, m₀, m₁), stateA), log₁)) =
      ProbComp.eval (watersWordHybridTail P d ℓ maxLen adv (if bit then split + 1 else split) n
        keys (((ident, m₀, m₁), stateA), log₁)) := by
  have hv' := hv
  simp only [watersValidBoundedWord, watersValidWord, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hv'
  rcases hv' with ⟨⟨⟨hid, _⟩, hmlen⟩, hmle⟩
  have hs1 : split < m₁.length := hmlen ▸ hs
  have hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = true := by
    simp only [hid, beq_iff_eq.mpr hmlen, hmle, hs, beq_self_eq_true, decide_true, Bool.and_self]
  simp only [watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁, choiceState, hact, ↓reduceIte]
  simp only [watersWordHybridTail, choiceId, choiceMsg₀, choiceMsg₁, choiceState, hv,
    watersWordIBE, watersEncryptWord, hid, beq_self_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  let tail (cts : List (List Bool)) : PMF Bool :=
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
      (adv.guess n stateA (true :: Encoding.encList encBits cts))).run log₁)).bind
        fun out₂ => PMF.pure (out₂.1 && !(out₂.2.contains ident))
  let bMid := if bit then m₁.getD split false else m₀.getD split false
  have hsplice := congrArg (fun p : PMF (List (List Bool)) => p.bind tail)
    (ProbComp.eval_mapM_splice (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b)
      (m₁.take split) bMid (m₀.drop (split + 1)))
  simp only [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind] at hsplice
  conv_lhs => arg 2; ext front; rw [PMF.bind_comm]
  rw [PMF.bind_comm, hsplice]
  cases bit
  · simp only [bMid, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs, Option.getD_some, List.getElem_cons_drop, watersBitIBE, tail]
  · simp only [bMid, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1,
      Option.getD_some, List.take_add_one, Option.toList_some, List.append_assoc,
      List.singleton_append, watersBitIBE, tail]

private theorem watersWordToBitTail_sub_eq_hybridTail_sub (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    (Game.succProbability (ProbComp.eval
        (watersWordHybridTail P d ℓ maxLen adv split n keys out₁)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (watersWordHybridTail P d ℓ maxLen adv (split + 1) n keys out₁)) =
      Game.succProbability (ProbComp.eval
        (watersWordToBitTail P d ℓ maxLen adv false split n keys out₁)) -
      Game.succProbability (ProbComp.eval
        (watersWordToBitTail P d ℓ maxLen adv true split n keys out₁)) := by
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, stateA⟩, log₁⟩
  by_cases hv : watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) = true
  · by_cases hs : split < m₀.length
    · rw [watersWordToBitTail_active_eq P d ℓ maxLen adv false split n keys ident m₀ m₁
        stateA log₁ hv hs,
        watersWordToBitTail_active_eq P d ℓ maxLen adv true split n keys ident m₀ m₁
          stateA log₁ hv hs]
      rfl
    · have hv' := hv
      simp only [watersValidBoundedWord, watersValidWord, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hv'
      have hm₀ : m₀.length ≤ split := Nat.le_of_not_lt hs
      have hm₁ : m₁.length ≤ split := hv'.1.2 ▸ hm₀
      have hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
          decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = false := by simp [hs]
      simp only [watersWordToBitTail, watersWordHybridTail, choiceId, choiceMsg₀, choiceMsg₁,
        hact, Bool.false_eq_true, ↓reduceIte, hv, List.take_of_length_le hm₁,
        List.drop_of_length_le hm₀, List.take_of_length_le (Nat.le_succ_of_le hm₁),
        List.drop_of_length_le (Nat.le_succ_of_le hm₀), sub_self]
  · simp only [Bool.not_eq_true, watersValidBoundedWord, watersValidWord, Bool.and_self] at hv
    simp only [watersWordHybridTail, watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁,
      watersValidBoundedWord, watersValidWord, Bool.and_self, hv, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, sub_self]

/-- Coordinate-hybrid concrete reduction bounding `watersWordIBE` distinguishing advantage by
`dyadicSize (maxLen n)` times the single-bit `watersBitIBE` advantage of `watersWordToBit`
whenever stage-1 challenge messages stay within `maxLen n`. -/
theorem advantage_watersWordIBE_le_watersBitIBE (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) (n : ℕ)
    (hmax : ∀ keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support,
      ∀ ident m₀ m₁ st log₁, (((ident, m₀, m₁), st), log₁) ∈
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
          (adv.choose n keys.1) []).support →
        m₀.length ≤ maxLen n) :
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (Probability.dyadicSize (maxLen n) : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
            (watersWordToBit P d ℓ maxLen adv).toPrivate false n))
          (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
            (watersWordToBit P d ℓ maxLen adv).toPrivate true n)) := by
  let : NeZero (Probability.dyadicSize (maxLen n)) := ⟨(Probability.dyadicSize_pos _).ne'⟩
  have hstep : ∀ i < maxLen n,
      (Game.succProbability (ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv i n)) : ℝ) -
        Game.succProbability (ProbComp.eval
          (watersWordHybridGameOn P d ℓ maxLen adv (i + 1) n)) =
      1 * (Game.succProbability (ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv false i n)) -
        Game.succProbability (ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv true i n))) := by
    intro i _
    simp only [watersWordHybridGameOn, watersWordToBitAt, ProbComp.eval_bind]
    exact Game.succProbability_bind_gap _ _ _ _ _ 1 fun p _ => by
      rw [one_mul]; exact watersWordToBitTail_sub_eq_hybridTail_sub P d ℓ maxLen adv i n p.1 p.2
  have hred := Game.succProbability_hybrid_reduction
    (games := fun i => ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv i n))
    (game1 := fun i => ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv false i n))
    (game2 := fun i => ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv true i n))
    (maxLen n) (Probability.dyadicSize (maxLen n)) (Probability.lt_dyadicSize _).le 1 hstep
  have h0 := eval_privateIBEGameOn_watersWordIBE_eq_hybrid P d ℓ maxLen adv false n hmax
  have h1 := eval_privateIBEGameOn_watersWordIBE_eq_hybrid P d ℓ maxLen adv true n hmax
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rw [← h0, ← h1, ← eval_privateIBEGameOn_watersWordToBit P d ℓ maxLen adv false n,
    ← eval_privateIBEGameOn_watersWordToBit P d ℓ maxLen adv true n, mul_one] at hred
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hred, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    ← Game.coe_advantage]
  exact_mod_cast le_rfl

/-- **Adaptive-ID IND-ID-CPA security of `watersWordIBE`** under `P.DecisionBDH` (unregistered
development step toward Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009; primary-
source locator verification and registration tracked in `#5293`). Reduces bitwise arbitrary-word
IND-ID-CPA to `ibeSemanticOn_watersBitIBE` by a coordinate hybrid over `maxLen n`. -/
theorem DecisionBDH.ibeSemanticOn_watersWordIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValidWord ℓ) encBits (watersWordIBE P d ℓ) :=
  ibeSemanticOn_of_advantage_le (DecisionBDH.ibeSemanticOn_watersBitIBE P hDBDH hd hℓ)
    fun adv hadv => by
      obtain ⟨maxLen, hmax_cpt, hmax_pb, hmax⟩ := exists_watersWord_maxLen P hd hℓ hadv
      exact ⟨watersWordToBit P d ℓ maxLen adv, fun n => Probability.dyadicSize (maxLen n),
        isPPT_watersWordToBit P hd hℓ hmax_cpt hadv,
        Probability.dyadicSize_polynomiallyBounded.comp hmax_pb,
        fun n => advantage_watersWordIBE_le_watersBitIBE P d ℓ maxLen adv n (hmax n)⟩

end PairingGroupFamily

end Cslib.Crypto
