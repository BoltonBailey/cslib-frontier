/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Probability.IID.Fintype
public import CslibFrontier.Probability.Product

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Multi-Query Coalition Simulation for Multi-Key RLWE Distributed Decryption

Upgrades single-ciphertext multi-key partial-decryption simulation (`mkPartial_closeTo_singleHonest`
in `CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic`) to fixed-`Q` multi-ciphertext
statistical simulation with exposed corrupt smudging coins, parameterized by noise scale `η : ℕ`.
Background: multi-key and threshold decryption smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018] and homomorphic ciphertext conversion
[ChenDaiKimSong2021].

1. **`Q`-query single-honest-party partial decryption** (`MultiPartialView`, `mkMultiPartialReal`,
   `mkMultiPartialSim`, `mkMultiPartial_closeTo_singleHonest`): against `n - 1` corrupt parties
   with one honest party `h : Fin n`, given `(cts, msgs, s_corrupt)`, the joint transcript of all
   `Q` corrupt smudging coin tuples and all `n` partial shares lies within `CloseTo` distance
   `∑ r : Fin Q, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1)`.
2. **`Q`-query proper-coalition combination** (`MultiCombineView`, `mkMultiCombineReal`,
   `mkMultiCombineSim`, `mkMultiCombine_closeTo_of_ne_univ`, `MultiCombineLiftView`,
   `mkMultiCombineSimLift`, `mkMultiCombine_closeTo_of_ne_univ_lift`): against any proper corrupt
   coalition `C ≠ Finset.univ`, pivoting on `canonicalHonest C hC ∉ C`, the joint transcript of
   `Q` combined `ZMod q` decryptions and `C`'s exposed smudging coins (as well as their
   `centerLiftPoly`-lifted integer forms under `2 * (B_m r + η * n * B_sm) < q`) is simulated
   without any secret key `s` or ciphertexts `cts`, within the same additive `ℝ≥0` bound.

## Scope

* Unlike threshold RLWE (`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`), where
  parties hold additive shares of one secret key, parties here hold fixed per-party secret keys
  `s i` (no distribution or probabilistic independence assumption is imposed on `s`).
  Consequently, `mkMultiPartial_closeTo_singleHonest` covers the full tuple of `n` individual
  partial shares only against `n - 1` corruptions (one honest party `h`), whereas for every
  proper coalition `C ≠ Finset.univ` (`|Fin n \ C| ≥ 1`, including coalitions with `≥ 2` honest
  parties), `mkMultiCombine_closeTo_of_ne_univ` covers the combined output `mkCombine` paired with
  `C`'s smudging coins rather than individual honest partial shares (whose distribution
  `ct.masks j * s j + ...` depends on `s j`).
* All three bounds are non-adaptive over a fixed `Q`-tuple `cts : Fin Q → MKCiphertext n d q`
  whose phases equal `msgs r + castPoly (η • vs r)` (or `castPoly (m_int r) + castPoly (η • vs r)`
  for `_lift`) with `‖vs r‖_∞ ≤ B_v r`; adaptive `IND-CPA^D` oracle queries and computational RLWE
  hiding of `s j` are outside scope. These are statistical simulation bounds rather than
  zero-leakage claims: `∑ r, (d * B_v r) / (2 * B_sm + 1)` is strictly positive whenever
  `Q > 0`, `d > 0`, and `B_v r > 0` for some `r : Fin Q`, and full corruption `C = Finset.univ`
  can distinguish with `Game.advantage = 1` (shown in Witness 3; degenerate inputs such as `Q = 0`,
  `η = 0`, or `vs = 0` give identical views).
* Contrast with `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS`
  (`closeTo_ckksThresholdDec_ideal`): `mkMultiCombine_closeTo_of_ne_univ` operates directly over
  `Negacyclic (ZMod q) d` for arbitrary `η : ℕ` with no modulus positivity or no-wrap guard,
  while `mkMultiCombine_closeTo_of_ne_univ_lift` transports the `CloseTo` bound to integer
  `centerLiftPoly` outputs (`(-q / 2, q / 2]` for `q > 0`) under `2 * (B_m r + η * n * B_sm) < q`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MultiPartialView`: `Q`-query transcript space pairing corrupt
  smudging coins outside `h` with all `n` partial shares.
* `Cslib.Crypto.RLWE.MultiKey.mkMultiPartialReal`,
  `Cslib.Crypto.RLWE.MultiKey.mkMultiPartialSim`: real and simulated `Q`-query transcripts against
  `n - 1` corruptions.
* `Cslib.Crypto.RLWE.MultiKey.MultiCombineView`: `Q`-query transcript space pairing `mkCombine`
  outputs in `Negacyclic (ZMod q) d` with `C`'s exposed smudging coins.
* `Cslib.Crypto.RLWE.MultiKey.mkMultiCombineReal`,
  `Cslib.Crypto.RLWE.MultiKey.mkMultiCombineSim`: real and simulated `Q`-query combined transcripts
  for coalition `C`.
* `Cslib.Crypto.RLWE.MultiKey.MultiCombineLiftView`,
  `Cslib.Crypto.RLWE.MultiKey.mkMultiCombineSimLift`: `centerLiftPoly`-lifted integer transcript
  space and ideal simulator.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkMultiPartial_closeTo_singleHonest`: `Q`-query `CloseTo` bound
  against `n - 1` corrupt parties (`∑ r, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1)`).
* `Cslib.Crypto.RLWE.MultiKey.mkMultiCombine_closeTo_of_ne_univ`: `Q`-query `CloseTo` bound on
  combined outputs paired with corrupt coins for any `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.MultiKey.mkMultiCombine_closeTo_of_ne_univ_lift`: `centerLiftPoly`-lifted
  integer `CloseTo` corollary under `2 * (B_m r + η * n * B_sm) < q`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Multi-Query Single-Honest-Party Partial-Decryption Simulation -/

/-- `Q`-query transcript space against `n - 1` corrupt parties (honest party `h`): for each
query `r : Fin Q`, exposes the corrupt smudging coins outside `h` and all `n` partial shares. -/
abbrev MultiPartialView (n d q Q : ℕ) (h : Fin n) : Type :=
  Fin Q → ((i : ↥(Finset.univ.erase h)) → Negacyclic ℤ d) × (Fin n → Negacyclic (ZMod q) d)

/-- Real `Q`-query partial-decryption transcript with honest party `h`: samples fresh corrupt
smudging coins outside `h` and draws `h`'s partial share from `mkPartialReal`. -/
@[expose] noncomputable def mkMultiPartialReal {n d q Q : ℕ} (η B_sm : ℕ)
    (cts : Fin Q → MKCiphertext n d q) (h : Fin n) (s : Fin n → Negacyclic (ZMod q) d) :
    PMF (MultiPartialView n d q Q h) :=
  PMF.piFin fun r =>
    (piFintype fun _ : ↥(Finset.univ.erase h) => ThresholdFHE.polyUniformPMF d B_sm).bind
      fun e_sm_c =>
        (mkPartialReal η B_sm (cts r) h (s h)).map fun share_h =>
          (e_sm_c, fun i =>
            if hi : i = h then share_h
            else mkPartial η (cts r) i (s i)
              (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩))

/-- Simulated `Q`-query partial-decryption transcript given `(cts, msgs, h, s_corrupt)`,
syntactically independent of `s h` and ciphertext noise. -/
@[expose] noncomputable def mkMultiPartialSim {n d q Q : ℕ} (η B_sm : ℕ)
    (cts : Fin Q → MKCiphertext n d q) (msgs : Fin Q → Negacyclic (ZMod q) d) (h : Fin n)
    (s_corrupt : ∀ i : Fin n, i ≠ h → Negacyclic (ZMod q) d) :
    PMF (MultiPartialView n d q Q h) :=
  PMF.piFin fun r =>
    (piFintype fun _ : ↥(Finset.univ.erase h) => ThresholdFHE.polyUniformPMF d B_sm).bind
      fun e_sm_c =>
        (mkPartialSim η B_sm (cts r) (msgs r) h s_corrupt).map fun share_h =>
          (e_sm_c, fun i =>
            if hi : i = h then share_h
            else mkPartial η (cts r) i (s_corrupt i hi)
              (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩))

/-- Multi-query single-honest-party simulation: for any fixed `Q` ciphertexts with
`(cts r).phase s = msgs r + castPoly (η • vs r)` and `‖vs r‖_∞ ≤ B_v r`, `mkMultiPartialReal` and
`mkMultiPartialSim` satisfy `CloseTo` within
`∑ r : Fin Q, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkMultiPartial_closeTo_singleHonest {n d q Q B_sm : ℕ} (η : ℕ)
    (cts : Fin Q → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (msgs : Fin Q → Negacyclic (ZMod q) d) (vs : Fin Q → Negacyclic ℤ d) (B_v : Fin Q → ℕ)
    (h : Fin n)
    (hphase : ∀ r : Fin Q, (cts r).phase s = msgs r + castPoly ((η : ℤ) • vs r))
    (hv : ∀ r : Fin Q, ∀ p : Fin d, |(vs r).coeffs p| ≤ (B_v r : ℤ)) :
    CloseTo (mkMultiPartialReal η B_sm cts h s)
      (mkMultiPartialSim η B_sm cts msgs h fun i _ => s i)
      ((∑ r : Fin Q, (((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  refine (CloseTo.piFin_sum fun r => CloseTo.bind_right _ fun e_sm_c _ =>
    (mkPartial_closeTo_singleHonest η B_sm (cts r) s (msgs r) (vs r) h
      (hphase r) (hv r)).map fun share_h =>
        (e_sm_c, fun i =>
          if hi : i = h then share_h
          else mkPartial η (cts r) i (s i)
            (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩))).mono
    (le_of_eq (by
      push_cast
      rfl))

/-! ### 2. Multi-Query Proper-Coalition Combined-Output Simulation -/

/-- `Q`-query transcript space for proper-coalition combination: for each query `r : Fin Q`,
exposes the combined `ZMod q` output and `C`'s smudging coins. -/
abbrev MultiCombineView (n d q Q : ℕ) (C : Finset (Fin n)) : Type :=
  Fin Q → Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)

/-- Real `Q`-query combined partial-decryption transcript paired with `C`'s smudging coins. -/
@[expose] noncomputable def mkMultiCombineReal {n d q Q : ℕ} (η B_sm : ℕ)
    (cts : Fin Q → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) : PMF (MultiCombineView n d q Q C) :=
  PMF.piFin fun r =>
    (piFintype fun _ : Fin n => ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm =>
      (mkCombine (cts r) fun i => mkPartial η (cts r) i (s i) (e_sm i),
        fun i : C => e_sm i.val)

/-- Ideal `Q`-query combined partial-decryption transcript given `msgs` and `C` (syntactically
independent of `s`, `cts`, and `vs`). -/
@[expose] noncomputable def mkMultiCombineSim {n d q Q : ℕ} (η B_sm : ℕ)
    (msgs : Fin Q → Negacyclic (ZMod q) d) (C : Finset (Fin n)) :
    PMF (MultiCombineView n d q Q C) :=
  PMF.piFin fun r =>
    (piFintype fun _ : Fin n => ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm =>
      (msgs r - castPoly ((η : ℤ) • ∑ i : Fin n, e_sm i),
        fun i : C => e_sm i.val)

/-- Multi-query proper-coalition combined simulation: for any `C ≠ Finset.univ` and fixed `Q`
ciphertexts with `(cts r).phase s = msgs r + castPoly (η • vs r)` and `‖vs r‖_∞ ≤ B_v r`,
`mkMultiCombineReal` and `mkMultiCombineSim` satisfy `CloseTo` within
`∑ r : Fin Q, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkMultiCombine_closeTo_of_ne_univ {n d q Q B_sm : ℕ} (η : ℕ)
    (cts : Fin Q → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (msgs : Fin Q → Negacyclic (ZMod q) d) (vs : Fin Q → Negacyclic ℤ d) (B_v : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, (cts r).phase s = msgs r + castPoly ((η : ℤ) • vs r))
    (hv : ∀ r : Fin Q, ∀ p : Fin d, |(vs r).coeffs p| ≤ (B_v r : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (mkMultiCombineReal η B_sm cts s C) (mkMultiCombineSim η B_sm msgs C)
      ((∑ r : Fin Q, (((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  refine (CloseTo.piFin_sum (δ := fun r =>
      ((((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) fun r => ?_).mono
    (le_of_eq (by
      push_cast
      rfl))
  let f : Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d) →
      Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d) := fun p =>
    (msgs r + castPoly ((η : ℤ) • p.1), p.2)
  have hL :
      (fun e_sm : Fin n → Negacyclic ℤ d =>
          (mkCombine (cts r) fun i => mkPartial η (cts r) i (s i) (e_sm i),
            fun i : C => e_sm i.val)) =
        f ∘ fun e_sm : Fin n → Negacyclic ℤ d => (vs r - ∑ i, e_sm i, fun i : C => e_sm i.val) :=
    funext fun e_sm => Prod.ext (by
      simp only [Function.comp_apply, f, mkCombine_eq, hphase r, smul_sub, map_sub]
      abel) rfl
  have hR :
      (fun e_sm : Fin n → Negacyclic ℤ d =>
          (msgs r - castPoly ((η : ℤ) • ∑ i : Fin n, e_sm i), fun i : C => e_sm i.val)) =
        f ∘ fun e_sm : Fin n → Negacyclic ℤ d => (-(∑ i, e_sm i), fun i : C => e_sm i.val) :=
    funext fun e_sm => Prod.ext (by
      simp only [Function.comp_apply, f, smul_neg, map_neg, sub_eq_add_neg]) rfl
  rw [hL, hR, ← _root_.PMF.map_comp, ← _root_.PMF.map_comp]
  exact (ThresholdFHE.polySmudging_sum_sub_closeTo_of_ne_univ
    (B_sm := B_sm) C hC (vs r) (hv r)).map f

/-! ### 3. Integer-Lifted Multi-Query Corollary and Witnesses -/

/-- `Q`-query lifted transcript space: `centerLiftPoly`-lifted integer polynomials paired with
`C`'s exposed smudging coins. -/
abbrev MultiCombineLiftView (n d Q : ℕ) (C : Finset (Fin n)) : Type :=
  Fin Q → Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d)

/-- Ideal `Q`-query lifted transcript given integer plaintexts `m_int` and `C` (syntactically
independent of `s`, `cts`, and `vs`). -/
@[expose] noncomputable def mkMultiCombineSimLift {n d Q : ℕ} (η B_sm : ℕ)
    (m_int : Fin Q → Negacyclic ℤ d) (C : Finset (Fin n)) :
    PMF (MultiCombineLiftView n d Q C) :=
  PMF.piFin fun r =>
    (piFintype fun _ : Fin n => ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm =>
      (m_int r - (η : ℤ) • ∑ i : Fin n, e_sm i, fun i : C => e_sm i.val)

/-- Integer-lifted proper-coalition simulation: when `C ≠ Finset.univ`, each
`(cts r).phase s = castPoly (m_int r) + castPoly (η • vs r)` with `‖m_int r‖_∞ ≤ B_m r`,
`‖vs r‖_∞ ≤ B_v r`, and `2 * (B_m r + η * n * B_sm) < q`, mapping `mkMultiCombineReal`
coordinatewise by `centerLiftPoly` is `CloseTo` `mkMultiCombineSimLift` within
`∑ r, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkMultiCombine_closeTo_of_ne_univ_lift {n d q Q B_sm : ℕ} (η : ℕ)
    (cts : Fin Q → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (m_int vs : Fin Q → Negacyclic ℤ d) (B_m B_v : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, (cts r).phase s = castPoly (m_int r) + castPoly ((η : ℤ) • vs r))
    (hm : ∀ r : Fin Q, ∀ p : Fin d, |(m_int r).coeffs p| ≤ (B_m r : ℤ))
    (hv : ∀ r : Fin Q, ∀ p : Fin d, |(vs r).coeffs p| ≤ (B_v r : ℤ))
    (hnowrap : ∀ r : Fin Q, 2 * (B_m r + η * n * B_sm) < q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      ((mkMultiCombineReal η B_sm cts s C).map fun view r =>
        (centerLiftPoly (view r).1, (view r).2))
      (mkMultiCombineSimLift η B_sm m_int C)
      ((∑ r : Fin Q, (((d * B_v r : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  have hbase := (mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) η cts s
    (fun r => castPoly (m_int r)) vs B_v hphase hv C hC).map fun view r =>
      (centerLiftPoly (view r).1, (view r).2)
  have hsim :
      (mkMultiCombineSim η B_sm (fun r => castPoly (q := q) (m_int r)) C).map
          (fun view r => (centerLiftPoly (view r).1, (view r).2)) =
        mkMultiCombineSimLift η B_sm m_int C := by
    rw [mkMultiCombineSim, mkMultiCombineSimLift,
      ← PMF.piFin_map (g := fun (_ : Fin Q)
        (p : Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d)) => (centerLiftPoly p.1, p.2))]
    refine congrArg PMF.piFin (funext fun r => ?_)
    rw [_root_.PMF.map_comp]
    refine map_congr_on_support _ _ _ fun e_sm hsupp => Prod.ext ?_ rfl
    rw [Function.comp_apply, ← map_sub]
    refine centerLiftPoly_castPoly_eq fun p => ?_
    have hsm_i : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ) := fun i k => by
      rw [_root_.PMF.mem_support_iff, piFintype_apply, Finset.prod_ne_zero_iff] at hsupp
      exact (ThresholdFHE.mem_support_polyUniformPMF d B_sm _).mp
        (hsupp i (Finset.mem_univ i)) k
    have hsum : |(∑ i : Fin n, e_sm i).coeffs p| ≤ (n : ℤ) * B_sm := by
      have h := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm p fun i _ => hsm_i i p
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have htri := abs_sub ((m_int r).coeffs p) ((η : ℤ) * (∑ i : Fin n, e_sm i).coeffs p)
    rw [abs_mul, Int.abs_natCast] at htri
    have hq : (2 : ℤ) * (B_m r + η * n * B_sm) < q := by exact_mod_cast hnowrap r
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hm r p, Int.natCast_nonneg η]
  rwa [hsim] at hbase

/-! ### 4. Boundary and Non-Vacuity Witnesses -/

-- Witness 1: `mkMultiPartial_closeTo_singleHonest` at `n = 2, d = 2, Q = 2, q = 257, η = 3`,
-- `h = 1`, `B_v = ![1, 2]`, `B_sm = 5`: distinct nonzero secrets and masks on both queries,
-- total statistical distance bound `6 / 11 < 1`.
private example :
    let s : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]]
    let cts : Fin 2 → MKCiphertext 2 2 257 :=
      ![⟨![Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]],
          Negacyclic.ofCoeffs ![9, 10] +
            castPoly ((3 : ℤ) • Negacyclic.ofCoeffs ![1, -1]) +
            (Negacyclic.ofCoeffs ![5, 6] * s 0 + Negacyclic.ofCoeffs ![7, 8] * s 1)⟩,
        ⟨![Negacyclic.ofCoeffs ![11, 12], Negacyclic.ofCoeffs ![13, 14]],
          Negacyclic.ofCoeffs ![15, 16] +
            castPoly ((3 : ℤ) • Negacyclic.ofCoeffs ![2, -1]) +
            (Negacyclic.ofCoeffs ![11, 12] * s 0 + Negacyclic.ofCoeffs ![13, 14] * s 1)⟩]
    let msgs : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![9, 10], Negacyclic.ofCoeffs ![15, 16]]
    let B_v : Fin 2 → ℕ := ![1, 2]
    let d₀ : ℕ := 2
    let B_sm₀ : ℕ := 5
    (∑ r : Fin 2, (((d₀ * B_v r : ℕ) : ℝ≥0) / (2 * B_sm₀ + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0) < 1 ∧
      CloseTo (mkMultiPartialReal 3 B_sm₀ cts 1 s)
        (mkMultiPartialSim 3 B_sm₀ cts msgs 1 fun i _ => s i)
        ((∑ r : Fin 2, (((d₀ * B_v r : ℕ) : ℝ≥0) / (2 * B_sm₀ + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  intro s cts msgs B_v d₀ B_sm₀
  refine ⟨?_, mkMultiPartial_closeTo_singleHonest (B_sm := B_sm₀) 3 cts s msgs
    ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![2, -1]] B_v 1 ?_ ?_⟩
  · norm_num [d₀, B_sm₀, B_v, Fin.sum_univ_two]
  · intro r
    fin_cases r <;> simp [cts, msgs, MKCiphertext.phase, Fin.sum_univ_two, add_assoc, add_comm]
  · intro r p
    fin_cases r <;> fin_cases p <;> decide

-- Witness 2: `mkMultiCombine_closeTo_of_ne_univ` and `mkMultiCombine_closeTo_of_ne_univ_lift` at
-- `n = 4, d = 2, Q = 2, q = 257, η = 1`, `C = {0, 2}` (two honest parties `1` and `3`),
-- distinct nonzero secrets and masks, `B_m = ![4, 6]`, `B_v = ![1, 1]`, `B_sm = 5`, `4 / 11 < 1`.
private example :
    let s : Fin 4 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4],
        Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]]
    let cts : Fin 2 → MKCiphertext 4 2 257 :=
      ![⟨![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![3, 2],
            Negacyclic.ofCoeffs ![4, 3], Negacyclic.ofCoeffs ![5, 4]],
          castPoly (Negacyclic.ofCoeffs ![3, -4]) +
            castPoly ((1 : ℤ) • Negacyclic.ofCoeffs ![1, 0]) +
            ∑ i : Fin 4, ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![3, 2],
              Negacyclic.ofCoeffs ![4, 3], Negacyclic.ofCoeffs ![5, 4]] i * s i⟩,
        ⟨![Negacyclic.ofCoeffs ![5, 4], Negacyclic.ofCoeffs ![6, 5],
            Negacyclic.ofCoeffs ![7, 6], Negacyclic.ofCoeffs ![8, 7]],
          castPoly (Negacyclic.ofCoeffs ![5, 6]) +
            castPoly ((1 : ℤ) • Negacyclic.ofCoeffs ![0, -1]) +
            ∑ i : Fin 4, ![Negacyclic.ofCoeffs ![5, 4], Negacyclic.ofCoeffs ![6, 5],
              Negacyclic.ofCoeffs ![7, 6], Negacyclic.ofCoeffs ![8, 7]] i * s i⟩]
    let m_int : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![3, -4], Negacyclic.ofCoeffs ![5, 6]]
    let C : Finset (Fin 4) := {0, 2}
    have hC : C ≠ Finset.univ := by decide
    let B_v : Fin 2 → ℕ := ![1, 1]
    let d₀ : ℕ := 2
    let B_sm₀ : ℕ := 5
    2 ≤ (Finset.univ \ C).card ∧ (1 : Fin 4) ∉ C ∧ (3 : Fin 4) ∉ C ∧
      (ThresholdFHE.canonicalHonest C hC = 1 ∨ ThresholdFHE.canonicalHonest C hC = 3) ∧
      (∑ r : Fin 2, (((d₀ * B_v r : ℕ) : ℝ≥0) / (2 * B_sm₀ + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0) < 1 ∧
      CloseTo (mkMultiCombineReal 1 B_sm₀ cts s C)
        (mkMultiCombineSim 1 B_sm₀ (fun r => castPoly (m_int r)) C)
        ((∑ r : Fin 2, (((d₀ * B_v r : ℕ) : ℝ≥0) / (2 * B_sm₀ + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) ∧
      CloseTo
        ((mkMultiCombineReal 1 B_sm₀ cts s C).map fun view r =>
          (centerLiftPoly (view r).1, (view r).2))
        (mkMultiCombineSimLift 1 B_sm₀ m_int C)
        ((∑ r : Fin 2, (((d₀ * B_v r : ℕ) : ℝ≥0) / (2 * B_sm₀ + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  intro s cts m_int C hC B_v d₀ B_sm₀
  have h13 : ThresholdFHE.canonicalHonest C hC = 1 ∨ ThresholdFHE.canonicalHonest C hC = 3 := by
    have hm := ThresholdFHE.canonicalHonest_mem_sdiff C hC
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hm
    have hne0 : (ThresholdFHE.canonicalHonest C hC).val ≠ 0 := fun h => hm.1 (Fin.ext h)
    have hne2 : (ThresholdFHE.canonicalHonest C hC).val ≠ 2 := fun h => hm.2 (Fin.ext h)
    have hlt := (ThresholdFHE.canonicalHonest C hC).isLt
    rcases (by omega :
        (ThresholdFHE.canonicalHonest C hC).val = 1 ∨
          (ThresholdFHE.canonicalHonest C hC).val = 3) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  refine ⟨by decide, by decide, by decide, h13,
    by norm_num [d₀, B_sm₀, B_v, Fin.sum_univ_two],
    mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm₀) 1 cts s _
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]] B_v ?_ ?_ C hC,
    mkMultiCombine_closeTo_of_ne_univ_lift (B_sm := B_sm₀) 1 cts s m_int
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]] ![4, 6] B_v
      ?_ ?_ ?_ ?_ C hC⟩
  · intro r
    fin_cases r <;> simp [cts, m_int, MKCiphertext.phase, add_assoc] <;> abel
  · intro r p
    fin_cases r <;> fin_cases p <;> decide
  · intro r
    fin_cases r <;> simp [cts, m_int, MKCiphertext.phase, add_assoc] <;> abel
  · intro r p
    fin_cases r <;> fin_cases p <;> decide
  · intro r p
    fin_cases r <;> fin_cases p <;> decide
  · intro r
    fin_cases r <;> decide

-- Witness 3: Full-corruption negative witness (`C = Finset.univ`, `n = 2, d = 1, Q = 1, q = 97`,
-- `η = 1, B_sm = 1`, nonzero `s`, nonzero masks, `phase = 1` vs `msg = 0`): adding back exposed
-- smudging coins recovers the phase with exact `Game.advantage = 1`.
private example :
    let s : Fin 2 → Negacyclic (ZMod 97) 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let masks : Fin 2 → Negacyclic (ZMod 97) 1 :=
      ![Negacyclic.ofCoeffs ![3], Negacyclic.ofCoeffs ![5]]
    let cts : Fin 1 → MKCiphertext 2 1 97 :=
      fun _ => ⟨masks, masks 0 * s 0 + masks 1 * s 1 + Negacyclic.ofCoeffs ![1]⟩
    let msgs : Fin 1 → Negacyclic (ZMod 97) 1 := fun _ => 0
    let test : MultiCombineView 2 1 97 1 Finset.univ → Bool := fun view =>
      decide ((view 0).1 + castPoly (∑ i : Fin 2, (view 0).2 ⟨i, Finset.mem_univ i⟩) = 0)
    Cslib.Crypto.Game.advantage
      ((mkMultiCombineReal 1 1 cts s Finset.univ).map test)
      ((mkMultiCombineSim 1 1 msgs Finset.univ).map test) = 1 := by
  intro s masks cts msgs test
  let test₁ : Negacyclic (ZMod 97) 1 × ((i : (Finset.univ : Finset (Fin 2))) → Negacyclic ℤ 1) →
      Bool := fun p => decide (p.1 + castPoly (∑ i : Fin 2, p.2 ⟨i, Finset.mem_univ i⟩) = 0)
  have htest : test = test₁ ∘ fun view => view 0 := rfl
  have h1 : (Negacyclic.ofCoeffs ![1] : Negacyclic (ZMod 97) 1) ≠ 0 := by decide
  have hph : (cts 0).phase s = Negacyclic.ofCoeffs ![1] := by
    simp [cts, MKCiphertext.phase, Fin.sum_univ_two, add_assoc]
  have hreal : (mkMultiCombineReal 1 1 cts s Finset.univ).map test = _root_.PMF.pure false := by
    rw [mkMultiCombineReal, htest, ← _root_.PMF.map_comp, PMF.piFin_map_eval, _root_.PMF.map_comp]
    have hconst : (test₁ ∘ fun e_sm : Fin 2 → Negacyclic ℤ 1 =>
        (mkCombine (cts 0) fun i => mkPartial 1 (cts 0) i (s i) (e_sm i),
          fun i : (Finset.univ : Finset (Fin 2)) => e_sm i.val)) =
        Function.const _ false := funext fun e_sm => by
      simp only [Function.comp_apply, test₁, mkCombine_eq, hph, Nat.cast_one, one_smul,
        sub_add_cancel]
      exact decide_eq_false h1
    rw [hconst, _root_.PMF.map_const]
  have hsim : (mkMultiCombineSim 1 1 msgs Finset.univ).map test = _root_.PMF.pure true := by
    rw [mkMultiCombineSim, htest, ← _root_.PMF.map_comp, PMF.piFin_map_eval, _root_.PMF.map_comp]
    have hconst : (test₁ ∘ fun e_sm : Fin 2 → Negacyclic ℤ 1 =>
        (msgs 0 - castPoly (((1 : ℕ) : ℤ) • ∑ i : Fin 2, e_sm i),
          fun i : (Finset.univ : Finset (Fin 2)) => e_sm i.val)) =
        Function.const _ true := funext fun e_sm => by
      simp only [Function.comp_apply, test₁, msgs, Nat.cast_one, one_smul, zero_sub,
        neg_add_cancel, decide_true]
      rfl
    rw [hconst, _root_.PMF.map_const]
  rw [hreal, hsim]
  simp [Cslib.Crypto.Game.advantage, Cslib.Crypto.Game.succProbability]

end Cslib.Crypto.RLWE.MultiKey
