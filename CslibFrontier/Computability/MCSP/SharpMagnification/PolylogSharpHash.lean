/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogPerm
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Probability.KWiseIndependent.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed-length sharp hash with a polylogarithmic seed

A step after CLY22 (not that theorem). The detector uses polynomial Feistel permutations
and limited-independence coordinate samples. Composing with an expander walk gives a
nonuniform hash at each sufficiently large input length. The seed has at most
`4 ⌊log₂ n⌋^7` bits and the collision factor is strictly below one.
The uniform explicit binary-seeded hash construction is in `AsymptoticHash.lean`, and the
asymptotic magnification endpoints are in `AsymptoticMagnification.lean`.

## Main results

* `exists_polylogSharpHashB2_logSq` gives the gate, seed and error bounds simultaneously.
* `polylogSharp_collision_lt_one` proves non-vacuity over the entire admitted range.


## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability Finset Fintype
open scoped ENNReal NNReal BigOperators
open Cslib.Crypto.LubyRackoff

section KWiseSampler

/-- Sample `b` coordinates in `Fin n` using a degree-`< k` polynomial hash over `ZMod q`. -/
@[expose] def kwiseSampleCoord {n b q k : ℕ} (hn : 0 < n) [Fact q.Prime] (key : Fin k → ZMod q)
    (j : Fin b) : Fin n :=
  ⟨(polynomialHash key (j.val : ZMod q)).val % n, Nat.mod_lt _ hn⟩

private theorem cast_injective {b q : ℕ} (hbq : b ≤ q) :
    Function.Injective (fun i : Fin b => (i.val : ZMod q)) := by
  intro i j h
  exact Fin.ext ((ZMod.natCast_eq_natCast_iff _ _ _).mp h |>.eq_of_lt_of_lt
    (i.isLt.trans_le hbq) (j.isLt.trans_le hbq))

/-- **Randomness-efficient coordinate sampling:** using a `2 * m_ind`-wise independent polynomial
over `ZMod q` (`b ≤ q`, `n ≤ q ≤ 2 * n`), `b` sampled coordinates miss a weight-`r` string
(`12 * m_ind * n ≤ b * r`) with probability at most `2 * (1 / 2) ^ m_ind`. -/
theorem kwiseSample_miss_prob_le {n b q m_ind r : ℕ} (hn : 0 < n)
    [Fact q.Prime] (hbq : b ≤ q) (hnq : n ≤ q) (hq2n : q ≤ 2 * n) {z : BitString n}
    (hr : r ≤ weight z) (hbr : 12 * m_ind * n ≤ b * r) :
    ((Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false).card : ℝ) /
      (Fintype.card (Fin (2 * m_ind) → ZMod q) : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m_ind := by
  let R := (Finset.univ : Finset (Fin b)).image fun i => (i.val : ZMod q)
  let T := (Finset.univ.filter fun i => z i = true).image fun i => (i.val : ZMod q)
  have hsize : 6 * m_ind * Fintype.card (ZMod q) ≤ #R * #T := by
    have hc : #T = weight z := card_image_of_injective _ (cast_injective hnq)
    have hR : #R = b := (card_image_of_injective _ (cast_injective hbq)).trans (Finset.card_fin b)
    rw [ZMod.card, hR, hc]
    refine le_trans ?_ (hbr.trans (Nat.mul_le_mul_left b hr))
    nlinarith [Nat.mul_le_mul_left m_ind hq2n]
  have hh := isKWiseIndependentHash_polynomialHash (2 * m_ind) (F := ZMod q)
  have hmiss := hh.dens_miss_target_set_le R T hsize
  rw [← Finset.nnratCast_dens]
  refine le_trans (NNRat.cast_le.mpr (dens_le_dens ?_)) hmiss
  simp only [Finset.subset_iff, mem_filter, mem_univ, true_and]
  intro key hkey x hx hmem
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  obtain ⟨i, hi, he⟩ := mem_image.mp hmem
  have heq : kwiseSampleCoord hn key j = i := by
    apply Fin.ext
    simp only [kwiseSampleCoord, ← he, ZMod.val_natCast_of_lt (i.isLt.trans_le hnq),
      Nat.mod_eq_of_lt i.isLt]
  exact Bool.false_ne_true ((hkey j).symm.trans (heq.symm ▸ (mem_filter.mp hi).2))

end KWiseSampler

section ModeratePolylogHash

/-- Fixed-length nonuniform step after CLY22 (see `AsymptoticHash.lean` for the explicit
polynomial-time binary-seeded family). Combining a high-girth 1-detector with iterated 3-round
Luby–Rackoff permutations over `ZMod p × ZMod p` (`n ≤ p ^ 2`) and `k`-wise independent coordinate
sampling over `ZMod q` gives an unconditional `B₂` almost-universal hash of size `2 * n` and
`p ^ (9 * r * t) * q ^ (2 * m_ind)` seeds. -/
private theorem exists_polylogModerateHashB2 {n m b d g r t m_ind p q : ℕ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hg : 3 ≤ g)
    [Fact p.Prime] [Fact q.Prime] (hnp2 : n ≤ p ^ 2) (hbq : b ≤ q) (hnq : n ≤ q)
    (hq2n : q ≤ 2 * n) (hbr : 12 * m_ind * n ≤ b * r) (hEdm : p ^ 2 ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) :
    ∃ H : AlmostUniversalHashB2 n (m + b) (2 * n)
        ⟨(1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
          (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ t) +
          2 * ((1 : ℝ) / 2) ^ m_ind, by positivity⟩,
      @Fintype.card H.seed H.fintype = p ^ (9 * r * t) * q ^ (2 * m_ind) := by
  classical
  obtain ⟨G, hcard, _, hcyc⟩ := exists_highGirth_simpleGraph hg hball hEdm
  let e : Fin (p ^ 2) ≃ ZMod p × ZMod p :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, sq])
  let K := Fin t → Fin 3 → Fin (3 * r) → ZMod p
  let Q := Fin (2 * m_ind) → ZMod q
  have hc : Fintype.card K * Fintype.card Q = p ^ (9 * r * t) * q ^ (2 * m_ind) := by
    simp only [K, Q, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, ← pow_mul]
    ring_nf
  rw [← hc]
  refine exists_incidenceHashB2 (r := r) hn hcard
    (fun ks : K => fun i => e.symm (feistel3IterPerm (3 * r) t ks (e (Fin.castLE hnp2 i))))
    (fun ks => e.symm.injective.comp ((feistel3IterPerm (3 * r) t ks).injective.comp
      (e.injective.comp (Fin.castLE_injective hnp2)))) (kwiseSampleCoord hn) _ ?_ ?_
  · intro edges hi he S hne hr
    have hu := feistel3IterPerm_eulerian_prob_le e hcyc hi he
      (hne.map (f := Fin.castLEEmb hnp2)) ht (by rwa [card_map] : #(S.map (Fin.castLEEmb hnp2)) ≤ r)
      le_rfl
    simp only [Finset.map_eq_image, Finset.image_image, Fin.coe_castLEEmb, Function.comp_def] at hu
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  · intro z hr
    exact (kwiseSample_miss_prob_le hn hbq hnq hq2n hr.le hbr).trans
      (le_add_of_nonneg_left (by positivity))

end ModeratePolylogHash

section PolylogSharpHash

private theorem log_scale {L : ℕ} (hL : 32768 ≤ L) : 2048 * Nat.log 2 L ≤ L := by
  have grow (k : ℕ) (hk : 15 ≤ k) : 2048 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  exact (grow _ (Nat.le_log_of_pow_le (by decide) hL)).trans
    (Nat.pow_log_le_self _ (by omega))

private theorem polylog_length_le {L : ℕ} (hL : 32768 ≤ L) :
    40960 ≤ L ^ 2 / (1280 * Nat.log 2 L) := by
  let k := Nat.log 2 L
  have hk : 15 ≤ k := Nat.le_log_of_pow_le (by decide) hL
  have hlin : 2048 * k ≤ L := log_scale hL
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  change 40960 * (1280 * k) ≤ L ^ 2
  nlinarith [Nat.mul_le_mul hlin hL]

/-- At every admitted length the collision factor is strictly smaller than one. -/
theorem polylogSharp_collision_lt_one {n : ℕ} (hn : 32768 ≤ Nat.log 2 n) :
    let L := Nat.log 2 n
    let ℓ : ℕ := L ^ 2 / (1280 * Nat.log 2 L)
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 := by
  intro L ℓ
  have hL : 32768 ≤ L := hn
  have h : 40960 ≤ ℓ := polylog_length_le hL
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have he : 5 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  refine he.trans_le (Real.exp_le_exp.mpr ?_)
  linarith [show (40960 : ℝ) ≤ ℓ by exact_mod_cast h]

private theorem detector_radius {L LL : ℕ} (hLL : 7 ≤ LL) :
    128 * (48 * (L ^ 2 / (1280 * LL)) * L ^ 2) ≤ L ^ 4 := by
  have h := Nat.div_mul_le_self (L ^ 2) (1280 * LL)
  have := Nat.mul_le_mul_left (L ^ 2 / (1280 * LL)) (show 128 * 48 ≤ 1280 * LL by omega)
  nlinarith [Nat.mul_le_mul_right (L ^ 2) (this.trans h)]

private theorem polylog_term1_le {n p : ℕ} (hn : 2 ^ 128 ≤ n) (hnp2 : n ≤ p ^ 2) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    let α := (L / (16 * LL) + 3 - 1) / 2
    1 / (((p ^ 2 - r + α).choose α : ℕ) : ℝ) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ r α
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hm : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self _ _
  obtain ⟨hle, hexp⟩ := detector_girth_bounds (by omega : 2 ≤ L)
    (by omega : 0 < 16 * LL) ((Nat.mul_le_mul_left ℓ (by omega)).trans hm)
  refine detector_error_le hn hle hexp ?_
  · have hr : 128 * r ≤ L ^ 4 := detector_radius hLL
    have := four_mul_log_pow_four_le hn
    unfold L at *
    omega

private theorem polylog_feistel_term_le {n p : ℕ} (hn : 2 ^ 128 ≤ n)
    (hlarge : 32768 ≤ Nat.log 2 n) (hnp2 : n < p ^ 2) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ r
  change 32768 ≤ L at hlarge
  have hLL : 15 ≤ LL := by nat_log
  have hlin : 2048 * LL ≤ L := log_scale hlarge
  have hr : r ≤ L ^ 4 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans
    (detector_radius (by omega : 7 ≤ LL))
  have hbase : 6 * r ^ 2 * 2 ^ (L / 16) ≤ p := by
    have hLlt : L < 2 ^ (LL + 1) := by nat_log
    have h2L : 2 ^ L ≤ n := by nat_log
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine le_trans ?_ hnp2.le
    nat_log
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by nlinarith)
  have hstep : 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2) ≤
      ((2 : ℝ) ^ (L / 16))⁻¹ := by
    have hd : (r.choose 2 : ℝ) / p ^ 2 ≤ (r.choose 2 : ℝ) / p :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
    calc
      _ ≤ 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p) := by gcongr
      _ = 6 * (r.choose 2 : ℝ) / p := by ring
      _ ≤ _ := by
        rw [← one_div, div_le_div_iff₀ (by linarith : 0 < (p : ℝ)) (by positivity), one_mul]
        exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6
          (Nat.choose_le_pow r 2))).trans hbase
  have hℓ : ℓ ≤ L / 16 * L := by
    have h := Nat.div_mul_le_self (L ^ 2) (1280 * LL)
    have h1 := Nat.mul_le_mul_left ℓ (show 32 ≤ 1280 * LL by omega)
    nlinarith [Nat.mul_le_mul_right L (show L ≤ 32 * (L / 16) by omega), h1.trans h]
  rw [neg_div, Real.exp_neg]
  refine (mul_le_of_le_one_left (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
  refine (pow_le_pow_left₀ (by positivity) hstep L).trans ?_
  rw [inv_pow, ← pow_mul]
  exact inv_anti₀ (Real.exp_pos _) ((real_exp_div_le_two_pow ℓ).trans
    (pow_le_pow_right₀ (by norm_num) hℓ))

private theorem polylog_seed_bound {n p q m b : ℕ} (hn : 2 ^ 128 ≤ n)
    (hp_ub : p ≤ 2 * Nat.sqrt n) (hq_ub : q ≤ 2 * n) (hmb : m + b ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    p ^ (9 * r * L) * q ^ (2 * (ℓ + 1)) * 2 ^ (4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ) ≤
      2 ^ (4 * L ^ 7) := by
  intro L LL ℓ r
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hnlt : n < 2 ^ (L + 1) := by nat_log
  have hp : p ≤ 2 * n := hp_ub.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le_self n))
  have hℓ : ℓ ≤ L ^ 2 := Nat.div_le_self _ _
  have hr : 128 * r ≤ L ^ 4 := detector_radius hLL
  have hexp : 9 * r * L + 2 * (ℓ + 1) ≤ L ^ 5 := by
    have h3 : L ^ 3 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.mul_le_mul_right (L ^ 2) hL, Nat.mul_le_mul_right L hr]
  have hcost : (L + 2) * (9 * r * L + 2 * (ℓ + 1)) ≤ L ^ 7 := by
    nlinarith only [Nat.mul_le_mul (show L + 2 ≤ L ^ 2 by nlinarith) hexp]
  have hc : 4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ ≤ L ^ 7 := by
    have hlog : Nat.log 2 (10 * (m + b)) ≤ L + 5 := by nat_log
    have h3 : L ^ 3 ≤ L ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.mul_le_mul_right (L ^ 2) hL]
  have h2n : 2 * n ≤ 2 ^ (L + 2) := by nat_log
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (hp.trans h2n) _) (Nat.pow_le_pow_left (hq_ub.trans h2n) _))).trans ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem moderate_parameters {n p ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hp : p ^ 2 ≤ 4 * n)
    (hℓ : 1 ≤ ℓ) :
    let L := Nat.log 2 n
    let m := n / L ^ 2
    m + m ≤ n ∧ 12 * (ℓ + 1) * n ≤ m * (48 * ℓ * L ^ 2) ∧
      p ^ 2 ≤ (8 * L ^ 2 + 8) * m / 2 := by
  intro L m
  have hL : 128 ≤ L := by nat_log
  have hL4 : 4 * L ^ 4 ≤ n := four_mul_log_pow_four_le hn
  have hm : L ^ 2 ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hlo : m * L ^ 2 ≤ n := Nat.div_mul_le_self n _
  have hhi : n < m * L ^ 2 + L ^ 2 := Nat.lt_div_mul_add (by positivity)
  have hn' : n ≤ 2 * (m * L ^ 2) := by nlinarith
  have h2 : 2 ≤ L ^ 2 := by nlinarith
  refine ⟨by nlinarith [Nat.mul_le_mul_left m h2], ?_, ?_⟩
  · have := Nat.mul_le_mul (show 12 * (ℓ + 1) ≤ 24 * ℓ by omega) hn'
    nlinarith only [this]
  · rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith

private theorem polylog_error {n p : ℕ} (hn : 2 ^ 128 ≤ n)
    (hlarge : 32768 ≤ Nat.log 2 n) (hnp2 : n < p ^ 2) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let g := L / (16 * LL) + 3
    let r := 48 * ℓ * L ^ 2
    let m_ind := ℓ + 1
    ((((1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L) +
        2 * ((1 : ℝ) / 2) ^ m_ind) + (1 - (1 : ℝ) / 20480) ^ ℓ)) ≤
      5 * Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ g r m_ind
  have ht1 := polylog_term1_le hn hnp2.le
  have ht2 := polylog_feistel_term_le hn hlarge hnp2
  have ht3 : 2 * ((1 : ℝ) / 2) ^ m_ind ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    unfold m_ind
    rw [pow_succ', ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      one_div, inv_pow, neg_div, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (real_exp_div_le_two_pow ℓ)
  have ht4 := expanderWalk_error_le ℓ
  linarith [Real.exp_pos (-(ℓ : ℝ) / 20480)]

/-- Fixed-length nonuniform step after CLY22: at each fixed length we obtain a hash with
polylogarithmic seed length and collision factor below one. See `AsymptoticHash.lean` for the
uniform explicit binary-seeded family and `AsymptoticMagnification.lean` for the asymptotic
magnification endpoints. -/
theorem exists_polylogSharpHashB2_logSq {n : ℕ} (hn : 32768 ≤ Nat.log 2 n) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    ∃ H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩,
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) := by
  classical
  intro L LL ℓ
  refine ⟨polylogSharp_collision_lt_one hn, ?_⟩
  have hlarge : 32768 ≤ L := hn
  have hℓ : 1 ≤ ℓ := le_trans (by decide) (polylog_length_le hlarge)
  have hpos : 0 < n := lt_of_lt_of_le (by omega : 0 < L) (Nat.log_le_self 2 n)
  have hn : 2 ^ 128 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 128 ≤ L)).trans (Nat.pow_log_le_self _ hpos.ne')
  have hLL : 7 ≤ LL := by nat_log
  obtain ⟨p, hp_prime, hsqrt_lt, hp_ub⟩ := Nat.bertrand _ (Nat.sqrt_pos.mpr hpos).ne'
  obtain ⟨q, hq_prime, hn_lt_q, hq_ub⟩ := Nat.bertrand n (by omega)
  have _hp : Fact p.Prime := ⟨hp_prime⟩
  have _hq : Fact q.Prime := ⟨hq_prime⟩
  have hnp2 : n < p ^ 2 :=
    (Nat.lt_succ_sqrt n).trans_le (by simpa only [sq] using Nat.mul_le_mul hsqrt_lt hsqrt_lt)
  have hp2_ub : p ^ 2 ≤ 4 * n := (Nat.pow_le_pow_left hp_ub 2).trans (by
    have := Nat.sqrt_le n
    nlinarith)
  let m := n / L ^ 2
  let d := 8 * L ^ 2 + 8
  let g := L / (16 * LL) + 3
  obtain ⟨hmb, hbr, hEdm⟩ := moderate_parameters hn hp2_ub hℓ
  have hbq : m ≤ q := (Nat.div_le_self n _).trans hn_lt_q.le
  have hball : (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
    apply sharp_ball_bound hn
    · change 2 * (8 * L ^ 2 + 8) + 1 ≤ 32 * L ^ 2
      nlinarith
    · exact Nat.add_le_add_right (Nat.div_le_div_left (by omega : 8 * LL ≤ 16 * LL)
        (by omega : 0 < 8 * LL)) 1
  obtain ⟨H₁, hH₁_seed⟩ := exists_polylogModerateHashB2 (by omega)
    (by omega : 1 ≤ L) (Nat.le_add_left 3 _ : 3 ≤ g) hnp2.le hbq hn_lt_q.le hq_ub hbr hEdm hball
  obtain ⟨H₂, hH₂_seed⟩ := exists_expanderWalkHashB2_seed_le (m + m) ℓ hℓ
  have hsize : 2 * n + ((m + m) * ℓ + 1) ≤ 2 * n + n / (32 * LL) + 1 := by
    have hq : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self _ _
    have hdiv := sharp_hash_overhead_le n (by omega : 0 < LL)
      ((Nat.mul_le_mul_left ℓ (by omega)).trans hq)
    rw [← two_mul m, ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_left hdiv _) _
  have herr := polylog_error hn hlarge hnp2
  refine ⟨(H₂.comp H₁).weaken hsize (NNReal.coe_le_coe.mp herr), ?_⟩
  refine ((AlmostUniversalHashB2.card_seed_weaken _ hsize _).trans
    (AlmostUniversalHashB2.card_seed_comp H₂ H₁)).trans_le ?_
  exact (Nat.mul_le_mul hH₁_seed.le hH₂_seed).trans (polylog_seed_bound hn hp_ub hq_ub hmb)

end PolylogSharpHash

end Cslib.MCSP.SharpMagnification
