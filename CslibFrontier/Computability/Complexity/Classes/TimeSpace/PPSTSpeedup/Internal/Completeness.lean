/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.Soundness
public import CslibFrontier.Foundations.Data.Nat.LogStar
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# PPST parameter selection, witness arithmetic, and verifier completeness

Internal completeness module for the PPST (1983) `Σ₄TIME` speedup:

* Uniform parameter selection `(b, q, J)` separating the small-time regime from the asymptotic
  segregator regime `b = (T.size + 1) ^ (dScan + 2)`, `q = ⌈T / b⌉`.
* Honest-witness length and linear-clock runtime arithmetic.
* `Cslib.Complexity.PPST.ppstVerifier_complete_of_core`: constructs `(u₁, u₃)` meeting the
  `mem_SigmaFourTIME_of_honest_time_le` completeness and honest-runtime obligations.
-/

public section

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open Finset Cslib.Complexity Cslib.Complexity.HPV

/-! ### Part 1: Parameter selection and honest-witness arithmetic -/

private structure PPSTChoice {k : ℕ} {State : Type} (M : MultiTapeTM k Bool State)
    (dScan dLoc C_loc_fac C_small : ℕ) (x : List Bool) (T : ℕ) where
  b : ℕ
  q : ℕ
  hb_pos : 1 ≤ b
  hq_pos : 1 ≤ q
  hT_le_qb : T ≤ q * b
  hq_b : q ≤ 2 * (T / (Nat.logStar T + 1)) + C_small
  hscan_b : (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) + C_small
  hloc_b : (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small
  J : Finset (Fin q)
  hlast_mem : ⟨q - 1, by omega⟩ ∈ J
  hJ_b : #J * (b + q.size + 1) ≤
    256 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small
  hanc_b : ∀ v : Fin q,
    #(ancestorsAvoiding (scheduleMultiPushdownGraph (trueSched M b q x)) J v) * (b + q.size + 1) ≤
      512 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small

private def ppstCWit (k Cv Cmv C_loc_fac C_small : ℕ) : ℕ :=
  4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)

private def ppstK (Ccore C_wit C_loc_fac C_small cM' : ℕ) : ℕ :=
  (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * (3 * cM' + 4) + 256

private theorem logStar_two_pow_le (m : ℕ) : Nat.logStar (2 ^ m) ≤ Nat.logStar m + 1 :=
  Nat.logStar_le_iff.2 <| by
    rw [Nat.twoTower_succ]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_twoTower_logStar m)

private theorem exists_logStar_div_size_pow (D : ℕ) :
    ∃ N₀ : ℕ, ∀ T, N₀ ≤ T → Nat.logStar T ≤ Nat.logStar (T / (T.size + 1) ^ D) + 1 := by
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le (D + 2)
  refine ⟨max (2 ^ (2 * C + 2)) 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hsz_gt : 2 * C + 2 < T.size := Nat.lt_size.mpr ((le_max_left _ _).trans hT)
  have hCT := hC T
  rw [length_encNat_eq_size] at hCT
  have hCpos : 0 < C :=
    Nat.pos_of_mul_pos_right ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hCT)
  have hpow : (T.size + 1) ^ (D + 2) = (T.size + 1) * (T.size + 1) * (T.size + 1) ^ D := by
    rw [pow_add, pow_two]
    ring
  have h1 : (2 * C) * (T.size * (T.size + 1) ^ D) ≤ (T.size + 1) ^ (D + 2) := by
    rw [hpow]
    have : 2 * C * T.size ≤ (T.size + 1) * (T.size + 1) := by nlinarith only [hsz_gt]
    exact (Nat.mul_le_mul_right _ this).trans_eq' (by ring)
  have hsz_le_div : T.size ≤ T / (T.size + 1) ^ D :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr
      (Nat.le_of_mul_le_mul_left (h1.trans (hCT.trans
        ((Nat.mul_le_mul_left C (by omega : T + 1 ≤ 2 * T)).trans_eq (by ring)))) (by omega))
  exact (Nat.logStar_mono ((Nat.lt_size_self T).le.trans
    (Nat.pow_le_pow_right Nat.two_pos hsz_le_div))).trans (logStar_two_pow_le _)

private lemma choose_ppst_params_loc_bound {dScan dLoc C_sz_loc T q : ℕ}
    (hC_sz_loc : ((encNat T).length + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) ≤ C_sz_loc * (T + 1))
    (hqsz_le : q.size ≤ T.size) (hls_le_sz1 : Nat.logStar T + 1 ≤ T.size + 2) :
    let b := (T.size + 1) ^ (dScan + 2)
    (b + q.size + 1) ^ dLoc ≤
      (2 ^ (dLoc + 2) * C_sz_loc + 8) * (T / (Nat.logStar T + 1) + 1) := by
  intro b
  have hsz_le_b : T.size + 1 ≤ b := Nat.le_self_pow (by omega) (T.size + 1)
  have hpow_l : (b + q.size + 1) ^ dLoc ≤ 2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc) :=
    ((Nat.pow_le_pow_left (by omega : b + q.size + 1 ≤ 2 * b) dLoc).trans_eq
      (mul_pow _ _ _)).trans_eq (by rw [← pow_mul])
  rw [length_encNat_eq_size] at hC_sz_loc
  have hpow_sz : (T.size + 1) ^ ((dScan + 2) * dLoc + 1) ≤ C_sz_loc * (T + 1) :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hC_sz_loc
  have hmul_ls : (b + q.size + 1) ^ dLoc * (Nat.logStar T + 1) ≤
      2 ^ (dLoc + 1) * C_sz_loc * (T + 1) := by
    have h1 := Nat.mul_le_mul hpow_l (by omega : Nat.logStar T + 1 ≤ 2 * (T.size + 1))
    have h2 : 2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc) * (2 * (T.size + 1)) =
        2 ^ (dLoc + 1) * (T.size + 1) ^ ((dScan + 2) * dLoc + 1) := by
      rw [pow_succ, pow_succ]
      ring
    have h3 := Nat.mul_le_mul_left (2 ^ (dLoc + 1)) hpow_sz
    linarith
  have hT_lt : T < (Nat.logStar T + 1) * (T / (Nat.logStar T + 1) + 1) :=
    Nat.lt_mul_div_succ T (Nat.succ_pos _)
  have hdiv2 : (2 ^ (dLoc + 1) * C_sz_loc * (T + 1)) / (Nat.logStar T + 1) ≤
      2 ^ (dLoc + 2) * C_sz_loc * (T / (Nat.logStar T + 1) + 1) :=
    Nat.div_le_of_le_mul <| by
      refine (Nat.mul_le_mul_left (2 ^ (dLoc + 1) * C_sz_loc)
        (by omega : T + 1 ≤ 2 * ((Nat.logStar T + 1) * (T / (Nat.logStar T + 1) + 1)))).trans_eq ?_
      rw [pow_succ]
      ring
  exact ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hmul_ls).trans
    (hdiv2.trans (Nat.mul_le_mul_right _ (by omega)))

private lemma choose_ppst_params_arith {dScan dLoc N₀_seg N₀_ls C_sz_loc C_sz_b T : ℕ}
    (hN₀_pos : 1 ≤ N₀_seg)
    (hls_div : ∀ n, N₀_ls ≤ n → Nat.logStar n ≤ Nat.logStar (n / (n.size + 1) ^ (dScan + 2)) + 1)
    (hC_sz_loc : ∀ n, ((encNat n).length + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) ≤
      C_sz_loc * (n + 1))
    (hC_sz_b : ∀ n, ((encNat n).length + 1) ^ (dScan + 4) ≤ C_sz_b * (n + 1))
    (hT_ge_ls : N₀_ls ≤ T)
    (hT_ge_pow : 2 ^ (2 * C_sz_b * (N₀_seg + 4) + 4) ≤ T)
    (hT_ge16 : 16 ≤ T) :
    let b := (T.size + 1) ^ (dScan + 2)
    let q := (T + b - 1) / b
    1 ≤ b ∧ N₀_seg ≤ q ∧ T ≤ q * b ∧ q * b ≤ 2 * T ∧
    q ≤ 2 * (T / (Nat.logStar T + 1)) ∧
    (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) ∧
    (b + q.size + 1) ^ dLoc ≤ (2 ^ (dLoc + 2) * C_sz_loc + 8) * (T / (Nat.logStar T + 1) + 1) ∧
    q.size + 1 ≤ b ∧ Nat.logStar T + 1 ≤ 2 * (Nat.logStar q + 1) := by
  intro b q
  have hTsz_gt : 2 * C_sz_b * (N₀_seg + 4) + 4 < T.size := Nat.lt_size.mpr hT_ge_pow
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsz_b := hC_sz_b T
  rw [length_encNat_eq_size] at hsz_b
  have hNb_le_T : (N₀_seg + 4) * b ≤ T := by
    have h1 : (2 * C_sz_b) * ((N₀_seg + 4) * b) ≤ (T.size + 1) ^ (dScan + 3) := by
      rw [pow_succ' (T.size + 1) (dScan + 2), ← mul_assoc]
      exact Nat.mul_le_mul_right b (by omega)
    have h2 : (T.size + 1) ^ (dScan + 3) ≤ (2 * C_sz_b) * T :=
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hsz_b).trans
        ((Nat.mul_le_mul_left C_sz_b (by omega : T + 1 ≤ 2 * T)).trans_eq (by ring))
    exact Nat.le_of_mul_le_mul_left (h1.trans h2)
      (Nat.mul_pos (by decide)
        (Nat.pos_of_mul_pos_right ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hsz_b)))
  have hTb_ge : N₀_seg + 4 ≤ T / b := (Nat.le_div_iff_mul_le hb_pos).mpr hNb_le_T
  have hTb_le_q : T / b ≤ q := Nat.div_le_div_right (by omega)
  have hq_le_Tb1 : q ≤ T / b + 1 :=
    (Nat.div_le_div_right (by omega : T + b - 1 ≤ T + b)).trans (by rw [Nat.add_div_right T hb_pos])
  have hT_le_qb : T ≤ q * b := by
    have := Nat.div_add_mod (T + b - 1) b
    have := Nat.mod_lt (T + b - 1) hb_pos
    have : b * ((T + b - 1) / b) = q * b := Nat.mul_comm b q
    omega
  have hq_le_T : q ≤ T :=
    (Nat.div_le_div_right (by
      have := Nat.le_mul_of_pos_left T hb_pos
      omega : T + b - 1 ≤ b * T + (b - 1))).trans_eq
      (by rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (by omega), add_zero])
  have hqsz_le : q.size ≤ T.size := Nat.size_le_size hq_le_T
  have hls_le_sz1 : Nat.logStar T + 1 ≤ T.size + 2 := by
    have := (Nat.logStar_mono (Nat.lt_size_self T).le).trans (logStar_two_pow_le T.size)
    have := Nat.logStar_le_self T.size
    omega
  have hls_le_sq : Nat.logStar T + 1 ≤ (T.size + 1) ^ 2 := by nlinarith only [hls_le_sz1, hTsz_gt]
  have hTb_div_ls : (T / b) * (T.size + 1) ^ dScan ≤ T / (Nat.logStar T + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr <|
      (((Nat.mul_le_mul_left _ hls_le_sq).trans_eq (Nat.mul_assoc _ _ _)).trans_eq
        (congrArg (T / b * ·) (pow_add (T.size + 1) dScan 2).symm)).trans
          (Nat.div_mul_le_self T b)
  refine ⟨hb_pos, by omega, hT_le_qb,
    by nlinarith only [hq_le_Tb1, hNb_le_T, hN₀_pos, Nat.div_mul_le_self T b], ?_, ?_,
    choose_ppst_params_loc_bound (hC_sz_loc T) hqsz_le hls_le_sz1,
    (by omega : q.size + 1 ≤ T.size + 1).trans (Nat.le_self_pow (by omega) _), ?_⟩
  · have := (Nat.le_mul_of_pos_right (T / b) (Nat.one_le_pow dScan _ (Nat.succ_pos _))).trans
      hTb_div_ls
    omega
  · have hmul := Nat.mul_le_mul (by omega : q + 1 ≤ 2 * (T / b))
      (Nat.pow_le_pow_left (by omega : q.size + 1 ≤ T.size + 1) dScan)
    rw [Nat.mul_assoc] at hmul
    have := Nat.mul_le_mul_left 2 hTb_div_ls
    omega
  · have hls1 : Nat.logStar T ≤ Nat.logStar (T / b) + 1 := hls_div T hT_ge_ls
    have := Nat.logStar_mono hTb_le_q
    omega

private lemma choose_ppst_params {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (dScan dLoc : ℕ) (hdLoc : 1 ≤ dLoc) :
    ∃ (C_loc_fac C_small : ℕ), 1 ≤ C_loc_fac ∧
      ∀ (x : List Bool) (T : ℕ), 1 ≤ T →
        Nonempty (PPSTChoice M dScan dLoc C_loc_fac C_small x T) := by
  obtain ⟨N₀_seg, hN₀_pos, hSeg⟩ := exists_segregator_multiPushdown_logStar (r := 2 * k + 1)
  obtain ⟨N₀_ls, hls_div⟩ := exists_logStar_div_size_pow (dScan + 2)
  obtain ⟨C_sz_loc, hC_sz_loc⟩ := exists_pow_length_encNat_le ((dScan + 2) * dLoc + dLoc + 2)
  obtain ⟨C_sz_b, hC_sz_b⟩ := exists_pow_length_encNat_le (dScan + 4)
  let T₀ : ℕ := max N₀_ls (max (2 ^ (2 * C_sz_b * (N₀_seg + 4) + 4)) 16)
  let C_loc_fac : ℕ := 2 ^ (dLoc + 2) * C_sz_loc + 8
  let C_small : ℕ := (T₀ + 2) * (T₀ + 2) ^ dScan + (T₀ + 4) ^ dLoc +
    256 * (k + 2) * (T₀ + 2) ^ 2 + 64
  have hCf_pos : 1 ≤ C_loc_fac := by
    dsimp only [C_loc_fac]
    omega
  refine ⟨C_loc_fac, C_small, hCf_pos, fun x T hT_pos => ?_⟩
  by_cases hsmall : T < T₀
  · have hsz : T.size ≤ T := Nat.size_le.mpr Nat.lt_two_pow_self
    have hsq_le : (T₀ + 2) ^ 2 ≤ C_small := by
      have := Nat.le_mul_of_pos_left ((T₀ + 2) ^ 2) (by omega : 0 < 256 * (k + 2))
      omega
    have hfin_le (S : Finset (Fin T)) : #S * (1 + T.size + 1) ≤ C_small := by
      have hc : #S ≤ T := (Finset.card_le_univ S).trans_eq (Fintype.card_fin T)
      nlinarith only [hsmall, hsz, hsq_le, hc]
    have hscan_sm : (T + 1) * (T.size + 1) ^ dScan ≤ C_small :=
      (Nat.mul_le_mul (by omega : T + 1 ≤ T₀ + 2)
        (Nat.pow_le_pow_left (by omega : T.size + 1 ≤ T₀ + 2) dScan)).trans (by omega)
    have hloc_sm : (1 + T.size + 1) ^ dLoc ≤ C_small :=
      (Nat.pow_le_pow_left (by omega : 1 + T.size + 1 ≤ T₀ + 4) dLoc).trans (by omega)
    have hT_le_sq : T ≤ (T₀ + 2) ^ 2 := by nlinarith only [hsmall]
    exact ⟨⟨1, T, le_rfl, hT_pos, by rw [mul_one], by omega, by omega, by omega,
      Finset.univ, Finset.mem_univ _, (hfin_le _).trans (Nat.le_add_left _ _),
      fun _ => (hfin_le _).trans (Nat.le_add_left _ _)⟩⟩
  · have hT_ge₀ : T₀ ≤ T := Nat.le_of_not_lt hsmall
    obtain ⟨hb_pos, hq_ge, hT_le_qb, hqb_le_2T, hq_b, hscan_b, hloc_b, hsz_le_b, hls_q⟩ :=
      choose_ppst_params_arith hN₀_pos hls_div hC_sz_loc hC_sz_b
        ((le_max_left _ _).trans hT_ge₀)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge₀)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hT_ge₀)
    set b := (T.size + 1) ^ (dScan + 2)
    set q := (T + b - 1) / b
    set Q := T / (Nat.logStar T + 1) + 1
    have hb_le_Tls : b ≤ C_loc_fac * Q :=
      ((by omega : b ≤ b + q.size + 1).trans (Nat.le_self_pow (by omega) _)).trans hloc_b
    obtain ⟨J, hlast, hJ_card, hanc_card⟩ :=
      hSeg q hq_ge (scheduleMultiPushdownGraph (trueSched M b q x))
    have hq_div_b (c : ℕ) : (c * q / (Nat.logStar q + 1)) * (2 * b) ≤ 8 * c * Q := by
      have hstep1 := Nat.mul_le_mul_left ((c * q / (Nat.logStar q + 1)) * (2 * b)) hls_q
      have hstep2 : (c * q / (Nat.logStar q + 1)) * (2 * b) * (2 * (Nat.logStar q + 1)) ≤
          4 * c * (q * b) := by
        have : (c * q / (Nat.logStar q + 1)) * (2 * b) * (2 * (Nat.logStar q + 1)) =
            4 * ((c * q / (Nat.logStar q + 1)) * (Nat.logStar q + 1)) * b := by ring
        rw [this]
        have := Nat.mul_le_mul_right b
          (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (c * q) (Nat.logStar q + 1)))
        linarith
      have h1 : (c * q / (Nat.logStar q + 1)) * (2 * b) * (Nat.logStar T + 1) ≤ 8 * c * T := by
        have := Nat.mul_le_mul_left (4 * c) hqb_le_2T
        linarith
      have hTle : T ≤ (Nat.logStar T + 1) * Q := (Nat.lt_mul_div_succ T (Nat.succ_pos _)).le
      exact ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr h1).trans
        (Nat.div_le_of_le_mul (by linarith [Nat.mul_le_mul_left (8 * c) hTle]))
    have hseg_bound (y c1 c2 m : ℕ) (hy : y ≤ c1 * q / (Nat.logStar q + 1) + c2)
        (hc1 : 8 * c1 ≤ m * (k + 2)) (hc2 : 2 * c2 ≤ m * (k + 2)) :
        y * (b + q.size + 1) ≤ (2 * m) * (k + 2) * C_loc_fac * Q + C_small := by
      have h1 := Nat.mul_le_mul hy (by omega : b + q.size + 1 ≤ 2 * b)
      have h2 := hq_div_b c1
      have hA : 8 * c1 * Q ≤ m * (k + 2) * C_loc_fac * Q :=
        Nat.mul_le_mul_right Q (hc1.trans (Nat.le_mul_of_pos_right _ hCf_pos))
      have hB : c2 * (2 * b) ≤ m * (k + 2) * C_loc_fac * Q := by
        have := Nat.mul_le_mul_left (2 * c2) hb_le_Tls
        have := Nat.mul_le_mul_right (C_loc_fac * Q) hc2
        linarith
      rw [Nat.add_mul] at h1
      linarith
    exact ⟨⟨b, q, hb_pos, by omega, hT_le_qb, by omega, by omega,
      hloc_b.trans (Nat.le_add_right _ _), J, hlast,
      hseg_bound _ (8 * (2 * k + 1 + 1)) 2 128 hJ_card (by omega) (by omega),
      fun v => hseg_bound _ (16 * (2 * k + 1)) 1 256
        (by simpa only [Nat.add_comm 1] using hanc_card v) (by omega) (by omega)⟩⟩

private lemma ppst_table_len_bound {m k Cv Cmv C_loc_fac C_small b qSize card Q : ℕ}
    (hm : 1 ≤ m) (hQ1 : 1 ≤ Q)
    (hcard : card * (b + qSize + 1) ≤ m * (k + 2) * C_loc_fac * Q + C_small) :
    2 * (card * (2 * qSize + 1)) + card * (2 * (Cv * (b + 1)) + 1) ≤
      2 * m * ((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) * Q := by
  have hQ : card * (b + qSize + 1) ≤ (m * (k + 2) * C_loc_fac + C_small) * Q := by
    linarith [Nat.le_mul_of_pos_right C_small hQ1]
  have hlin : 2 * (2 * qSize + 1) + (2 * (Cv * (b + 1)) + 1) ≤ (2 * Cv + 6) * (b + qSize + 1) := by
    nlinarith only
  have h1 := Nat.mul_le_mul_left card hlin
  have h2 : m * (k + 2) * C_loc_fac + C_small ≤ m * (k + 2) * (C_loc_fac + C_small + 64) := by
    have : C_small ≤ m * (k + 2) * C_small :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hm (by omega))
    nlinarith only [this]
  have h3 := Nat.mul_le_mul (by omega : 2 * Cv + 6 ≤ 2 * (Cv + Cmv + 16)) h2
  linarith [Nat.mul_le_mul_left (2 * Cv + 6) hQ, Nat.mul_le_mul_right Q h3]

private lemma ppst_wit_len_le_K {Ccore C_loc_fac C_small cM' C_wit n t_div T_div len : ℕ}
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM') (hcore : len ≤ C_wit * (T_div + 1)) :
    len ≤ ppstK Ccore C_wit C_loc_fac C_small cM' * (n + t_div) +
      ppstK Ccore C_wit C_loc_fac C_small cM' := by
  have h1 : T_div + 1 ≤ (3 * cM' + 4) * (n + t_div + 1) := by nlinarith only [hT_div_le]
  have hCK : C_wit * (3 * cM' + 4) ≤ ppstK Ccore C_wit C_loc_fac C_small cM' := by
    unfold ppstK
    have : C_wit ≤ (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) := by
      nlinarith only
    linarith [Nat.mul_le_mul_right (3 * cM' + 4) this]
  linarith [Nat.mul_le_mul_left C_wit h1, Nat.mul_le_mul_right (n + t_div + 1) hCK]

private lemma ppst_u1_len_bound {k Cv Cmv Ccore dLoc C_loc_fac C_small cM' : ℕ}
    {n t_div T_div b q cardJ lenB lenS lenJI lenJV u1Len : ℕ}
    (hdLoc : 1 ≤ dLoc) (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hq_b : q ≤ 2 * T_div + C_small)
    (hloc_b : (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T_div + 1) + C_small)
    (hJ_b : cardJ * (b + q.size + 1) ≤ 256 * (k + 2) * C_loc_fac * (T_div + 1) + C_small)
    (hlenB : lenB ≤ b) (hlenS : lenS ≤ q * (2 * Cmv + 1))
    (hlenJI : lenJI ≤ cardJ * (2 * q.size + 1))
    (hlenJV : lenJV ≤ cardJ * (2 * (Cv * (b + 1)) + 1))
    (hu1_eq : u1Len = 2 * lenB + 1 + (2 * lenS + 1 + (2 * lenJI + 1 + lenJV))) :
    let C_wit := ppstCWit k Cv Cmv C_loc_fac C_small
    let K := ppstK Ccore C_wit C_loc_fac C_small cM'
    u1Len ≤ C_wit * (T_div + 1) ∧ u1Len ≤ K * (n + t_div) + K := by
  set Q := T_div + 1
  set B := (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hb_Q : lenB ≤ B * Q := by
    have h1 : b ≤ (C_loc_fac + C_small) * Q := by
      have := ((by omega : b ≤ b + q.size + 1).trans (Nat.le_self_pow (by omega) _)).trans hloc_b
      linarith [Nat.le_mul_of_pos_right C_small hQ1]
    have h2 : C_loc_fac + C_small ≤ B :=
      (by omega : C_loc_fac + C_small ≤ C_loc_fac + C_small + 64).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
    linarith [Nat.mul_le_mul_right Q h2]
  have hσ_Q : lenS ≤ 2 * B * Q := by
    have hQ_eq : Q = T_div + 1 := rfl
    have hq_Q : q ≤ (2 + C_small) * Q := by linarith [Nat.le_mul_of_pos_right C_small hQ1]
    have h2 : (2 + C_small) * (2 * Cmv + 1) ≤ 2 * B := by
      have := (Nat.mul_le_mul (by omega : 2 + C_small ≤ C_loc_fac + C_small + 64)
        (by omega : 2 * Cmv + 1 ≤ 2 * (Cv + Cmv + 16))).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < k + 2))
      dsimp only [B]
      linarith
    have := Nat.mul_le_mul_right (2 * Cmv + 1) hq_Q
    have := Nat.mul_le_mul_right Q h2
    linarith
  have hJtot := ppst_table_len_bound (m := 256) (Cv := Cv) (Cmv := Cmv) (by decide) hQ1 hJ_b
  have hcore : u1Len ≤ ppstCWit k Cv Cmv C_loc_fac C_small * Q := by
    have hCwB : ppstCWit k Cv Cmv C_loc_fac C_small * Q = 4096 * (B * Q) := by
      dsimp only [ppstCWit, B]
      ring
    have hQ_BQ : Q ≤ B * Q := Nat.le_mul_of_pos_left Q hB1
    dsimp only [B] at hCwB hb_Q hσ_Q hQ_BQ
    linarith
  exact ⟨hcore, ppst_wit_len_le_K hT_div_le hcore⟩

private lemma ppst_runtime_bound {Ccore C_loc_fac C_small cM' C_wit : ℕ}
    {n t_div T_div lenU1 lenU3 lenW2 lenW4 lenU lenIn scan loc tcore : ℕ}
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hu1 : lenU1 ≤ C_wit * (T_div + 1)) (hu3 : lenU3 ≤ C_wit * (T_div + 1))
    (hscan : scan ≤ 8 * T_div + C_small) (hloc : loc ≤ C_loc_fac * (T_div + 1) + C_small)
    (hlenU : lenU ≤ 32 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1))
    (hlenIn : lenIn ≤ 4 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1))
    (hcore : tcore ≤ Ccore * (lenU + scan + loc)) :
    lenIn + tcore ≤ ppstK Ccore C_wit C_loc_fac C_small cM' *
      (n + (n + t_div) + lenW2 + lenW4 + 1) := by
  set Z := n + (n + t_div) + lenW2 + lenW4 + 1
  set M := (3 * cM' + 4) * Z
  set B := (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * M
  have hZM : Z ≤ M := Nat.le_mul_of_pos_left Z (by omega)
  have hQM : T_div + 1 ≤ M := by
    dsimp only [M, Z]
    nlinarith only [hT_div_le]
  have h1M : 1 ≤ M := (by omega : 1 ≤ Z).trans hZM
  have hall : n + lenU1 + lenU3 + lenW2 + lenW4 + 1 ≤ (2 * C_wit + 1) * M := by
    have : lenU1 + lenU3 ≤ 2 * C_wit * M := by linarith [Nat.mul_le_mul_left C_wit hQM]
    dsimp only [Z] at hZM
    linarith
  have hlenIn_B : lenIn ≤ B := by
    dsimp only [B]
    have := Nat.mul_le_mul_right M
      (by omega : 4 * (2 * C_wit + 1) ≤ 64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256)
    linarith
  have hsum_B : lenU + scan + loc ≤ B := by
    have hU : lenU ≤ (64 * C_wit + 32) * M := by linarith
    have hSc : scan ≤ (8 + C_small) * M := by
      linarith [Nat.le_mul_of_pos_right C_small h1M]
    have hLc : loc ≤ (C_loc_fac + C_small) * M := by
      linarith [Nat.mul_le_mul_left C_loc_fac hQM, Nat.le_mul_of_pos_right C_small h1M]
    dsimp only [B]
    have := Nat.mul_le_mul_right M
      (by omega : (64 * C_wit + 32) + (8 + C_small) + (C_loc_fac + C_small) ≤
        64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256)
    linarith
  have hcore_B : tcore ≤ Ccore * B := hcore.trans (Nat.mul_le_mul_left Ccore hsum_B)
  have hK : (Ccore + 16) * B ≤ ppstK Ccore C_wit C_loc_fac C_small cM' * Z := by
    have hmul : (Ccore + 16) * B =
        (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * (3 * cM' + 4) * Z := by
      dsimp only [B, M]
      ring
    rw [hmul]
    exact Nat.mul_le_mul_right Z (Nat.le_add_right _ 256)
  have htot := (Nat.mul_le_mul_right B (by omega : Ccore + 1 ≤ Ccore + 16)).trans hK
  rw [Nat.add_mul, Nat.one_mul] at htot
  linarith

private lemma t_div_logStar_mul_le {cM' tn : ℕ} (hcM' : 1 ≤ cM') :
    let T := cM' * (tn + 1)
    T / (Nat.logStar T + 1) ≤ cM' * (tn / (Nat.logStar tn + 1)) + 2 * cM' := by
  intro T
  have htn_le : tn ≤ T := (Nat.le_succ tn).trans (Nat.le_mul_of_pos_left (tn + 1) hcM')
  have h1 := Nat.div_le_div_left (a := T)
    (Nat.add_le_add_right (Nat.logStar_mono htn_le) 1) (Nat.succ_pos _)
  have hlt : tn < (Nat.logStar tn + 1) * (tn / (Nat.logStar tn + 1) + 1) :=
    Nat.lt_mul_div_succ tn (Nat.succ_pos _)
  have ht1 : tn + 1 ≤ (Nat.logStar tn + 1) * (tn / (Nat.logStar tn + 1) + 2) := by linarith
  have h2 : T ≤ (Nat.logStar tn + 1) * (cM' * (tn / (Nat.logStar tn + 1)) + 2 * cM') := by
    have hT_eq : T = cM' * (tn + 1) := rfl
    have := Nat.mul_le_mul_left cM' ht1
    linarith
  exact h1.trans (Nat.div_le_of_le_mul h2)

/-! ### Part 2: Schedule round-trip, finset-table lookup, and honest witnesses -/

private lemma length_encEpochView_le {k : ℕ} {State : Type} [Finite State]
    (b : ℕ) (v : EpochView k State)
    (hoff : ∀ head, v.ctrl.offsets head ≤ b) (hwin : ∀ h, (v.win h).length ≤ 3 * b) :
    (encEpochView v).length ≤ (4 * Nat.card (Option State) + 40 * (k + 1) + 20) * (b + 1) := by
  have hst := length_encFinite_lt v.ctrl.state
  have htr := length_encFinite_lt v.ctrl.track
  have hcard_tr : Nat.card OutputSummary = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have hoff_len : (encPi encUnary v.ctrl.offsets).length ≤ (k + 1) * (2 * b + 1) := by
    simpa only [Fintype.card_option, Fintype.card_fin] using
      length_encPi_le encUnary v.ctrl.offsets (bound := b) fun head => by
        simpa only [encUnary_apply, List.length_replicate] using hoff head
  have hctrl_len : (encControlData v.ctrl).length ≤
      2 * Nat.card (Option State) + 2 * ((k + 1) * (2 * b + 1)) + 8 := by
    enc_len [encControlData_apply]
  have hwin_len : (encPi (encList (encOption encBool)) v.win).length ≤ k * (30 * b + 1) := by
    simpa only [Fintype.card_fin, show 2 * (15 * b) + 1 = 30 * b + 1 by omega] using
      length_encPi_le (encList (encOption encBool)) v.win (bound := 15 * b) fun h => by
        have := length_encList_le (encOption encBool) (v.win h) (b := 2) fun o _ => by
          cases o <;> simp
        have := hwin h
        omega
  have htot : (encEpochView v).length =
      2 * (encControlData v.ctrl).length + 1 + (encPi (encList (encOption encBool)) v.win).length :=
    by simp only [encEpochView_apply, encEpochViewFields, length_encProd]
  linarith [Nat.zero_le (Nat.card (Option State) * b)]

private lemma scan_encSchedule_eq {k q : ℕ} (σ : Schedule k q) (u : Fin q) :
    let σFrames := (List.ofFn σ).map (encFinite (MoveVec k))
    (scanPosAt k u.val σFrames).savedPos = scheduleBlock σ u.val ∧
    (scanPosAt k u.val σFrames).savedMove = σ u ∧
    ∀ h d, scanPrevAt k u.val (fun h' => scheduleBlock σ u.val (some h')) σFrames (h, d) =
      (prevSlot σ u h d).map fun p => (p.1.val, p.2) := by
  intro σFrames
  have hgen (m : ℕ) (hm : σFrames.length = m) (σ' : Schedule k m) (u' : Fin m)
      (hσ' : ∀ i : Fin σFrames.length, scheduleOfFrames k σFrames i = σ' (i.cast hm)) :
      (scanPosAt k u'.val σFrames).savedPos = scheduleBlock σ' u'.val ∧
      (scanPosAt k u'.val σFrames).savedMove = σ' u' ∧
      ∀ h d, scanPrevAt k u'.val (fun h' => scheduleBlock σ' u'.val (some h')) σFrames (h, d) =
        (prevSlot σ' u' h d).map fun p => (p.1.val, p.2) := by
    subst hm
    have hseq : scheduleOfFrames k σFrames = σ' := funext hσ'
    obtain ⟨hJu, hδu⟩ := (scanPosAt_spec k σFrames u'.val).2 u'.isLt
    exact ⟨hseq ▸ hJu, hseq ▸ hδu, fun h d => by
      simpa only [hseq] using scanPrevAt_eq_prevSlot k σFrames u' h d⟩
  exact hgen q (by simp [σFrames]) σ u fun i => by
    simp only [scheduleOfFrames, σFrames, List.getElem_map, List.getElem_ofFn, decodeMoveVec_enc]
    rfl

private lemma finset_findPos_eq {q : ℕ} (S : Finset (Fin q)) {w : Fin q} {p : ℕ}
    (hp : findPosByVal w.val ((S.toList.map Fin.val).map encNat) = some p) :
    ∃ hplt : p < S.toList.length, S.toList[p] = w := by
  obtain ⟨hplt, hval, -⟩ := findPosByVal_eq_some_iff.mp hp
  simp only [List.length_map, List.getElem_map] at hplt hval
  rw [show ofBits (encNat (S.toList[p]).val) = (S.toList[p]).val from
    Decoder.nat.decode_enc _] at hval
  exact ⟨hplt, Fin.ext hval⟩

private lemma lookupInTable_finset_mem {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {w : Fin q} (hw : w ∈ S) :
    lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) = some (encEpochView (f w)) := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hw)
  have hj' : j < ((S.toList.map Fin.val).map encNat).length := by
    simpa only [List.length_map] using hj
  obtain ⟨p, hp⟩ := findPosByVal_eq_some_of_mem ⟨⟨j, hj'⟩, by
    simp only [List.getElem_map, hjeq]
    exact Decoder.nat.decode_enc w.val⟩
  obtain ⟨hplt, heq⟩ := finset_findPos_eq S hp
  rw [lookupInTable, hp, Option.map_some,
    fetchAt_eq_getElem (by simpa only [List.length_map] using hplt),
    List.getElem_map, List.getElem_map, heq]

private lemma lookupInTable_finset_notMem {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {w : Fin q} (hw : w ∉ S) :
    lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) = none := by
  cases hJ : lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) with
  | none => rfl
  | some _ =>
    obtain ⟨p, hp, -⟩ := lookupInTable_eq_some_iff.mp hJ
    obtain ⟨hplt, heq⟩ := finset_findPos_eq S hp
    exact absurd (Finset.mem_toList.mp (heq ▸ List.getElem_mem hplt)) hw

private lemma fetchAt_finset_idx_view {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {idx : ℕ} (hi : idx < S.toList.length) :
    ofBits (fetchAt ((S.toList.map Fin.val).map encNat) idx) = S.toList[idx].val ∧
    fetchAt ((S.toList.map f).map encEpochView) idx = encEpochView (f S.toList[idx]) :=
  ⟨by
      rw [fetchAt_eq_getElem (by simpa only [List.length_map] using hi),
        List.getElem_map, List.getElem_map]
      exact Decoder.nat.decode_enc _,
    by
      rw [fetchAt_eq_getElem (by simpa only [List.length_map] using hi),
        List.getElem_map, List.getElem_map]⟩

private lemma length_encList_finset_le {α β : Type} (enc : β ↪ List Bool) (S : Finset α)
    (g : α → β) {B : ℕ} (hg : ∀ a ∈ S, (enc (g a)).length ≤ B) :
    (encList enc (S.toList.map g)).length ≤ #S * (2 * B + 1) := by
  simpa only [List.length_map, Finset.length_toList] using
    length_encList_le enc (S.toList.map g) (b := B) fun _ h => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact hg a (Finset.mem_toList.mp ha)

private noncomputable def honestU1 {k q : ℕ} {State : Type} [Finite State]
    (b : ℕ) (σ : Schedule k q) (J : Finset (Fin q)) (f : Fin q → EpochView k State) : List Bool :=
  encProd encNat (encProd encBits (encProd encBits encBits))
    (b, encList (encFinite (MoveVec k)) (List.ofFn σ), encList encNat (J.toList.map Fin.val),
      encList encEpochView (J.toList.map f))

private noncomputable def honestU3 {k q : ℕ} {State : Type} [Finite State]
    (ASet : Finset (Fin q)) (f : Fin q → EpochView k State) : List Bool :=
  encProd encBits encBits
    (encList encNat (ASet.toList.map Fin.val), encList encEpochView (ASet.toList.map f))

private lemma unpackPPST_honest {k q : ℕ} {State : Type} [Finite State]
    (x : List Bool) (b : ℕ) (σ : Schedule k q) (J ASet : Finset (Fin q))
    (f : Fin q → EpochView k State) (w₂ w₄ : List Bool) :
    unpackPPST (x, ⟨honestU1 b σ J f, w₂, honestU3 ASet f, w₄⟩) =
      ⟨x, b, (List.ofFn σ).map (encFinite (MoveVec k)), (J.toList.map Fin.val).map encNat,
        (J.toList.map f).map encEpochView, (ASet.toList.map Fin.val).map encNat,
        (ASet.toList.map f).map encEpochView, ofBits w₂, ofBits w₄⟩ := by
  simp only [unpackPPST, honestU1, honestU3, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, frames_encList,
    show ofBits (encNat b) = b from Decoder.nat.decode_enc b]

private lemma ppst_complete_honest_and_len {k b q Cv : ℕ} {State : Type} [Finite State]
    (x : List Bool) (σ : Schedule k q) (J ASet : Finset (Fin q))
    (f : Fin q → EpochView k State)
    (hview_len : ∀ i : Fin q, (encEpochView (f i)).length ≤ Cv * (b + 1))
    (w₂ w₄ : List Bool) :
    let U := unpackPPST (x, ⟨honestU1 b σ J f, w₂, honestU3 ASet f, w₄⟩)
    U.Honest k Cv ∧
    (encPPSTUnpacked U).length ≤
      32 * (x.length + (honestU1 b σ J f).length + (honestU3 ASet f).length +
        w₂.length + w₄.length + 1) := by
  intro U
  have hunpack := unpackPPST_honest x b σ J ASet f w₂ w₄
  have hσ_len : ((List.ofFn σ).map (encFinite (MoveVec k))).length = q := by simp
  have hcard_le (S : Finset (Fin q)) : ((S.toList.map Fin.val).map encNat).length ≤ q := by
    rw [List.length_map, List.length_map, Finset.length_toList]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin q)
  have hmap_all {α β : Type} {S : Finset (Fin q)} {g : Fin q → α} {h : α → β} {P : β → Prop}
      (hp : ∀ i : Fin q, P (h (g i))) : ∀ w ∈ (S.toList.map g).map h, P w := fun w hw => by
    rcases List.mem_map.mp hw with ⟨_, hm, rfl⟩
    rcases List.mem_map.mp hm with ⟨i, -, rfl⟩
    exact hp i
  have hidx_max (S : Finset (Fin q)) : listMax List.length ((S.toList.map Fin.val).map encNat) ≤
      q.size :=
    listMax_le (hmap_all fun i => by
      rw [length_encNat_eq_size]
      exact Nat.size_le_size i.isLt.le)
  have hidx_lt (S : Finset (Fin q)) :
      ∀ w ∈ (S.toList.map Fin.val).map encNat, ofBits w < q :=
    hmap_all fun i => by
      rw [show ofBits (encNat i.val) = i.val from Decoder.nat.decode_enc i.val]
      exact i.isLt
  refine ⟨?_, ?_⟩
  · dsimp only [U]
    rw [hunpack]
    exact ⟨hσ_len.symm ▸ hcard_le J, hσ_len.symm ▸ hcard_le ASet,
      hσ_len.symm ▸ hidx_max J, hσ_len.symm ▸ hidx_max ASet,
      listMax_le fun w hw => by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hw
        exact (length_encFinite_lt m).le,
      hmap_all hview_len, hmap_all hview_len,
      hσ_len.symm ▸ hidx_lt J, hσ_len.symm ▸ hidx_lt ASet⟩
  · dsimp only [U]
    rw [hunpack]
    have hw₂_sz := length_encNat_ofBits_le w₂
    have hw₄_sz := length_encNat_ofBits_le w₄
    enc_len [encPPSTUnpacked_apply, honestU1, honestU3, ← encList_eq_encList_bits_map]

private lemma ppstVerifier_complete_eval {k b q T : ℕ} {State : Type}
    [Finite State] [DecidableEq State] (M : MultiTapeTM k Bool State) (x : List Bool)
    (hb_pos : 1 ≤ b) (hq_pos : 1 ≤ q) (hT_le_qb : T ≤ q * b)
    (hM_x : M.ComputesInTimeAndSpace x (encBool true) T T)
    (J : Finset (Fin q)) (hlast_mem : ⟨q - 1, by omega⟩ ∈ J) (w₂ w₄ : List Bool) :
    let σ := trueSched M b q x
    let G := scheduleMultiPushdownGraph σ
    let v_fin : Fin q :=
      if h : ofBits w₂ < J.toList.length then J.toList[ofBits w₂] else ⟨q - 1, by omega⟩
    let ASet : Finset (Fin q) := ancestorsAvoiding G J v_fin
    let f := trueView M b q x σ
    ppstVerifier M (x, ⟨honestU1 b σ J f, w₂, honestU3 ASet f, w₄⟩) = true := by
  intro σ G v_fin ASet f
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  have hlookup_prov (w : Fin q) (hw : w ∈ J ∨ w ∈ ASet) :
      lookupProvider w.val ((J.toList.map Fin.val).map encNat) ((J.toList.map f).map encEpochView)
        ((ASet.toList.map Fin.val).map encNat) ((ASet.toList.map f).map encEpochView) =
      some (encEpochView (f w)) := by
    unfold lookupProvider
    by_cases hwJ : w ∈ J
    · rw [lookupInTable_finset_mem J f hwJ]
    · rw [lookupInTable_finset_notMem J f hwJ,
        lookupInTable_finset_mem ASet f (hw.resolve_left hwJ)]
  rw [ppstVerifier, unpackPPST_honest]
  dsimp only [ppstCore, ppstChallenge, ppstStep4, ppstStep5, ppstLocalBundle, ppstCtrlOpt]
  have hσ_len : ((List.ofFn σ).map (encFinite (MoveVec k))).length = q := by simp
  have hacc_last : checkAcceptRaw k State (encEpochView (f ⟨q - 1, by omega⟩)) = true := by
    rw [checkAcceptRaw, decide_eq_true_eq, (decoderEpochView k State).decode_enc]
    simp only [f, trueView, controlData, Cfg.blockControl, show q - 1 + 1 = q by omega]
    have hrun : trueRun M b q x q = M.runFrom (Cfg.init M.q₀ x) (q * b) :=
      BlockComputation.boundary_ofDeterministic (input := x) (b := b) (q := q) M le_rfl
    rw [OutputSummary.ofList_eq_accept_iff, hrun]
    exact (hM_x.runFrom_of_le hT_le_qb).2
  rw [hσ_len, ite_eq_right (Nat.ne_of_gt hb_pos), ite_eq_right (Nat.ne_of_gt hq_pos),
    lookupInTable_finset_mem J f hlast_mem]
  simp only [Option.elim_some, hacc_last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hiJ : ofBits w₂ < ((J.toList.map Fin.val).map encNat).length
  · have hiJ_lt : ofBits w₂ < J.toList.length := by simpa only [List.length_map] using hiJ
    obtain ⟨hv_eq, hvJ_eq⟩ := fetchAt_finset_idx_view J f hiJ_lt
    have hv_fin : J.toList[ofBits w₂] = v_fin := by simp only [v_fin, dite_eq_left hiJ_lt]
    rw [hv_fin] at hv_eq hvJ_eq
    simp only [hiJ, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv_eq, hvJ_eq,
      v_fin.isLt, lookupInTable_finset_mem ASet f (self_mem_ancestorsAvoiding G J v_fin),
      Option.elim_some]
    by_cases hiA : ofBits w₄ < ((ASet.toList.map Fin.val).map encNat).length
    · have hiA_lt : ofBits w₄ < ASet.toList.length := by simpa only [List.length_map] using hiA
      let u_fin : Fin q := ASet.toList[ofBits w₄]
      have hu_mem : u_fin ∈ ASet := Finset.mem_toList.mp (List.getElem_mem hiA_lt)
      obtain ⟨hu_eq, huRaw_eq⟩ := fetchAt_finset_idx_view ASet f hiA_lt
      have hle_uv : (ASet.toList[ofBits w₄]).val ≤ v_fin.val :=
        le_of_mem_ancestorsAvoiding G J hu_mem
      simp only [hiA, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu_eq, huRaw_eq,
        hle_uv]
      obtain ⟨hJu_eq, hδu_eq, hprev_eq⟩ := scan_encSchedule_eq σ u_fin
      rw [hJu_eq, hδu_eq]
      refine checkLocalEpoch_complete M hb_pos x u_fin _ _ _ hprev_eq ?_
        (fun h d u' d' hpv => by
          rw [hprev_eq h d, hpv, Option.map_some]
          exact hlookup_prov u' (mem_or_mem_ancestorsAvoiding_of_adj G J hu_mem
            (scheduleMultiPushdownGraph_adj_of_prevSlot σ hpv)))
        (fun h d hpv => by rw [hprev_eq h d, hpv, Option.map_none])
      split_ifs with hu0
      · rfl
      · exact hlookup_prov ⟨u_fin.val - 1, by omega⟩
          (mem_or_mem_ancestorsAvoiding_of_adj G J hu_mem
            (scheduleMultiPushdownGraph_adj_of_succ σ (by
              change u_fin.val - 1 + 1 = u_fin.val
              omega)))
    · simp only [hiA, decide_false, Bool.not_false, ↓reduceIte]
  · simp only [hiJ, decide_false, Bool.not_false, ↓reduceIte]

private lemma ppst_u3_core_bound {k Cv Cmv C_loc_fac C_small T_div b q cardA lenAI lenAV u3Len : ℕ}
    (hA_b : cardA * (b + q.size + 1) ≤ 512 * (k + 2) * C_loc_fac * (T_div + 1) + C_small)
    (hlenAI : lenAI ≤ cardA * (2 * q.size + 1))
    (hlenAV : lenAV ≤ cardA * (2 * (Cv * (b + 1)) + 1))
    (hu3_eq : u3Len = 2 * lenAI + 1 + lenAV) :
    u3Len ≤ ppstCWit k Cv Cmv C_loc_fac C_small * (T_div + 1) := by
  have hAtot := ppst_table_len_bound (m := 512) (Cv := Cv) (Cmv := Cmv)
    (by decide) (Nat.succ_pos T_div) hA_b
  have hB1 : 1 ≤ ((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) * (T_div + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (Nat.succ_pos _)
  have hCw : ppstCWit k Cv Cmv C_loc_fac C_small * (T_div + 1) =
      4096 * (((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) * (T_div + 1)) := by
    dsimp only [ppstCWit]
    ring
  linarith

private lemma honest_witness_lens {k dScan dLoc C_loc_fac C_small Ccore cM' n t_div T : ℕ}
    {State : Type} [Finite State] (M : MultiTapeTM k Bool State) (x : List Bool)
    (ch : PPSTChoice M dScan dLoc C_loc_fac C_small x T) (hdLoc : 1 ≤ dLoc)
    (hT_div_le : T / (Nat.logStar T + 1) ≤ cM' * t_div + 2 * cM') :
    let Cv := 4 * Nat.card (Option State) + 40 * (k + 1) + 20
    let Cmv := Nat.card (MoveVec k) + 8
    let C_wit := ppstCWit k Cv Cmv C_loc_fac C_small
    let K := ppstK Ccore C_wit C_loc_fac C_small cM'
    let σ := trueSched M ch.b ch.q x
    let f := trueView M ch.b ch.q x σ
    (∀ i : Fin ch.q, (encEpochView (f i)).length ≤ Cv * (ch.b + 1)) ∧
    (honestU1 ch.b σ ch.J f).length ≤ C_wit * (T / (Nat.logStar T + 1) + 1) ∧
    (honestU1 ch.b σ ch.J f).length ≤ K * (n + t_div) + K ∧
    ∀ v_fin : Fin ch.q,
      let ASet := ancestorsAvoiding (scheduleMultiPushdownGraph σ) ch.J v_fin
      (honestU3 ASet f).length ≤ C_wit * (T / (Nat.logStar T + 1) + 1) ∧
      (honestU3 ASet f).length ≤ K * (n + t_div) + K := by
  have : NeZero ch.b := ⟨Nat.ne_of_gt ch.hb_pos⟩
  let Cv := 4 * Nat.card (Option State) + 40 * (k + 1) + 20
  let Cmv := Nat.card (MoveVec k) + 8
  let σ := trueSched M ch.b ch.q x
  let f := trueView M ch.b ch.q x σ
  have hview_len (i : Fin ch.q) : (encEpochView (f i)).length ≤ Cv * (ch.b + 1) :=
    length_encEpochView_le ch.b (f i) (fun _ => (ZMod.val_lt _).le)
      (fun h => by simp [f, trueView, windowCells])
  have hidx_enc (S : Finset (Fin ch.q)) :=
    length_encList_finset_le encNat S Fin.val (B := ch.q.size) fun i _ => by
      rw [length_encNat_eq_size]
      exact Nat.size_le_size i.isLt.le
  have hview_enc (S : Finset (Fin ch.q)) :=
    length_encList_finset_le encEpochView S f (B := Cv * (ch.b + 1)) fun i _ => hview_len i
  have hσ_enc : (encList (encFinite (MoveVec k)) (List.ofFn σ)).length ≤ ch.q * (2 * Cmv + 1) := by
    simpa only [List.length_ofFn] using
      length_encList_le (encFinite (MoveVec k)) (List.ofFn σ) (b := Cmv) fun m _ =>
        (length_encFinite_lt m).le.trans (Nat.le_add_right _ _)
  obtain ⟨hu₁_core, hu₁_n⟩ := ppst_u1_len_bound (u1Len := (honestU1 ch.b σ ch.J f).length) hdLoc
    hT_div_le ch.hq_b ch.hloc_b ch.hJ_b (length_encNat_le_self ch.b) hσ_enc
    (hidx_enc ch.J) (hview_enc ch.J) (by simp only [honestU1, length_encProd, encBits_apply])
  refine ⟨hview_len, hu₁_core, hu₁_n, fun v_fin => ?_⟩
  let ASet := ancestorsAvoiding (scheduleMultiPushdownGraph σ) ch.J v_fin
  have hu₃_core := ppst_u3_core_bound (u3Len := (honestU3 ASet f).length) (Cv := Cv) (Cmv := Cmv)
    (ch.hanc_b v_fin) (hidx_enc ASet) (hview_enc ASet)
    (by simp only [honestU3, length_encProd, encBits_apply])
  exact ⟨hu₃_core, ppst_wit_len_le_K hT_div_le hu₃_core⟩

/-- Completeness of `ppstVerifier M` given an honest-witness runtime certificate `hCore_honest`
for `ppstCore M`: produces a uniform clock constant `K` such that every accepting input `x ∈ A`
admits honest `(u₁, u₃)` witnesses meeting the `mem_SigmaFourTIME_of_honest_time_le` obligations. -/
theorem ppstVerifier_complete_of_core {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    {A : Set (List Bool)} {t : ℕ → ℕ} (M : MultiTapeTM k Bool State) {cM : ℕ}
    (hM : ∀ x, M.ComputesInTimeAndSpace x (encBool (indicator A x))
      (cM * (t x.length + 1)) (cM * (t x.length + 1)))
    {Tcore : PPSTUnpacked → ℕ} {Ccore dScan dLoc0 : ℕ}
    (hCore_honest : ∀ U : PPSTUnpacked,
      U.Honest k (4 * Nat.card (Option State) + 40 * (k + 1) + 20) →
      Tcore U ≤ Ccore * ppstBudget dScan dLoc0 U) :
    ∃ K : ℕ, ∀ x ∈ A, ∃ u₁ : List Bool,
      u₁.length ≤ K * ((encBits x).length + t (encBits x).length /
          (Nat.logStar (t (encBits x).length) + 1)) + K ∧
      ∀ w₂ : List Bool, ∃ u₃ : List Bool,
        u₃.length ≤ K * ((encBits x).length + t (encBits x).length /
            (Nat.logStar (t (encBits x).length) + 1)) + K ∧
        (∀ w₄ : List Bool, ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) ∧
        ∀ w₄ : List Bool,
          (encProd encBits encSigmaFourWitness (x, ⟨u₁, w₂, u₃, w₄⟩)).length +
              Tcore (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)) ≤
            K * ((encBits x).length + ((encBits x).length + t (encBits x).length /
                (Nat.logStar (t (encBits x).length) + 1)) + w₂.length + w₄.length + 1) := by
  let Cv := 4 * Nat.card (Option State) + 40 * (k + 1) + 20
  let Cmv := Nat.card (MoveVec k) + 8
  let dLoc := max dLoc0 1
  let cM' := max cM 1
  have hCore_honest' (U : PPSTUnpacked) (hU : U.Honest k Cv) :
      Tcore U ≤ Ccore * ppstBudget dScan dLoc U :=
    (hCore_honest U hU).trans (Nat.mul_le_mul_left Ccore (Nat.add_le_add_left
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dLoc0 1)) _))
  obtain ⟨C_loc_fac, C_small, -, hchoose_all⟩ :=
    choose_ppst_params M dScan dLoc (le_max_right dLoc0 1)
  let K := ppstK Ccore (ppstCWit k Cv Cmv C_loc_fac C_small) C_loc_fac C_small cM'
  refine ⟨K, fun x hxA => ?_⟩
  set n := x.length
  set T := cM' * (t n + 1)
  have hM_x : M.ComputesInTimeAndSpace x (encBool true) T T := by
    have h := hM x
    rw [show indicator A x = true by simp [indicator, hxA]] at h
    exact ⟨h.1, h.2.1.mono (Nat.mul_le_mul_right _ (le_max_left cM 1)),
      h.2.2.mono (Nat.mul_le_mul_right _ (le_max_left cM 1))⟩
  obtain ⟨ch⟩ := hchoose_all x T (Nat.mul_pos (le_max_right cM 1) (Nat.succ_pos _))
  let σ := trueSched M ch.b ch.q x
  let f := trueView M ch.b ch.q x σ
  have hT_div_le := t_div_logStar_mul_le (tn := t n) (le_max_right cM 1)
  obtain ⟨hview_len, hu₁_core, hu₁_n, hu₃_all⟩ :=
    honest_witness_lens (Ccore := Ccore) (n := n) M x ch (le_max_right dLoc0 1) hT_div_le
  let u₁ := honestU1 ch.b σ ch.J f
  refine ⟨u₁, by simpa only [encBits_apply] using hu₁_n, fun w₂ => ?_⟩
  let v_fin : Fin ch.q :=
    if h : ofBits w₂ < ch.J.toList.length then ch.J.toList[ofBits w₂]
    else ⟨ch.q - 1, Nat.sub_lt ch.hq_pos Nat.one_pos⟩
  let ASet : Finset (Fin ch.q) := ancestorsAvoiding (scheduleMultiPushdownGraph σ) ch.J v_fin
  let u₃ := honestU3 ASet f
  obtain ⟨hu₃_core, hu₃_n⟩ := hu₃_all v_fin
  refine ⟨u₃, by simpa only [encBits_apply] using hu₃_n,
    fun w₄ => ppstVerifier_complete_eval M x ch.hb_pos ch.hq_pos ch.hT_le_qb hM_x ch.J
      ch.hlast_mem w₂ w₄,
    fun w₄ => ?_⟩
  obtain ⟨hHonest, hlen_U⟩ := ppst_complete_honest_and_len x σ ch.J ASet f hview_len w₂ w₄
  have hcore := hCore_honest' (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)) hHonest
  have hunp := unpackPPST_honest x ch.b σ ch.J ASet f w₂ w₄
  unfold ppstBudget at hcore
  have hσ_eq : (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)).σFrames.length = ch.q := by
    rw [hunp]
    simp
  rw [hσ_eq, show (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)).b = ch.b by rw [hunp]] at hcore
  have hlen_in : (encProd encBits encSigmaFourWitness (x, ⟨u₁, w₂, u₃, w₄⟩)).length ≤
      4 * (n + u₁.length + u₃.length + w₂.length + w₄.length + 1) := by
    enc_len [length_encSigmaFourWitness]
  simpa only [encBits_apply] using ppst_runtime_bound hT_div_le hu₁_core hu₃_core
    ch.hscan_b ch.hloc_b hlen_U hlen_in hcore

end Cslib.Complexity.PPST
