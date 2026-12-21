/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flag.Window
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Foundations.Data.Finset.DisjointCard
import CslibFrontier.Tactic.LinarithCast

/-!
# Contracting length functions on unitriangular groups

Section F.1 of [AnthropicVPVNP2026]. A length function `l` on a group contracts (`Flag.Contr l μ s`)
if along every homomorphism from `Mat_μ(F₂)` the mean of `l²` over rank `μ` is at most `s²` times
the mean over rank `1`. In the contracting case the displacement lengths of the translation
action on maps into a price space contract (`Poincare.contr_len_transAct`, the remark of
Section F.1). Contraction extends to all ranks with the growth `Flag.grow` (Lemma F.1); elements
of rank one in the upper right block have length at most `18 ∑_j |x_j|` (Lemma F.2); and by
induction along the powers of two, every contracting length on `U_n` has root mean square at most
`Poincare.kappa μ s n ∑_j |x_j|` (Lemma F.3, `Poincare.bd_kappa`), where `κ_n² n = o(n²)`; the
consequence used later is `Poincare.exists_kappa_le`.

## Main definitions

* `Poincare.kappa`: the constant `ϑ_n` of Lemma F.3.

## Main results

* `Poincare.contr_len_transAct`: the remark of Section F.1.
* `Poincare.bd_kappa`: Lemma F.3.
* `Poincare.exists_kappa_le`: a window size `u` with `4 C(3u) ≤ (u − 1)²/32²`, where
  `C(n) = κ_n² n`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Section F.1, Lemmas F.1–F.3, pp. 38–39; modules `Paper.Lengths` and `Paper.Groups`
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Poincare

open Finset Filter Matrix Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.Flag
open Cslib.Circuits.Arithmetic.Separation.TwoCases
open Cslib.SLTower (U x lo hi)
open Cslib.ForMathlib.Finset (exists_disjoint_card_eq)

/-! ### Lengths from maps into price spaces -/

/-- **Remark in Section F.1** (p. 38): if `D(μ) ≤ s D(1)` for all prices on `Mat_μ(F₂)` and the
metric of `Y` is a price, then for every map `z` from a finite group `G` to `Y` the length
`g ↦ |z, g z|` of the translation action contracts. -/
theorem contr_len_transAct {K : Type} [Field K] {μ : ℕ} {s : ℝ}
    (hcase : ∀ w : Mt μ → Mt μ → ℝ, IsPrice K w → distAtRank w μ ≤ s * distAtRank w 1)
    {G Y : Type} [Group G] [Fintype G] [MetricSpace Y] (hY : IsPrice K fun a b : Y => dist a b)
    (z : PiLp 2 fun _ : G => Y) : Contr ((transAct G Y).len z) μ s := by
  intro τ hτ i
  set f := fun M => (transAct G Y).len z (τ M)
  set w : G → Mt μ → Mt μ → ℝ := fun k a b => dist (z (τ a * k)) (z (τ b * k))
  have key (r : ℕ) : rankMean f r = ∑ k, meanSq (w k) r := by
    have e (a W) : ∑ k, w k a (a + W) ^ 2 = f W ^ 2 := by
      simpa only [w, f, IsoAct.len_apply, transAct_dist] using
        Fintype.sum_equiv (Equiv.mulLeft (τ a)) _ _ fun k => by
          rw [Equiv.coe_mulLeft, add_comm, hτ, mul_assoc, dist_comm]
    simp only [meanSq, rankMean, ← sum_div]
    rw [sum_comm, sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun W _ => e a W)]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [div_right_comm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rw [DM_dg_eq, DM_dg_eq, card_univ, Fintype.card_fin, card_singleton, key, key, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← distAtRank_sq, ← distAtRank_sq, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hcase _ (hY.comp fun a => z (τ a * k))) 2

/-! ### Lemma F.1: growth with the rank -/

/-- The arithmetic of Lemma F.1: writing `r` in base `μ`. -/
private theorem le_grow {D : ℕ → ℝ} {μ k : ℕ} {s : ℝ} (hμ : 2 ≤ μ) (hs : 1 ≤ s) (h0 : D 0 = 0)
    (h1 : 0 ≤ D 1) (hadd : ∀ i j, i + j ≤ k → D (i + j) ≤ D i + D j)
    (hmul : ∀ i, μ * i ≤ k → D (μ * i) ≤ s * D i) {r : ℕ} (hr : r ≤ k) :
    D r ≤ grow μ s r * D 1 := by
  have hlin : ∀ t ≤ k, D t ≤ t * D 1 :=
    Nat.rec (fun _ => by simp [h0]) fun t ih ht => by cast_linarith [hadd t 1 ht, ih (by omega)]
  by_cases hrm : r < μ
  · simp only [grow, Nat.log_of_lt hrm, CharP.cast_eq_zero, zero_add, mul_one, pow_zero]
    exact (hlin r hr).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrm.le) h1)
  · calc D r ≤ D (μ * (r / μ)) + D (r % μ) := by
          have h := hadd (μ * (r / μ)) (r % μ) (by rw [Nat.div_add_mod]; exact hr)
          rwa [Nat.div_add_mod] at h
      _ ≤ s * (grow μ s (r / μ) * D 1) + μ * D 1 * s ^ (Nat.log μ (r / μ) + 1) := add_le_add
          ((hmul _ ((Nat.mul_div_le r μ).trans hr)).trans (mul_le_mul_of_nonneg_left
            (le_grow hμ hs h0 h1 hadd hmul ((Nat.div_le_self r μ).trans hr)) (by linarith)))
          ((hlin _ ((Nat.mod_le r μ).trans hr)).trans ((mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.mod_lt r (by omega)).le) h1).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))))
      _ = _ := by
        rw [grow, grow, Nat.log_of_one_lt_of_le (b := μ) (n := r) (by omega) (by omega)]
        push_cast
        ring
termination_by r
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- **Lemma F.1** (p. 38): `D(r) ≤ μ (j + 1) s^j D(1)` for `j = ⌊log_μ r⌋`. -/
private theorem sqrt_rankMean_le {G : Type*} [Group G] (l : Len G) {μ : ℕ} {s : ℝ} (hμ : 2 ≤ μ)
    (hs : 1 ≤ s) (hl : Contr l μ s) {k : ℕ} (τ : Mt k → G) (hτ : ∀ M N, τ (M + N) = τ M * τ N)
    {r : ℕ} (hr : r ≤ k) :
    √(rankMean (fun W => l (τ W)) r) ≤ grow μ s r * √(rankMean (fun W => l (τ W)) 1) := by
  have hgood := good_of_contr l hl τ hτ
  have hg : (0 : ℝ) < Fintype.card (GLM (Fin k)) := by exact_mod_cast Fintype.card_pos
  refine le_grow (D := fun r => √(rankMean (fun W => l (τ W)) r)) hμ hs
    (Real.sqrt_eq_zero'.2 (le_of_eq (by simpa [DM_dg_eq, hg.ne'] using hgood.dg_zero)))
    (Real.sqrt_nonneg _) (fun i j hij => ?_) (fun i hi => ?_) hr
  · obtain ⟨S, -, T, -, hST, rfl, rfl⟩ :=
      exists_disjoint_card_eq (s := (univ : Finset (Fin k))) (by simpa using hij)
    have h := DM_dg_le _ hgood.nonneg hgood.add hST
    simp only [DM_dg_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.le,
      card_union_of_disjoint hST, ← mul_add] at h
    exact le_of_mul_le_mul_left h hg
  · have h := hgood.digit i (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hi)) ⟨0, by omega⟩
    rw [DM_dg_eq, DM_dg_eq, card_map, card_map, card_univ, card_product, card_singleton,
      card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul, mul_left_comm,
      mul_le_mul_iff_right₀ (by positivity)] at h
    simpa [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (by linarith : 0 ≤ s)] using
      Real.sqrt_le_sqrt h

/-! ### Lemma F.2: elements of rank one -/

/-- **Lemma F.2** (p. 38): an element `1 + u φᵀ` of `U n` with `u` supported before `k` and `φ`
from `k` on has length at most `18 ∑_j |x_j|`. -/
private theorem len_le_of_vecMulVec {n : ℕ} (l : Len (U n)) (k : ℕ) {u φ : Fin n → F2}
    (hu : ∀ i, u i ≠ 0 → i.val < k) (hφ : ∀ j, φ j ≠ 0 → k ≤ j.val) (A : U n)
    (hA : mat A = 1 + vecMulVec u φ) : l A ≤ 18 * l.S := by
  have f2 : ∀ c : F2, c ≠ 0 → c = 1 := by decide
  by_cases h0 : ¬((∃ i, u i ≠ 0) ∧ ∃ j, φ j ≠ 0)
  · rw [mat_inj (A := A) (B := 1) (Matrix.ext fun i j => by
      rcases not_and_or.1 h0 with h | h <;> push Not at h <;>
        simp [hA, mat_one, vecMulVec_apply, h]), map_one_eq_zero]
    linarith [l.S_nonneg]
  obtain ⟨⟨i0, hi0⟩, j0, hj0⟩ := not_not.1 h0
  obtain ⟨a, ha, hmax⟩ := exists_max_image (univ.filter (u · ≠ 0)) id ⟨i0, by simpa using hi0⟩
  have ha0 : u a ≠ 0 := (mem_filter.1 ha).2
  set j : Fin (n - 1) := ⟨a.val, by have := hu a ha0; have := hφ j0 hj0; omega⟩
  have hu' : ∀ i, lo j < i → u i = 0 := fun i hi =>
    by_contra fun h => absurd (hmax i (by simpa using h)) hi.not_ge
  have hφ' : ∀ i, i < hi j → φ i = 0 := fun i hlt => by_contra fun h =>
    absurd (hφ i h) (by have := hu a ha0; have : i.val < a.val + 1 := Fin.lt_def.1 hlt; omega)
  have key (ψ : Fin n → F2) (h1 : ∀ i, i < hi j → ψ i = 0) (h2 : ψ (hi j) = 1) :
      ∃ B : U n, mat B = 1 + vecMulVec u ψ ∧ l B ≤ 9 * l.S := by
    have hz (i c : Fin n) (hci : c ≤ i) : u i * ψ c = 0 :=
      (eq_or_ne (u i) 0).elim (fun h => by simp [h]) fun h => by
        rw [h1 c (hci.trans_lt ((not_lt.1 (h ∘ hu' i)).trans_lt (Cslib.SLTower.lo_lt_hi j))),
          mul_zero]
    exact ⟨mk (1 + vecMulVec u ψ)
      (fun i c hci => by simp [one_apply_ne hci.ne', vecMulVec_apply, hz i c hci.le])
      (fun i => by simp [vecMulVec_apply, hz i i le_rfl]),
      rfl, lead_le l j u ψ (f2 _ ha0) hu' h2 h1 _ rfl⟩
  by_cases hb : φ (hi j) = 0
  · obtain ⟨B, hB, hlB⟩ := key (Pi.single (hi j) 1) (fun _ hi => Pi.single_eq_of_ne hi.ne _)
      (Pi.single_eq_same _ _)
    obtain ⟨C, hC, hlC⟩ := key (φ + Pi.single (hi j) 1)
      (fun i hi => by simp [hφ' i hi, Pi.single_eq_of_ne hi.ne]) (by simp [hb])
    linarith [(show A = B * C from mat_inj <| by
      rw [mat_mul, hA, hB, hC, add_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec,
        show (Pi.single (hi j) 1 : Fin n → F2) ⬝ᵥ u = 0 by simp [hu' _ (Cslib.SLTower.lo_lt_hi j)],
        zero_smul, vecMulVec_zero, add_zero, add_assoc, ← vecMulVec_add, add_assoc, vadd_self,
        add_zero]).symm ▸ map_mul_le_add l B C]
  · linarith [lead_le l j u φ (f2 _ ha0) hu' (f2 _ hb) hφ' A hA, l.S_nonneg]

/-! ### Lemma F.3: the mean length on `U_n` -/

/-- The constant `ϑ_n` of Lemma F.3: `18 i μ(d + 1)s^d` for `i = ⌈log₂ n⌉` and
`d = ⌊log_μ 2^i⌋`. -/
@[expose] noncomputable def kappa (μ : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  18 * Nat.clog 2 n * grow μ s (2 ^ Nat.clog 2 n)

variable {μ : ℕ} {s : ℝ}

/-- By Lemmas F.1 and F.2, the elements `up M` of the upper right block have mean square length
at most `(18 μ(d + 1)s^d ∑_j |x_j|)²`. -/
private theorem sum_len_up_le {a : ℕ} (l : Len (U (a + a))) (hμ : 2 ≤ μ) (hs : 1 ≤ s)
    (hl : Contr l μ s) :
    ∑ M : Mt a, l (up M) ^ 2 ≤ Fintype.card (Mt a) * (grow μ s a * (18 * l.S)) ^ 2 := by
  have h1 : √(rankMean (fun M => l (up M)) 1) ≤ 18 * l.S := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) l.S_nonneg,
      div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_⟩
    rw [mul_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun W hW => pow_le_pow_left₀ (apply_nonneg l _) ?_ 2
    obtain ⟨p, q, T, rfl⟩ := exists_X W
    obtain ⟨i, rfl⟩ := card_eq_one.1 ((rank_X p q T).symm.trans (mem_filter.1 hW).2)
    rw [X_singleton]
    refine len_le_of_vecMulVec l a (u := wl a a *ᵥ _) (φ := wr a a *ᵥ _) (fun i hi => ?_)
      (fun i hi => ?_) _ (by rw [mat_up, mul_vecMulVec, vecMulVec_mul, vecMul_transpose])
    all_goals
      refine by_contra fun h => hi ?_
      simp only [mulVec, dotProduct, incl_apply, weEmb_apply, we, Fin.ext_iff]
      exact sum_eq_zero fun c _ => by split_ifs <;> simp_all
  have hmap : ∀ M ∈ (univ : Finset (Mt a)), M.rank ∈ range (a + 1) := fun M _ =>
    mem_range.2 (Nat.lt_succ_of_le ((rank_le_card_width M).trans (Fintype.card_fin a).le))
  rw [← sum_fiberwise_of_maps_to hmap, ← card_univ, card_eq_sum_card_fiberwise hmap,
    Nat.cast_sum, sum_mul]
  refine sum_le_sum fun r hr => ?_
  rcases (#{M : Mt a | M.rank = r}).eq_zero_or_pos with h0 | h0
  · simp [card_eq_zero.1 h0]
  · rw [mul_comm, ← div_le_iff₀ (by exact_mod_cast h0)]
    refine (Real.sq_sqrt (rankMean_nonneg (fun M => l (up M)) r)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        ((sqrt_rankMean_le l hμ hs hl _ up_add (Nat.lt_succ_iff.1 (mem_range.1 hr))).trans
          (mul_le_mul (grow_mono μ hs (Nat.lt_succ_iff.1 (mem_range.1 hr))) h1 (Real.sqrt_nonneg _)
            (grow_nonneg μ hs a))) 2)

/-- The induction step of Lemma F.3. -/
private theorem bd_add_self (hμ : 2 ≤ μ) (hs : 1 ≤ s) {a : ℕ} {κ : ℝ} (h : Bd μ s a κ)
    (hκ : 0 ≤ κ) : Bd μ s (a + a) (18 * grow μ s a + κ) := by
  intro l hC
  set A := l.comp (win (hl (a := a) (b := a)))
  set B := l.comp (win (hr (a := a) (b := a)))
  set N : ℝ := (Fintype.card (U a × Mt a × U a) : ℝ)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have hcU : (0 : ℝ) < Fintype.card (U a) := by exact_mod_cast Fintype.card_pos
  have hrms (f : Len (U a)) : ∑ g, f g ^ 2 = Fintype.card (U a) * f.rms ^ 2 := by
    rw [Len.rms_sq, mul_div_cancel₀ _ hcU.ne']
  have key := three_le (fun t => l (blk t)) (fun t => B t.2.2) (fun t => l (up t.2.1))
    (fun t => A t.1) (fun _ => apply_nonneg l _) (fun _ => apply_nonneg l _)
    (fun _ => apply_nonneg A _) fun ⟨A', M, C⟩ =>
      ((map_mul_le_add l (win hr C * up M) (win hl A')).trans
        (add_le_add (map_mul_le_add l (win hr C) (up M)) le_rfl)).trans_eq (add_assoc ..)
  have hsq (S r : ℝ) (hr : 0 ≤ r) (e : S = N * r ^ 2) : √S = √N * r := by
    rw [e, Real.sqrt_mul hN.le, Real.sqrt_sq hr]
  have e0 := hsq (∑ t : U a × Mt a × U a, l (blk t) ^ 2) l.rms (Len.rms_nonneg _) <| by
    rw [blk_bijective.sum_comp (fun g => l g ^ 2), Len.rms_sq,
      ← Fintype.card_of_bijective (blk_bijective (a := a) (b := a)), mul_div_cancel₀ _ hN.ne']
  have eA := hsq (∑ t : U a × Mt a × U a, A t.1 ^ 2) (Len.rms A) (Len.rms_nonneg _) <| by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hrms, N,
      Fintype.card_prod, Nat.cast_mul]; ring
  have eB := hsq (∑ t : U a × Mt a × U a, B t.2.2 ^ 2) (Len.rms B) (Len.rms_nonneg _) <| by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, hrms, N,
      Fintype.card_prod, Nat.cast_mul]; ring
  have eM : √(∑ t : U a × Mt a × U a, l (up t.2.1) ^ 2) ≤ √N * (grow μ s a * (18 * l.S)) := by
    rw [← hsq _ _ (mul_nonneg (grow_nonneg μ hs a) (mul_nonneg (by norm_num) l.S_nonneg)) rfl]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, N, Fintype.card_prod,
      Nat.cast_mul, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_len_up_le l hμ hs hC)
      hcU.le) hcU.le]
  rw [e0, eA, eB] at key
  linarith [le_of_mul_le_mul_left (by linarith :
      √N * l.rms ≤ √N * (Len.rms B + (grow μ s a * (18 * l.S) + Len.rms A))) (Real.sqrt_pos.2 hN),
    mul_add κ (Len.S A) (Len.S B) ▸ mul_le_mul_of_nonneg_left (S_add_le l) hκ,
    h A (hC.comp _), h B (hC.comp _)]

/-- **Lemma F.3** (p. 38): every contracting length on `U_n` has root mean square length at most
`kappa μ s n ∑_j |x_j|`. -/
theorem bd_kappa (hμ : 2 ≤ μ) (hs : 1 ≤ s) (n : ℕ) : Bd μ s n (kappa μ s n) := by
  have hpow : ∀ i : ℕ, Bd μ s (2 ^ i) (18 * i * grow μ s (2 ^ i)) := Nat.rec
    (by simpa using bd_one μ s) fun i ih => by
      have h := bd_add_self hμ hs ih (mul_nonneg (by positivity) (grow_nonneg μ hs (2 ^ i)))
      rw [← two_mul, ← pow_succ'] at h
      exact fun l hl => (h l hl).trans (mul_le_mul_of_nonneg_right (by
        have := grow_mono μ hs (Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_succ i))
        cast_linarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 18 * i)])
        l.S_nonneg)
  exact bd_mono (Nat.le_pow_clog one_lt_two n)
    (mul_nonneg (by positivity) (grow_nonneg μ hs _)) (hpow _)

/-- "Since `C(n) = o(n²)`, there is `u ≥ 2` with `4 C(3u) ≤ (u − 1)²/32²`", for
`C(n) = κ_n² n` (proof of Theorem F.6, p. 40). -/
theorem exists_kappa_le (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) :
    ∃ u : ℕ, 2 ≤ u ∧
      4 * (kappa μ s (3 * u) ^ 2 * (3 * u : ℕ)) ≤ (1 / 32) ^ 2 * ((u : ℝ) - 1) ^ 2 := by
  have hm0 : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
  set ρ : ℝ := s ^ 2 / μ
  obtain ⟨L₀, hL₀⟩ := exists_log_large (by positivity : 0 < ρ) ((div_lt_one hm0).2 hsm)
    (by positivity : (0 : ℝ) < 1 / (2 ^ 30 * (μ : ℝ) ^ 4))
  refine ⟨μ ^ L₀ + 2, by omega, ?_⟩
  set n := 3 * (μ ^ L₀ + 2)
  set i := Nat.clog 2 n
  set L := Nat.log μ (2 ^ i)
  have hi2 : 2 ^ i ≤ 2 * n := by
    have : 2 ^ i.pred < n := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hi0 : 0 < i := Nat.clog_pos one_lt_two (by omega)
    rw [← Nat.succ_pred_eq_of_pos hi0, pow_succ']
    omega
  have hiL : (i : ℝ) ≤ μ * ((L : ℝ) + 1) := by
    exact_mod_cast ((Nat.pow_lt_pow_iff_right one_lt_two).1
      ((Nat.lt_pow_succ_log_self (by omega) _).trans_le
        ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul 2 μ _).symm))).le
  have hmL : (μ : ℝ) ^ L ≤ 2 * n := by
    exact_mod_cast (Nat.pow_log_le_self μ (Nat.two_pow_pos i).ne').trans hi2
  calc 4 * (kappa μ s n ^ 2 * (n : ℝ))
      = 1296 * (i : ℝ) ^ 2 * (μ : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * (ρ ^ L * (μ : ℝ) ^ L) * n := by
        rw [kappa, grow, ← show (s ^ L) ^ 2 = ρ ^ L * (μ : ℝ) ^ L by
          rw [← mul_pow, div_mul_cancel₀ _ hm0.ne', ← pow_mul, ← pow_mul, mul_comm]]
        ring
    _ ≤ 1296 * ((μ : ℝ) * ((L : ℝ) + 1)) ^ 2 * (μ : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 *
          (ρ ^ L * (2 * n)) * n := by gcongr
    _ = 2592 * (μ : ℝ) ^ 4 * (((L : ℝ) + 1) ^ 4 * ρ ^ L) * n ^ 2 := by ring
    _ ≤ 2592 * (μ : ℝ) ^ 4 * (1 / (2 ^ 30 * (μ : ℝ) ^ 4)) * n ^ 2 := by
        gcongr
        exact hL₀ L (Nat.le_log_of_pow_le (by omega)
          ((by omega : μ ^ L₀ ≤ n).trans (Nat.le_pow_clog one_lt_two n)))
    _ ≤ (1 / 32) ^ 2 * (((μ ^ L₀ + 2 : ℕ) : ℝ) - 1) ^ 2 := by
        rw [show (n : ℝ) = 3 * ((μ ^ L₀ + 2 : ℕ) : ℝ) by push_cast [n]; rfl]
        field_simp
        cast_nlinarith [Nat.zero_le (μ ^ L₀)]

end Cslib.Circuits.Arithmetic.Separation.Poincare
