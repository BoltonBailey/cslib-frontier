/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Fourier
public import CslibFrontier.Init

import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing

/-!
# Lemma 2.5: Sub-Gaussian Khintchine and `k₂`-Fold Local Croot–Sisask Almost-Periodicity

Proves `lemma_2_5_croot_sisask` via Rademacher symmetrization, Khintchine's inequality from
`Cslib.BitString`, double-counting extraction of a dense translate set `T₀ ⊆ R'`, and `k₂`-step
Minkowski telescoping in `L^{r_cs}(R)`.
-/

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section AlmostPeriodicity

variable {n M : ℕ}

private noncomputable def empAvg {K : ℕ} (Mheavy : Finset (Vec n M)) (s : Fin K → Vec n M)
    (x : Vec n M) : ℝ := avg univ fun j : Fin K => indSet Mheavy (x - s j)

private noncomputable def convAvg (S Mheavy : Finset (Vec n M)) (x : Vec n M) : ℝ :=
  avg S fun s => indSet Mheavy (x - s)

private noncomputable def lpAvg (R : Finset (Vec n M)) (r : ℝ) (f : Vec n M → ℝ) : ℝ :=
  (avg R fun x => |f x| ^ r) ^ (1 / r)

private lemma rademacher_symmetrization_pow {K : ℕ} {S : Finset (Vec n M)} (h : Vec n M → ℝ)
    {m : ℕ} (ε : Fin K → Bool) :
    ∑ s ∈ piPow K S, ∑ s' ∈ piPow K S,
        ((1 / (K : ℝ)) * ∑ j : Fin K, (h (s j) - h (s' j)) * Cslib.BitString.signVal (ε j)) ^ m =
      ∑ s ∈ piPow K S, ∑ s' ∈ piPow K S,
        ((1 / (K : ℝ)) * ∑ j : Fin K, h (s j) - (1 / (K : ℝ)) * ∑ j : Fin K, h (s' j)) ^ m := by
  set piS := piPow K S
  rw [← sum_product', ← sum_product']
  let sw : (Fin K → Vec n M) × (Fin K → Vec n M) → (Fin K → Vec n M) × (Fin K → Vec n M) :=
    fun p => (fun j => if ε j then p.snd j else p.fst j, fun j => if ε j then p.fst j else p.snd j)
  have hsw_mem : ∀ p ∈ piS ×ˢ piS, sw p ∈ piS ×ˢ piS := fun p hp => by
    rcases mem_product.mp hp with ⟨h1, h2⟩
    refine mem_product.mpr ⟨mem_piPow.mpr fun j => ?_, mem_piPow.mpr fun j => ?_⟩ <;>
      · dsimp only [sw]
        split_ifs <;> exact mem_piPow.mp ‹_› j
  have hsw_inv : ∀ p, sw (sw p) = p := fun p =>
    Prod.ext
      (funext fun j => by
        dsimp only [sw]
        cases ε j <;> rfl)
      (funext fun j => by
        dsimp only [sw]
        cases ε j <;> rfl)
  refine (sum_bij (fun p _ => sw p) hsw_mem
    (fun p₁ _ p₂ _ h => by rw [← hsw_inv p₁, ← hsw_inv p₂, h])
    (fun p hp => ⟨sw p, hsw_mem p hp, hsw_inv p⟩) fun p _ => ?_).symm
  congr 1
  dsimp only [sw]
  rw [← mul_sub, ← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun j _ => by cases ε j <;> simp [Cslib.BitString.signVal])

private lemma avg_piPow_coord {K : ℕ} {S Mheavy : Finset (Vec n M)} (hS : S.Nonempty)
    (hK : 1 ≤ K) (x : Vec n M) (j : Fin K) :
    avg (piPow K S) (fun s' => indSet Mheavy (x - s' j)) = convAvg S Mheavy x := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let rest := Fintype.piFinset fun _ : {i : Fin K // i ≠ j} => S
  have hsum : ∑ s' ∈ piPow K S, indSet Mheavy (x - s' j) =
      ∑ p ∈ S ×ˢ rest, indSet Mheavy (x - p.fst) :=
    Finset.sum_equiv (Equiv.piSplitAt j fun _ => Vec n M) (fun s' => by
      simp only [piPow, rest, mem_product, Fintype.mem_piFinset, Equiv.piSplitAt_apply]
      exact ⟨fun h => ⟨h j, fun i => h i.val⟩, fun ⟨h1, h2⟩ i => by
        by_cases hi : i = j
        · exact hi ▸ h1
        · exact h2 ⟨i, hi⟩⟩) (fun _ _ => rfl)
  rw [avg, card_piPow_real, hsum, sum_product]
  dsimp only
  simp_rw [sum_const, nsmul_eq_mul]
  rw [← mul_sum, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique, Nat.cast_pow,
    show (S.card : ℝ) ^ K = (S.card : ℝ) * (S.card : ℝ) ^ (K - 1) by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]]
  dsimp only [convAvg, avg]
  field_simp [hS_pos.ne', pow_ne_zero (K - 1) hS_pos.ne']

private lemma khintchine_rademacher_bound {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q)
    {a : Fin K → ℝ} (ha : ∀ j, a j ^ 2 ≤ 1) :
    (1 / (K : ℝ)) ^ (2 * q) * 𝔼 ε : Fin K → Bool,
        (∑ j : Fin K, a j * Cslib.BitString.signVal (ε j)) ^ (2 * q) ≤
      (6 * (q : ℝ) / (K : ℝ)) ^ q := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_sq : ∑ j : Fin K, a j ^ 2 ≤ (K : ℝ) :=
    (sum_le_sum fun j _ => ha j).trans_eq (by simp)
  have hkh := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _)
    (Cslib.BitString.lpNorm_sum_mul_signVal_le
      (by exact_mod_cast (by omega : 2 ≤ 2 * q) : (2 : ℝ) ≤ (2 * q : ℕ)) a) (2 * q)
  rw [← Real.rpow_natCast, Cslib.lpNorm_rpow (by positivity)] at hkh
  simp only [Real.rpow_natCast, Even.pow_abs (even_two_mul q)] at hkh
  have hrhs_le : (√(((2 * q : ℕ) : ℝ) - 1) * √(∑ j : Fin K, a j ^ 2)) ^ (2 * q) ≤
      (6 * (q : ℝ) * (K : ℝ)) ^ q := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (by cast_linarith),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg (by cast_linarith) (sum_nonneg fun _ _ => sq_nonneg _))
      (mul_le_mul (by cast_linarith) hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) q
  exact (mul_le_mul_of_nonneg_left (hkh.trans hrhs_le)
    (show (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (2 * q) by positivity)).trans_eq (by
      rw [pow_mul, ← mul_pow]
      congr 1
      field_simp [hK_pos.ne'])

private lemma khintchine_symmetrization_avg {S Mheavy : Finset (Vec n M)} (hS : S.Nonempty)
    {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) (x : Vec n M) :
    avg (piPow K S) (fun s => (empAvg Mheavy s x - convAvg S Mheavy x) ^ (2 * q)) ≤
      (6 * (q : ℝ) / (K : ℝ)) ^ q := by
  set piS := piPow K S
  have hpiS_ne : piS.Nonempty := piPow_nonempty K hS
  have hpsi_eq : convAvg S Mheavy x = avg piS (fun s' => empAvg Mheavy s' x) := by
    dsimp only [empAvg]
    rw [avg_comm, avg_congr fun j _ => avg_piPow_coord hS hK x j,
      avg_const (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)]
  have hstep1 : avg piS (fun s => (empAvg Mheavy s x - convAvg S Mheavy x) ^ (2 * q)) ≤
      avg piS fun s => avg piS fun s' => (empAvg Mheavy s x - empAvg Mheavy s' x) ^ (2 * q) := by
    refine avg_mono fun s _ => ?_
    have hdiff : empAvg Mheavy s x - convAvg S Mheavy x =
        avg piS fun s' => empAvg Mheavy s x - empAvg Mheavy s' x := by
      rw [avg_sub, avg_const hpiS_ne, ← hpsi_eq]
    have hj := jensen_pow_avg hpiS_ne (fun s' => empAvg Mheavy s x - empAvg Mheavy s' x) (2 * q)
    rw [← hdiff, (even_two_mul q).pow_abs] at hj
    exact hj.trans_eq (avg_congr fun _ _ => (even_two_mul q).pow_abs _)
  let diffTerm : (Fin K → Vec n M) → (Fin K → Vec n M) → Fin K → ℝ :=
    fun s s' j => indSet Mheavy (x - s j) - indSet Mheavy (x - s' j)
  have hcard_eps : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
  have hsymm :
      avg piS (fun s => avg piS fun s' => (empAvg Mheavy s x - empAvg Mheavy s' x) ^ (2 * q)) =
        avg piS fun s => avg piS fun s' => (1 / (K : ℝ)) ^ (2 * q) * 𝔼 ε : Fin K → Bool,
          (∑ j : Fin K, diffTerm s s' j * Cslib.BitString.signVal (ε j)) ^ (2 * q) := by
    simp only [avg, empAvg, card_univ, Fintype.card_fin]
    rw [← mul_sum, ← mul_assoc, ← mul_sum, ← mul_assoc]
    congr 1
    rw [show ∑ s ∈ piS, ∑ s' ∈ piS, ((1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (x - s j) -
            (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (x - s' j)) ^ (2 * q) =
        (1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool, ∑ s ∈ piS, ∑ s' ∈ piS,
          ((1 / (K : ℝ)) *
            ∑ j : Fin K, diffTerm s s' j * Cslib.BitString.signVal (ε j)) ^ (2 * q) by
      rw [sum_congr rfl fun ε _ =>
          rademacher_symmetrization_pow (S := S) (m := 2 * q) (fun u => indSet Mheavy (x - u)) ε,
        sum_const, card_univ, nsmul_eq_mul, hcard_eps, ← mul_assoc,
        one_div_mul_cancel (by positivity), one_mul]]
    simp only [Fintype.expect_eq_sum_div_card, hcard_eps, mul_pow]
    sum_ring
  refine (hstep1.trans_eq hsymm).trans
    (avg_le_const hpiS_ne fun s _ => avg_le_const hpiS_ne fun s' _ =>
      khintchine_rademacher_bound hK hq fun j => by
        dsimp only [diffTerm]
        nlinarith only [indSet_nonneg Mheavy (x - s j), indSet_le_one Mheavy (x - s j),
          indSet_nonneg Mheavy (x - s' j), indSet_le_one Mheavy (x - s' j)])

open scoped Classical in
private lemma croot_sisask_double_count {K : ℕ} {R R' Rpp : Finset (Vec n M)}
    (hR'_ne : R'.Nonempty) (hRpp_ne : Rpp.Nonempty)
    (hadd_mem : ∀ r ∈ R, ∀ t ∈ R', r + t ∈ Rpp)
    {Gset : Finset (Fin K → Vec n M)} (hG_sub : Gset ⊆ piPow K R) :
    ∃ uStar : Fin K → Vec n M, (Gset.card : ℝ) / (Rpp.card : ℝ) ^ K ≤
      dens (R'.filter fun t => (fun j => uStar j - t) ∈ Gset) R' := by
  set piRpp := piPow K Rpp
  let T_of : (Fin K → Vec n M) → Finset (Vec n M) :=
    fun u => R'.filter fun t => (fun j => u j - t) ∈ Gset
  have hdouble : ∑ u ∈ piRpp, (T_of u).card = Gset.card * R'.card := by
    have hcard_eq : (Gset ×ˢ R').card =
        ∑ u ∈ piRpp, ((Gset ×ˢ R').filter fun p => (fun j => p.fst j + p.snd) = u).card := by
      rw [← card_biUnion (fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h1 h2 =>
        hne (h1.symm.trans h2))]
      congr 1
      ext p
      simp only [mem_biUnion, mem_filter]
      exact ⟨fun hp => ⟨fun j => p.fst j + p.snd,
          let ⟨hs, ht⟩ := mem_product.mp hp
          mem_piPow.mpr fun j => hadd_mem _ (mem_piPow.mp (hG_sub hs) j) _ ht, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    rw [← card_product, hcard_eq]
    refine sum_congr rfl fun u _ => card_bij (fun t _ => (fun j => u j - t, t))
      (fun t ht => by
        rcases mem_filter.mp ht with ⟨htR', htG⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨htG, htR'⟩, funext fun j => sub_add_cancel _ _⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h) (fun p hp => by
        rcases mem_filter.mp hp with ⟨hpGR, hpeq⟩
        rcases mem_product.mp hpGR with ⟨hpG, hpR'⟩
        have hfst : (fun j => u j - p.snd) = p.fst :=
          funext fun j => by rw [← congrFun hpeq j, add_sub_cancel_right]
        exact ⟨p.snd, mem_filter.mpr ⟨hpR', hfst.symm ▸ hpG⟩, Prod.ext hfst rfl⟩)
  obtain ⟨uStar, _, huStar_ge⟩ := exists_ge_of_avg_ge (piPow_nonempty K hRpp_ne)
    (show (Gset.card : ℝ) * (R'.card : ℝ) / (Rpp.card : ℝ) ^ K ≤
        avg piRpp fun u => ((T_of u).card : ℝ) by
      rw [avg, card_piPow_real, one_div_mul_eq_div, ← Nat.cast_sum, hdouble, Nat.cast_mul])
  refine ⟨uStar, ?_⟩
  have hRpp_pos : (0 : ℝ) < (Rpp.card : ℝ) := Nat.cast_pos.mpr hRpp_ne.card_pos
  rw [dens, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hR'_ne.card_pos)]
  rw [div_le_iff₀ (by positivity)] at huStar_ge
  linarith

private lemma croot_sisask_step_err {K : ℕ} {R Rpp Mheavy : Finset (Vec n M)}
    (hR_ne : R.Nonempty) (hRpp_ne : Rpp.Nonempty) {r_cs : ℕ} (hr_even : Even r_cs)
    (hr_pos : 0 < r_cs) {δ : ℝ} (hδ : 0 < δ) {s : Fin K → Vec n M} {ψ : Vec n M → ℝ}
    (hgood : avg Rpp (fun y => (empAvg Mheavy s y - ψ y) ^ r_cs) ≤ (δ / 2) ^ r_cs)
    {z : Vec n M} (hz : ∀ x ∈ R, x + z ∈ Rpp) :
    lpAvg R (r_cs : ℝ) (fun x => empAvg Mheavy s (x + z) - ψ (x + z)) ≤
      (dens Rpp R) ^ (1 / (r_cs : ℝ)) * (δ / 2) := by
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR_ne.card_pos
  have hRpp_pos : (0 : ℝ) < (Rpp.card : ℝ) := Nat.cast_pos.mpr hRpp_ne.card_pos
  let diff : Vec n M → ℝ := fun y => empAvg Mheavy s y - ψ y
  have hsum_le : ∑ x ∈ R, |diff (x + z)| ^ (r_cs : ℝ) ≤ ∑ y ∈ Rpp, diff y ^ r_cs := by
    rw [show ∑ x ∈ R, |diff (x + z)| ^ (r_cs : ℝ) = ∑ y ∈ R.image (· + z), diff y ^ r_cs by
      rw [sum_image (fun _ _ _ _ h => add_right_cancel h)]
      exact sum_congr rfl fun _ _ => by rw [Real.rpow_natCast, hr_even.pow_abs]]
    exact sum_le_sum_of_subset_of_nonneg (fun y hy => by
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hz x hx)
      (fun _ _ _ => hr_even.pow_nonneg _)
  have hmul_le : avg R (fun x => |diff (x + z)| ^ (r_cs : ℝ)) ≤ dens Rpp R * (δ / 2) ^ r_cs :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
      ((show (1 / (R.card : ℝ)) * ∑ y ∈ Rpp, diff y ^ r_cs = dens Rpp R * avg Rpp (diff · ^ r_cs) by
        dsimp only [dens, avg]
        field_simp [hR_pos.ne', hRpp_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left hgood (dens_nonneg Rpp R)))
  exact (Real.rpow_le_rpow (avg_nonneg fun _ _ => by positivity) hmul_le (by positivity)).trans_eq
    (by
      rw [Real.mul_rpow (dens_nonneg Rpp R) (by positivity), one_div,
        Real.pow_rpow_inv_natCast (by positivity) hr_pos.ne'])

variable [NeZero M]

private structure CSCtx (n M : ℕ) [NeZero M] where
  Γ_R : Finset (Vec n M)
  ρ_R : ℝ
  ρ_R' : ℝ
  S : Finset (Vec n M)
  Mheavy : Finset (Vec n M)
  k₂ : ℕ
  hρR_pos : 0 < ρ_R
  hρR'_pos : 0 < ρ_R'
  hS_sub : S ⊆ bohr Γ_R ρ_R
  hS_ne : S.Nonempty
  hk₂ : 9 ≤ k₂
  hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
    (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ)

private noncomputable abbrev CSCtx.R (c : CSCtx n M) : Finset (Vec n M) := bohr c.Γ_R c.ρ_R
private noncomputable abbrev CSCtx.R' (c : CSCtx n M) : Finset (Vec n M) := bohr c.Γ_R c.ρ_R'
private noncomputable abbrev CSCtx.Rpp (c : CSCtx n M) : Finset (Vec n M) :=
  bohr c.Γ_R (c.ρ_R + 2 * (c.k₂ : ℝ) * c.ρ_R')
private noncomputable abbrev CSCtx.σ (c : CSCtx n M) : ℝ := dens c.S c.R
private noncomputable abbrev CSCtx.δ (c : CSCtx n M) : ℝ := 1 / (512 * (c.k₂ : ℝ))
private noncomputable abbrev CSCtx.q (c : CSCtx n M) : ℕ := Nat.ceil (Real.logb 2 (2 / c.σ))
private noncomputable abbrev CSCtx.r_cs (c : CSCtx n M) : ℕ := 2 * c.q
private noncomputable abbrev CSCtx.K (c : CSCtx n M) : ℕ := Nat.ceil (24 * (c.r_cs : ℝ) / c.δ ^ 2)

private lemma CSCtx.hR_ne (c : CSCtx n M) : c.R.Nonempty := bohr_nonempty c.Γ_R c.hρR_pos.le
private lemma CSCtx.hR'_ne (c : CSCtx n M) : c.R'.Nonempty := bohr_nonempty c.Γ_R c.hρR'_pos.le
private lemma CSCtx.hRpp_ne (c : CSCtx n M) : c.Rpp.Nonempty :=
  bohr_nonempty c.Γ_R (by
    have := c.hρR_pos
    have := c.hρR'_pos
    positivity)
private lemma CSCtx.hσ_pos (c : CSCtx n M) : 0 < c.σ := dens_pos c.hS_ne c.hR_ne
private lemma CSCtx.hσ_le1 (c : CSCtx n M) : c.σ ≤ 1 := dens_le_one c.hS_sub c.hR_ne
private lemma CSCtx.hr_ge2 (c : CSCtx n M) : 2 ≤ c.r_cs :=
  (rpow_one_div_le_sqrt_two c.hσ_pos c.hσ_le1).left
private lemma CSCtx.hδ_pos (c : CSCtx n M) : 0 < c.δ :=
  one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (by
    have := c.hk₂
    omega)))

private lemma CSCtx.good_set (c : CSCtx n M) :
    ∃ (T₀ : Finset (Vec n M)) (uStar : Fin c.K → Vec n M),
      T₀ ⊆ c.R' ∧ T₀.Nonempty ∧ (1 / 2 : ℝ) * (c.σ / 2) ^ c.K ≤ dens T₀ c.R' ∧
      ∀ t ∈ T₀, avg c.Rpp (fun x =>
          (empAvg c.Mheavy (fun j => uStar j - t) x - convAvg c.S c.Mheavy x) ^ c.r_cs) ≤
        (c.δ / 2) ^ c.r_cs := by
  classical
  have hq_ge1 : 1 ≤ c.q := by
    have := c.hr_ge2
    dsimp only [CSCtx.r_cs] at this
    omega
  have hr_pos : (0 : ℝ) < (c.r_cs : ℝ) := Nat.cast_pos.mpr (by
    have := c.hr_ge2
    omega)
  have hK_ge1 : 1 ≤ c.K := Nat.ceil_pos.mpr (div_pos (by positivity) (sq_pos_of_pos c.hδ_pos))
  have hK_pos : (0 : ℝ) < (c.K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpp_pos : (0 : ℝ) < (c.Rpp.card : ℝ) := Nat.cast_pos.mpr c.hRpp_ne.card_pos
  have hσ_pos := c.hσ_pos
  have hkhin_bd : (6 * (c.q : ℝ) / (c.K : ℝ)) ^ c.q ≤ (1 / 2 : ℝ) * (c.δ / 2) ^ c.r_cs := by
    have h6qK : 6 * (c.q : ℝ) / (c.K : ℝ) ≤ c.δ ^ 2 / 8 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 8)]
      have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (24 * (c.r_cs : ℝ) / c.δ ^ 2))
        (sq_nonneg c.δ)
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 c.hδ_pos.ne')] at hmul
      dsimp only [CSCtx.r_cs, CSCtx.K] at hmul ⊢
      cast_linarith [hmul]
    have hhalf : (1 / 2 : ℝ) ^ c.q ≤ 1 / 2 := by
      rw [show c.q = (c.q - 1) + 1 by omega, pow_succ]
      linarith [pow_le_one₀ (n := c.q - 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    exact ((pow_le_pow_left₀ (by positivity) h6qK c.q).trans_eq (by
      rw [CSCtx.r_cs, pow_mul, ← mul_pow]
      congr 1
      ring)).trans
      (mul_le_mul_of_nonneg_right hhalf (by positivity))
  set piS := piPow c.K c.S
  let err : (Fin c.K → Vec n M) → ℝ :=
    fun s => avg c.Rpp fun x => (empAvg c.Mheavy s x - convAvg c.S c.Mheavy x) ^ c.r_cs
  have havg_err : avg piS err ≤ (1 / 2 : ℝ) * (c.δ / 2) ^ c.r_cs := by
    dsimp only [err]
    rw [avg_comm]
    exact avg_le_const c.hRpp_ne fun x _ =>
      (khintchine_symmetrization_avg c.hS_ne hK_ge1 hq_ge1 x).trans hkhin_bd
  set Gset := piS.filter fun s => err s ≤ (c.δ / 2) ^ c.r_cs
  have hG_card : (1 / 2 : ℝ) * (c.S.card : ℝ) ^ c.K ≤ (Gset.card : ℝ) := by
    simpa only [piS, card_piPow_real] using card_filter_le_ge_half_of_avg_le (f := err)
      (fun _ _ => avg_nonneg fun _ _ => (even_two_mul c.q).pow_nonneg _)
      (pow_pos (half_pos c.hδ_pos) _) havg_err
  have hG_sub : Gset ⊆ piPow c.K c.R := fun s hs =>
    mem_piPow.mpr fun j => c.hS_sub (mem_piPow.mp ((filter_subset _ piS) hs) j)
  obtain ⟨uStar, huStar_dens⟩ := croot_sisask_double_count c.hR'_ne c.hRpp_ne
    (fun r hr t ht => bohr_mono c.Γ_R (by
      have hk1 : (1 : ℝ) ≤ 2 * (c.k₂ : ℝ) := by
        exact_mod_cast (by
          have := c.hk₂
          omega : 1 ≤ 2 * c.k₂)
      linarith only [le_mul_of_one_le_left c.hρR'_pos.le hk1]) (add_mem_bohr hr ht)) hG_sub
  set T₀ := c.R'.filter fun t => (fun j => uStar j - t) ∈ Gset
  have hT₀_dens : (1 / 2 : ℝ) * (c.σ / 2) ^ c.K ≤ dens T₀ c.R' := by
    have hR_pos := card_bohr_pos c.Γ_R c.hρR_pos.le
    have h3 : c.σ / 2 ≤ (c.S.card : ℝ) / (c.Rpp.card : ℝ) := by
      dsimp only [CSCtx.σ, dens]
      rw [div_div, div_le_div_iff₀ (by positivity) hRpp_pos]
      nlinarith only [c.hRpp_card, (Nat.cast_pos (α := ℝ)).mpr c.hS_ne.card_pos]
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 c.K) (by norm_num)).trans
      (by
        rw [div_pow, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hG_card (by positivity))).trans huStar_dens
  exact ⟨T₀, uStar, filter_subset _ c.R',
    nonempty_of_dens_pos (lt_of_lt_of_le (by positivity) hT₀_dens),
    hT₀_dens, fun t ht => (mem_filter.mp (mem_filter.mp ht).right).right⟩

private lemma CSCtx.wseq_mem (c : CSCtx n M) {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ c.R')
    {t t' : Fin c.k₂ → Vec n M} (ht : ∀ i, t i ∈ T₀) (ht' : ∀ i, t' i ∈ T₀) {m : ℕ}
    (hm : m ≤ c.k₂) {x : Vec n M} (hx : x ∈ c.R) :
    x + (∑ i ∈ range m, if h : i < c.k₂ then t ⟨i, h⟩ - t' ⟨i, h⟩ else 0) ∈ c.Rpp := by
  have hW_bohr : (∑ i ∈ range m, if h : i < c.k₂ then t ⟨i, h⟩ - t' ⟨i, h⟩ else 0) ∈
      bohr c.Γ_R ((2 * (m : ℝ)) * c.ρ_R') := by
    induction m with
    | zero => simpa using zero_mem_bohr c.Γ_R le_rfl
    | succ m ih =>
      rw [sum_range_succ]
      split_ifs with hlt
      · exact bohr_mono c.Γ_R (by cast_linarith)
          (add_mem_bohr (ih (by omega)) (sub_mem_bohr (hT₀_sub (ht _)) (hT₀_sub (ht' _))))
      · omega
  exact bohr_mono c.Γ_R (by
    have hm' : (m : ℝ) ≤ (c.k₂ : ℝ) := by exact_mod_cast hm
    nlinarith only [c.hρR'_pos, hm']) (add_mem_bohr hx hW_bohr)

private lemma CSCtx.telescope_norm (c : CSCtx n M) {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ c.R')
    {uStar : Fin c.K → Vec n M}
    (hT₀_good : ∀ t ∈ T₀, avg c.Rpp (fun x =>
        (empAvg c.Mheavy (fun j => uStar j - t) x - convAvg c.S c.Mheavy x) ^ c.r_cs) ≤
      (c.δ / 2) ^ c.r_cs)
    {t t' : Fin c.k₂ → Vec n M} (ht : ∀ i, t i ∈ T₀) (ht' : ∀ i, t' i ∈ T₀) :
    lpAvg c.R (c.r_cs : ℝ) (fun x => convAvg c.S c.Mheavy
        (x + ((∑ i : Fin c.k₂, t i) - ∑ i : Fin c.k₂, t' i)) - convAvg c.S c.Mheavy x) ≤
      5 / 2048 := by
  set ψ := convAvg c.S c.Mheavy
  have hR_pos := card_bohr_pos c.Γ_R c.hρR_pos.le
  have hr_gt1 : (1 : ℝ) < (c.r_cs : ℝ) := by
    exact_mod_cast (by
      have := c.hr_ge2
      omega : 1 < c.r_cs)
  have hr_pos : (0 : ℝ) < (c.r_cs : ℝ) := lt_trans zero_lt_one hr_gt1
  have hr_even : Even c.r_cs := ⟨c.q, two_mul _⟩
  have hr_pos_nat : 0 < c.r_cs := by
    have := c.hr_ge2
    omega
  have hk₂_pos : (0 : ℝ) < (c.k₂ : ℝ) := Nat.cast_pos.mpr (by
    have := c.hk₂
    omega)
  let Wseq : ℕ → Vec n M := fun m => ∑ i ∈ range m, if h : i < c.k₂ then t ⟨i, h⟩ - t' ⟨i, h⟩ else 0
  have htri_add (f g) : lpAvg c.R (c.r_cs : ℝ) (fun x => f x + g x) ≤
      lpAvg c.R (c.r_cs : ℝ) f + lpAvg c.R (c.r_cs : ℝ) g := minkowski_avg c.hR_ne f g hr_gt1.le
  have htele : ∀ m ≤ c.k₂, lpAvg c.R (c.r_cs : ℝ) (fun x => ψ (x + Wseq m) - ψ x) ≤
      (m : ℝ) * ((dens c.Rpp c.R) ^ (1 / (c.r_cs : ℝ)) * c.δ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [lpAvg, avg, Wseq, sum_range_zero, add_zero, sub_self, abs_zero,
        Real.zero_rpow hr_pos.ne', sum_const_zero, mul_zero,
        Real.zero_rpow (one_div_pos.mpr hr_pos).ne', Nat.cast_zero, zero_mul, le_rfl]
    | succ m ih =>
      intro hm
      have hm_lt : m < c.k₂ := by omega
      have hsucc : Wseq (m + 1) = Wseq m + (t ⟨m, hm_lt⟩ - t' ⟨m, hm_lt⟩) := by
        simp only [Wseq, sum_range_succ, hm_lt, dite_true]
      let f1 : Vec n M → ℝ := fun x =>
        -(empAvg c.Mheavy (fun j => uStar j - t' ⟨m, hm_lt⟩) (x + Wseq (m + 1)) -
          ψ (x + Wseq (m + 1)))
      let f2 : Vec n M → ℝ := fun x =>
        empAvg c.Mheavy (fun j => uStar j - t ⟨m, hm_lt⟩) (x + Wseq m) - ψ (x + Wseq m)
      have hstep_norm : lpAvg c.R (c.r_cs : ℝ) (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) ≤
          (dens c.Rpp c.R) ^ (1 / (c.r_cs : ℝ)) * c.δ := by
        rw [show (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) = fun x => f1 x + f2 x from
          funext fun x => by
            have hge : empAvg c.Mheavy (fun j => uStar j - t ⟨m, hm_lt⟩) (x + Wseq m) =
                empAvg c.Mheavy (fun j => uStar j - t' ⟨m, hm_lt⟩) (x + Wseq (m + 1)) := by
              rw [hsucc]
              dsimp only [empAvg]
              exact avg_congr fun j _ => congrArg (indSet c.Mheavy) (by abel)
            dsimp only [f1, f2]
            linarith only [hge]]
        have hneg : lpAvg c.R (c.r_cs : ℝ) f1 =
            lpAvg c.R (c.r_cs : ℝ) (fun x => empAvg c.Mheavy (fun j => uStar j - t' ⟨m, hm_lt⟩)
              (x + Wseq (m + 1)) - ψ (x + Wseq (m + 1))) := by simp only [lpAvg, f1, abs_neg]
        have he1 := croot_sisask_step_err c.hR_ne c.hRpp_ne hr_even hr_pos_nat
          c.hδ_pos (hT₀_good (t' ⟨m, hm_lt⟩) (ht' _))
          (fun x hx => show x + Wseq (m + 1) ∈ c.Rpp from c.wseq_mem hT₀_sub ht ht' hm hx)
        have he2 := croot_sisask_step_err c.hR_ne c.hRpp_ne hr_even hr_pos_nat
          c.hδ_pos (hT₀_good (t ⟨m, hm_lt⟩) (ht _))
          (fun x hx => show x + Wseq m ∈ c.Rpp from c.wseq_mem hT₀_sub ht ht' (by omega) hx)
        linarith only [htri_add f1 f2, hneg, he1, he2]
      have htri := htri_add (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m))
        (fun x => ψ (x + Wseq m) - ψ x)
      rw [show (fun x => (ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) + (ψ (x + Wseq m) - ψ x)) =
          fun x => ψ (x + Wseq (m + 1)) - ψ x from funext fun _ => by ring] at htri
      cast_linarith [htri, hstep_norm, ih (by omega)]
  have hWk₂ : Wseq c.k₂ = (∑ i : Fin c.k₂, t i) - ∑ i : Fin c.k₂, t' i := by
    rw [← sum_sub_distrib]
    dsimp only [Wseq]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp only [i.isLt, dite_true, Fin.eta]
  have hpow_le : (dens c.Rpp c.R) ^ (1 / (c.r_cs : ℝ)) ≤ 5 / 4 :=
    (Real.rpow_le_rpow (dens_nonneg _ _) ((div_le_iff₀ hR_pos).mpr c.hRpp_card)
      (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one hr_pos).mpr hr_gt1.le)).trans_eq (Real.rpow_one _))
  exact ((hWk₂ ▸ htele c.k₂ le_rfl).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow_le c.hδ_pos.le) hk₂_pos.le)).trans_eq (by
      dsimp only [CSCtx.δ]
      field_simp [hk₂_pos.ne']
      ring)

private lemma CSCtx.ap_step (c : CSCtx n M)
    (hheavy : (127 / 128 : ℝ) < avg c.S fun s => avg c.S fun s' => indSet c.Mheavy (s - s'))
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ c.R') {uStar : Fin c.K → Vec n M}
    (hT₀_good : ∀ t ∈ T₀, avg c.Rpp (fun x =>
        (empAvg c.Mheavy (fun j => uStar j - t) x - convAvg c.S c.Mheavy x) ^ c.r_cs) ≤
      (c.δ / 2) ^ c.r_cs)
    {t t' : Fin c.k₂ → Vec n M} (ht : ∀ i, t i ∈ T₀) (ht' : ∀ i, t' i ∈ T₀) :
    (63 / 64 : ℝ) < avg c.S fun s => avg c.S fun s' =>
      indSet c.Mheavy ((s - s') + (∑ i : Fin c.k₂, t i) - ∑ i : Fin c.k₂, t' i) := by
  set ψ := convAvg c.S c.Mheavy
  set w := (∑ i : Fin c.k₂, t i) - ∑ i : Fin c.k₂, t' i
  have hpq := Real.HolderConjugate.conjExponent
    (by
      exact_mod_cast (by
        have := c.hr_ge2
        omega : 1 < c.r_cs) : (1 : ℝ) < (c.r_cs : ℝ))
  have hLq := lp_norm_scaled_indSet_le_sqrt_two (g := id) c.hσ_pos c.hσ_le1 hpq
    (avg_indSet_subset c.hS_sub).le
  have hhold := avg_holder c.R (f := fun x => |ψ (x + w) - ψ x|) (g := normInd c.S c.R)
    (fun _ _ => abs_nonneg _) (fun _ _ => normInd_nonneg c.S c.R _) hpq
  have hdiff_S : |avg c.S fun s => ψ (s + w) - ψ s| < 1 / 128 := by
    rw [← avg_mul_normInd c.hS_sub c.hS_ne]
    have habs : |avg c.R fun x => (ψ (x + w) - ψ x) * normInd c.S c.R x| ≤
        avg c.R fun x => |ψ (x + w) - ψ x| * normInd c.S c.R x :=
      (abs_avg_le c.R _).trans (avg_mono fun x _ => by
        rw [abs_mul, abs_of_nonneg (normInd_nonneg c.S c.R x)])
    have hsqrt2 : Real.sqrt 2 < 3 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num)
    exact (habs.trans hhold).trans_lt ((mul_le_mul (c.telescope_norm hT₀_sub hT₀_good ht ht') hLq
      (Real.rpow_nonneg (avg_nonneg fun _ _ => Real.rpow_nonneg (normInd_nonneg c.S c.R _) _) _)
      (by norm_num)).trans_lt ((mul_lt_mul_of_pos_left hsqrt2 (by norm_num)).trans (by norm_num)))
  have hpsi_eq (z : Vec n M) : avg c.S (fun s => ψ (s + z)) =
      avg c.S fun s => avg c.S fun s' => indSet c.Mheavy (s - s' + z) :=
    avg_congr fun _ _ => avg_congr fun _ _ => congrArg (indSet c.Mheavy) (by abel)
  have hdiff_eq :
      avg c.S (fun s => avg c.S fun s' => indSet c.Mheavy (s - s' + w)) -
        avg c.S (fun s => avg c.S fun s' => indSet c.Mheavy (s - s')) =
        avg c.S fun s => ψ (s + w) - ψ s := by
    have h0 := hpsi_eq 0
    simp only [add_zero] at h0
    rw [← hpsi_eq w, ← h0, avg_sub]
  have hlt : (63 / 64 : ℝ) < avg c.S fun s => avg c.S fun s' => indSet c.Mheavy (s - s' + w) := by
    linarith only [hheavy, hdiff_eq, (abs_lt.mp hdiff_S).left]
  exact hlt.trans_eq (avg_congr fun _ _ => avg_congr fun _ _ =>
    congrArg (indSet c.Mheavy) (by
      dsimp only [w]
      abel))

open scoped Classical in
/-- Lemma 2.5: Sub-Gaussian Khintchine & `k₂`-fold local Croot–Sisask almost-periodicity. -/
public lemma lemma_2_5_croot_sisask {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hregR : IsRegularBohr Γ_R ρ_R) (hregR' : IsRegularBohr Γ_R ρ_R')
    {B₂ : Finset (Vec n M)} {a₂ : Vec n M → ℝ} (haa_nn : ∀ z, 0 ≤ corrB B₂ a₂ a₂ z)
    {S : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    {k₂ : ℕ} (hk₂ : 9 ≤ k₂)
    (hρR'_hi : ρ_R' ≤ (1 / (16 * (k₂ : ℝ) * 200 * maxRank Γ_R)) * ρ_R)
    (hheavy : (127 / 128 : ℝ) < avg S fun s => avg S fun s' =>
      indSet (univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z) (s - s')) :
    let R := bohr Γ_R ρ_R; let R' := bohr Γ_R ρ_R'; let σ := dens S R
    let δ : ℝ := 1 / (512 * (k₂ : ℝ))
    let r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
    let K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
    ∃ (T₀ : Finset (Vec n M)) (z₀ : Vec n M), T₀ ⊆ R' ∧ T₀.Nonempty ∧
      (1 / 2 : ℝ) * (σ / 2) ^ K ≤ dens T₀ R' ∧
      1 + (1 / 128 : ℝ) < avg (piPow k₂ T₀) fun t => avg (piPow k₂ T₀) fun t' =>
        corrB B₂ a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
  classical
  dsimp only
  set Mheavy : Finset (Vec n M) := univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
  have hD_pos := maxRank_pos Γ_R
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
      (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ) := by
    refine (regularBohr_card_add_lt_five_fourth hregR hregR'.left (by positivity : (0 : ℝ) < 2 * k₂)
      ((mul_le_mul_of_nonneg_left hρR'_hi (by positivity)).trans ?_)).le
    rw [show 2 * (k₂ : ℝ) * ((1 / (16 * (k₂ : ℝ) * 200 * maxRank Γ_R)) * ρ_R) =
        (1 / (8 * 200 * maxRank Γ_R)) * ρ_R by
      field_simp [hk₂_pos.ne', hD_pos.ne']
      ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hregR.left.le
  let ctx : CSCtx n M := ⟨Γ_R, ρ_R, ρ_R', S, Mheavy, k₂, hregR.left, hregR'.left, hS_sub, hS_ne,
    hk₂, hRpp_card⟩
  obtain ⟨T₀, uStar, hT₀_sub, hT₀_ne, hT₀_dens, hT₀_good⟩ := ctx.good_set
  set piT := piPow k₂ T₀
  have hpiT_ne : piT.Nonempty := piPow_nonempty k₂ hT₀_ne
  let F : Vec n M × Vec n M → ℝ := fun p => avg piT fun t => avg piT fun t' =>
    indSet Mheavy ((p.fst - p.snd) + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)
  obtain ⟨p₀, _, hp₀_gt⟩ := exists_gt_of_avg_gt (hS_ne.product hS_ne)
    ((const_lt_avg hpiT_ne fun t ht => const_lt_avg hpiT_ne fun t' ht' =>
      ctx.ap_step hheavy hT₀_sub hT₀_good (fun i => mem_piPow.mp ht i)
        (fun i => mem_piPow.mp ht' i)).trans_eq
      (show _ = avg (S ×ˢ S) F by
        rw [avg_product]
        simp only [F, avg]
        sum_ring))
  refine ⟨T₀, p₀.fst - p₀.snd, hT₀_sub, hT₀_ne, hT₀_dens, ?_⟩
  have hpt_le (z : Vec n M) : (33 / 32 : ℝ) * indSet Mheavy z ≤ corrB B₂ a₂ a₂ z := by
    by_cases hm : z ∈ Mheavy
    · simpa only [indSet, hm, ite_true, mul_one] using (mem_filter.mp hm).right.le
    · simpa only [indSet, hm, ite_false, mul_zero] using haa_nn z
  exact ((show 1 + (1 / 128 : ℝ) < (33 / 32 : ℝ) * (63 / 64 : ℝ) by norm_num).trans
    (mul_lt_mul_of_pos_left hp₀_gt (by norm_num))).trans_le
    ((show (33 / 32 : ℝ) * F p₀ = avg piT fun t => avg piT fun t' => (33 / 32 : ℝ) *
        indSet Mheavy ((p₀.fst - p₀.snd) + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) by
      dsimp only [F]
      simp only [avg_mul_left]).trans_le
      (avg_mono fun _ _ => avg_mono fun _ _ => hpt_le _))

end AlmostPeriodicity

end Cslib.Combinatorics.Additive.KelleyMeka
