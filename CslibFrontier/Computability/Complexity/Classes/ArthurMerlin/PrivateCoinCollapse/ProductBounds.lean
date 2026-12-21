/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.GoodEvents
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SumRing

/-!
# Shared product probability, coordinate averaging, and verifier decision helpers

Provides reusable utilities shared by the completeness and soundness proofs of the decoupled
2-message private-coin protocol:

1. `GoodOracleAt`, `muACond`, `muBCond` and basic range bounds.
2. Finite product density lower bounds `dens_prod_ge_of_fiber` and `dens_prod_ge_of_indep`.
3. Coordinate-splitting equivalences `piSplitCoord` and marginal averages for `ATrialCoins` and
   `BTrialCoins`.
4. Integer-cleared `verifierAccepts` sufficient criteria and `honestProver` simplifications
   (`tildeA_honestProver_eq`, `zB_honestProver_eq`).

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Abstract good-oracle witness and decoupled expectations -/

/-- Abstract promise-oracle witness at `(piCoins, j)`. -/
structure GoodOracleAt (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) where
  /-- Witness promise-oracle map `List Bool × ℕ → Bool`. -/
  oracle : List Bool × ℕ → Bool
  nonActive_eq : ∀ ys ∈ queryRange spec, isActive spec piCoins j ys = false →
    oracle ys = spec.smallAns ys
  heavy_eq_true : ∀ ys ∈ queryRange spec, isActive spec piCoins j ys = true →
    2 ^ (ellNat spec piCoins j (spec.tagOf ys) - paramB spec.q) ≤ #(spool spec ys) →
    oracle ys = true
  counting_lt : ∀ t : Fin spec.P,
    #((queryRange spec).filter fun ys =>
      isBadLight spec (piHatNum spec piCoins) j oracle ys = true ∧ spec.tagOf ys = t) <
      2 ^ (spec.bWeight t + 1)

lemma mem_queryRange_Q (spec : InstanceSpec) (i : Fin spec.q) (r : BitString spec.m) :
    spec.Q i r ∈ queryRange spec :=
  Finset.mem_image.mpr ⟨(i, r), Finset.mem_univ _, rfl⟩

lemma query_mem_spool (spec : InstanceSpec) (i : Fin spec.q) (r : BitString spec.m) :
    (i, r) ∈ spool spec (spec.Q i r) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

/-- Canonical Batch-A expectation `μ_A` with respect to `Ostar`. -/
@[expose] noncomputable def muACond (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) : ℝ :=
  (∑ r : BitString spec.m,
    (monotoneLinear spec.q (spec.F r) (fun i => Ostar (spec.Q i r)) : ℝ)) /
    (2 : ℝ) ^ spec.m

/-- Canonical Batch-B expectation `μ_B` with respect to `Ostar`. -/
@[expose] noncomputable def muBCond (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) : ℝ :=
  (∑ p : Fin spec.q × BitString spec.m,
    if Ostar (spec.Q p.1 p.2) = false then (1 : ℝ) else 0) /
    ((spec.q : ℝ) * (2 : ℝ) ^ spec.m)

lemma muBCond_nonneg (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) :
    0 ≤ muBCond spec Ostar :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (by positivity))

lemma muBCond_le_one (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) :
    muBCond spec Ostar ≤ 1 := by
  rw [muBCond, div_le_one (mul_pos (Nat.cast_pos.mpr spec.hq) (by positivity))]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    fun (_ : Fin spec.q × BitString spec.m) _ =>
      (by split_ifs <;> norm_num : (if Ostar (spec.Q _ _) = false then (1 : ℝ) else 0) ≤ 1)

/-! ### Finite product density bounds -/

lemma dens_prod_ge_of_fiber {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂]
    {P₁ : Ω₁ → Prop} [DecidablePred P₁] {P₂ : Ω₁ → Ω₂ → Prop} [∀ x, DecidablePred (P₂ x)]
    [DecidablePred fun p : Ω₁ × Ω₂ => P₁ p.1 ∧ P₂ p.1 p.2]
    {α β : ℝ} (hβ : 0 ≤ β)
    (h1 : α ≤ (Finset.dens {x : Ω₁ | P₁ x} : ℝ))
    (h2 : ∀ x, P₁ x → β ≤ (Finset.dens {y : Ω₂ | P₂ x y} : ℝ)) :
    α * β ≤ (Finset.dens {p : Ω₁ × Ω₂ | P₁ p.1 ∧ P₂ p.1 p.2} : ℝ) := by
  let G₁ : Finset Ω₁ := Finset.univ.filter P₁
  have hprod : #{p : Ω₁ × Ω₂ | P₁ p.1 ∧ P₂ p.1 p.2} = ∑ x ∈ G₁, #{y : Ω₂ | P₂ x y} := by
    simp only [G₁, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : P₁ x <;> simp [hx]
  have hc1 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hc2 : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at h1 ⊢
  rw [Fintype.card_prod, Nat.cast_mul, hprod, Nat.cast_sum, le_div_iff₀ (mul_pos hc1 hc2)]
  have hsum : (G₁.card : ℝ) * (β * Fintype.card Ω₂) ≤ ∑ x ∈ G₁, (#{y : Ω₂ | P₂ x y} : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => by
      have h2x := h2 x (Finset.mem_filter.mp hx).2
      rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
        le_div_iff₀ hc2] at h2x
      exact h2x
  nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hc1).1 h1) (mul_nonneg hβ hc2.le)]

lemma dens_prod_ge_of_indep {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂]
    {P₁ : Ω₁ → Prop} [DecidablePred P₁] {P₂ : Ω₂ → Prop} [DecidablePred P₂]
    [DecidablePred fun p : Ω₁ × Ω₂ => P₁ p.1 ∧ P₂ p.2]
    {δ₁ δ₂ : ℝ} (h1 : (Finset.dens {x : Ω₁ | ¬ P₁ x} : ℝ) ≤ δ₁)
    (h2 : (Finset.dens {y : Ω₂ | ¬ P₂ y} : ℝ) ≤ δ₂) :
    1 - (δ₁ + δ₂) ≤ (Finset.dens {p : Ω₁ × Ω₂ | P₁ p.1 ∧ P₂ p.2} : ℝ) := by
  have hprod := dens_prod_ge_of_fiber (P₁ := P₁) (P₂ := fun _ => P₂)
    (NNRat.cast_nonneg _) le_rfl (fun _ _ => le_rfl)
  nlinarith [dens_compl_eq_one_sub P₁, dens_compl_eq_one_sub P₂,
    NNRat.cast_nonneg (α := ℝ) (Finset.dens {x : Ω₁ | ¬ P₁ x}),
    NNRat.cast_nonneg (α := ℝ) (Finset.dens {y : Ω₂ | ¬ P₂ y})]

/-! ### Coordinate splitting and marginal expectations -/

/-- Split a function on `ι` into its value at `i` and its restriction to `{k // k ≠ i}`. -/
@[expose] def piSplitCoord {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι) :
    (∀ k, α k) ≃ α i × (∀ k : {k : ι // k ≠ i}, α k.val) where
  toFun f := (f i, fun k => f k.val)
  invFun p k := if hk : k = i then hk ▸ p.fst else p.snd ⟨k, hk⟩
  left_inv f := by
    funext k; dsimp only
    split_ifs with hk
    · subst hk; rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · dsimp only; simp
    · funext ⟨k, hk⟩; dsimp only; simp [hk]

lemma sum_aTrial_single_coord (spec : InstanceSpec) (i : Fin spec.q)
    (f : BitString spec.m → BitString (paramWH spec.q spec.m) →
      BitString (paramWu spec.q spec.m) → ℝ) :
    (∑ ac : ATrialCoins spec.q spec.m, f ac.rand (ac.hashSeeds i) (ac.hashTargets i)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
      (∑ r : BitString spec.m, ∑ p : BitString (paramWH spec.q spec.m) ×
          BitString (paramWu spec.q spec.m), f r p.1 p.2) /
        ((2 : ℝ) ^ spec.m * (2 : ℝ) ^ paramWH spec.q spec.m *
          (2 : ℝ) ^ paramWu spec.q spec.m) := by
  let eH := piSplitCoord (α := fun _ : Fin spec.q => BitString (paramWH spec.q spec.m)) i
  let eU := piSplitCoord (α := fun _ : Fin spec.q => BitString (paramWu spec.q spec.m)) i
  let e : ATrialCoins spec.q spec.m ≃
      (BitString spec.m × (BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m))) ×
      (({k : Fin spec.q // k ≠ i} → BitString (paramWH spec.q spec.m)) ×
       ({k : Fin spec.q // k ≠ i} → BitString (paramWu spec.q spec.m))) :=
    ⟨fun ac => ((ac.rand, (ac.hashSeeds i, ac.hashTargets i)),
        ((eH ac.hashSeeds).2, (eU ac.hashTargets).2)),
     fun ((r, (H, u)), (hR, uR)) => ⟨r, eH.symm (H, hR), eU.symm (u, uR)⟩,
     fun ⟨_, hs, ht⟩ => by
       dsimp only
       congr 1
       · exact eH.symm_apply_apply hs
       · exact eU.symm_apply_apply ht,
     fun ⟨⟨r, ⟨H, u⟩⟩, ⟨hR, uR⟩⟩ => by
       change ((r, ((eH (eH.symm (H, hR))).1, (eU (eU.symm (u, uR))).1)),
         ((eH (eH.symm (H, hR))).2, (eU (eU.symm (u, uR))).2)) = _
       simp only [Equiv.apply_symm_apply]⟩
  rw [Fintype.sum_equiv e (fun ac => f ac.rand (ac.hashSeeds i) (ac.hashTargets i))
      (fun ((r, (H, u)), _) => f r H u) (fun _ => rfl),
    Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.sum_prod_type, Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h1 :
      (Fintype.card ({k : Fin spec.q // k ≠ i} → BitString (paramWH spec.q spec.m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 :
      (Fintype.card ({k : Fin spec.q // k ≠ i} → BitString (paramWu spec.q spec.m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma sum_aTrial_single_coord_div (spec : InstanceSpec) (i : Fin spec.q)
    (f : BitString spec.m → BitString (paramWH spec.q spec.m) →
      BitString (paramWu spec.q spec.m) → ℝ) :
    (∑ ac : ATrialCoins spec.q spec.m, f ac.rand (ac.hashSeeds i) (ac.hashTargets i)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
      (∑ r : BitString spec.m,
        (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          f r p.1 p.2) /
          ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m)) /
        (2 : ℝ) ^ spec.m := by
  rw [sum_aTrial_single_coord spec i f]
  sum_ring [div_eq_mul_inv, mul_inv]

lemma expect_aTrial_single_coord_le (spec : InstanceSpec) (i : Fin spec.q)
    (f : BitString spec.m → BitString (paramWH spec.q spec.m) →
      BitString (paramWu spec.q spec.m) → ℝ)
    (rowBound : BitString spec.m → ℝ)
    (hrow : ∀ r, (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        f r p.1 p.2) / ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) ≤
      rowBound r) :
    (∑ ac : ATrialCoins spec.q spec.m, f ac.rand (ac.hashSeeds i) (ac.hashTargets i)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (∑ r : BitString spec.m, rowBound r) / (2 : ℝ) ^ spec.m := by
  rw [sum_aTrial_single_coord_div]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hrow r) (by positivity)

lemma aTrial_avg_monotoneLinear_diff_le (spec : InstanceSpec)
    (aL aR : ATrialCoins spec.q spec.m → Fin spec.q → Bool)
    (err : ATrialCoins spec.q spec.m → Fin spec.q → ℝ)
    (hpt : ∀ ac, (monotoneLinear spec.q (spec.F ac.rand) (aL ac) : ℝ) -
        (monotoneLinear spec.q (spec.F ac.rand) (aR ac) : ℝ) ≤
      2 * ∑ i : Fin spec.q, err ac i) :
    (∑ ac : ATrialCoins spec.q spec.m,
        (monotoneLinear spec.q (spec.F ac.rand) (aL ac) : ℝ)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) -
      (∑ ac : ATrialCoins spec.q spec.m,
        (monotoneLinear spec.q (spec.F ac.rand) (aR ac) : ℝ)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      2 * ∑ i : Fin spec.q, (∑ ac : ATrialCoins spec.q spec.m, err ac i) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) := by
  have hsum := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) fun ac _ => hpt ac)
    (Nat.cast_nonneg (Fintype.card (ATrialCoins spec.q spec.m)))
  refine (le_of_eq (by sum_ring)).trans (hsum.trans_eq (by sum_ring))

lemma q_mul_two_pow_inv_paramB_le (q : ℕ) :
    (q : ℝ) * (2 : ℝ)⁻¹ ^ paramB q ≤ (2 : ℝ)⁻¹ ^ 24 := by
  have hnat : q * 2 ^ 24 ≤ 2 ^ paramB q :=
    (Nat.mul_le_mul_right _ ((Nat.le_pow_clog Nat.one_lt_two q).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega)))).trans_eq (pow_add 2 _ 24).symm
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

lemma q_sq_div_two_pow_Ki_le (q P : ℕ) :
    (q : ℝ) * ((q : ℝ) / (2 : ℝ) ^ paramKi q P) ≤ (2 : ℝ)⁻¹ ^ 40 := by
  have hnat : q * q * 2 ^ 40 ≤ 2 ^ paramKi q P := by
    have hqlog := Nat.le_pow_clog Nat.one_lt_two q
    have := Nat.one_le_two_pow (n := Nat.clog 2 (P + 1))
    calc q * q * 2 ^ 40
        ≤ 2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 (P + 1) * 2 ^ 40 := by nlinarith
      _ = 2 ^ paramKi q P := by
        dsimp only [paramKi]
        rw [two_mul, pow_add, pow_add, pow_add]
  rw [inv_pow, mul_div_assoc', div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

lemma sum_takeBits_div_two_pow {L₁ B₁ : ℕ} (h : L₁ ≤ B₁) (f : BitString L₁ → ℝ) :
    (∑ s : BitString B₁, f (takeBits h s)) / (2 : ℝ) ^ B₁ =
      (∑ s : BitString L₁, f s) / (2 : ℝ) ^ L₁ := by
  rw [sum_takeBits h f, show (2 : ℝ) ^ B₁ = (2 : ℝ) ^ (B₁ - L₁) * (2 : ℝ) ^ L₁ by
    rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

lemma takeBits_toeplitz_spool_prob (spec : InstanceSpec) (L : ℕ)
    (hL₁ : L + paramMtot spec.q spec.m - 1 ≤ paramWH spec.q spec.m)
    (hL₂ : L ≤ paramWu spec.q spec.m) (ys : List Bool × ℕ) (cond : Bool → Prop)
    [DecidablePred cond] :
    (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if cond (decide (∃ q ∈ spool spec ys,
            toeplitzMul (takeBits hL₁ p.1) (embedIdx spec.q spec.m q.1 q.2) =
            takeBits hL₂ p.2)) then (1 : ℝ) else 0) /
      ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) =
    (∑ q : BitString (L + paramMtot spec.q spec.m - 1) × BitString L,
        if cond (decide (∃ w ∈ zSpool spec ys, toeplitzMul q.1 w = q.2)) then (1 : ℝ) else 0) /
      ((2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) * (2 : ℝ) ^ L) := by
  classical
  rw [sum_takeBits_prod hL₁ hL₂ (fun q =>
      if cond (decide (∃ q' ∈ spool spec ys,
        toeplitzMul q.1 (embedIdx spec.q spec.m q'.1 q'.2) = q.2)) then (1 : ℝ) else 0),
    show (2 : ℝ) ^ paramWH spec.q spec.m =
      (2 : ℝ) ^ (paramWH spec.q spec.m - (L + paramMtot spec.q spec.m - 1)) *
        (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) by rw [← pow_add, Nat.sub_add_cancel hL₁],
    show (2 : ℝ) ^ paramWu spec.q spec.m =
      (2 : ℝ) ^ (paramWu spec.q spec.m - L) * (2 : ℝ) ^ L by rw [← pow_add, Nat.sub_add_cancel hL₂]]
  simp_rw [show ∀ q : BitString (L + paramMtot spec.q spec.m - 1) × BitString L,
      (∃ q' ∈ spool spec ys, toeplitzMul q.1 (embedIdx spec.q spec.m q'.1 q'.2) = q.2) ↔
        ∃ w ∈ zSpool spec ys, toeplitzMul q.1 w = q.2 from fun _ => by simp [zSpool]]
  field_simp

lemma dens_uniform_avg_le_exp {N : ℕ} (hN : 0 < N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {C : ℝ} (hC : 0 < C) (hg0 : ∀ ω, 0 ≤ g ω) (hgC : ∀ ω, g ω ≤ C)
    {P : (Fin N → Ω) → Prop} [DecidablePred P] {t δ : ℝ} (hδ : 0 ≤ δ)
    (hiff : ∀ y, P y → (∑ k, g (y k)) / (N : ℝ) ≤ t)
    (hsub_mean : t + δ ≤ (∑ ω : Ω, g ω) / (Fintype.card Ω : ℝ)) :
    (Finset.dens {y : Fin N → Ω | P y} : ℝ) ≤ Real.exp (-2 * (N : ℝ) * δ ^ 2 / C ^ 2) := by
  have hhoef := hoeffding_pi_uniform_le hN (fun _ => g) hC (fun _ => hg0) (fun _ => hgC) hδ
  dsimp only at hhoef
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne'), PMF.pi_uniformOfFintype] at hhoef
  rw [dens_eq_toOuterMeasure_uniformOfFintype]
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((PMF.uniformOfFintype _).toOuterMeasure.mono fun y hy => by
      rw [Set.mem_ofPred_eq] at hy ⊢
      linarith [hiff y hy])).trans hhoef

lemma dens_paramNA_avg_le_two_pow_inv (spec : InstanceSpec) (g : ATrialCoins spec.q spec.m → ℝ)
    (hg0 : ∀ ac, 0 ≤ g ac) (hgC : ∀ ac, g ac ≤ (spec.q + 1 : ℝ))
    {P : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) → Prop} [DecidablePred P]
    {t δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hiff : ∀ y, P y → (∑ a, g (y a)) / (paramNA spec.q : ℝ) ≤ t)
    (hmean : t + δ ≤ (∑ ac, g ac) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ))
    (hk : (k : ℝ) ≤ 2 * 5000 * δ ^ 2) :
    (Finset.dens {y : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m | P y} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k :=
  (dens_uniform_avg_le_exp (paramNA_pos spec.q) g (by positivity : (0 : ℝ) < spec.q + 1)
    hg0 hgC hδ hiff hmean).trans ((Real.exp_le_exp.mpr (by
      simp only [paramNA]
      push_cast
      rw [show -2 * (5000 * ((spec.q : ℝ) + 1) ^ 2) * δ ^ 2 / ((spec.q : ℝ) + 1) ^ 2 =
          -(2 * 5000 * δ ^ 2) by field_simp]
      linarith)).trans (exp_neg_le_two_pow_inv k))

lemma dens_paramNA_avg_ge_two_pow_inv (spec : InstanceSpec) (g : ATrialCoins spec.q spec.m → ℝ)
    (hg0 : ∀ ac, 0 ≤ g ac) (hgC : ∀ ac, g ac ≤ (spec.q + 1 : ℝ))
    {P : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) → Prop} [DecidablePred P]
    {t δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hiff : ∀ y, P y → t ≤ (∑ a, g (y a)) / (paramNA spec.q : ℝ))
    (hmean : (∑ ac, g ac) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) + δ ≤ t)
    (hk : (k : ℝ) ≤ 2 * 5000 * δ ^ 2) :
    (Finset.dens {y : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m | P y} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k := by
  refine dens_paramNA_avg_le_two_pow_inv spec (fun ac => (spec.q + 1 : ℝ) - g ac)
    (fun ac => sub_nonneg.mpr (hgC ac)) (fun ac => sub_le_self _ (hg0 ac))
    (t := (spec.q + 1 : ℝ) - t) hδ (fun y hy => ?_) ?_ hk
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr (paramNA_pos spec.q).ne')]
    linarith [hiff y hy]
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr Fintype.card_ne_zero)]
    linarith

lemma dens_paramNB_q_avg_le_two_pow_inv (spec : InstanceSpec)
    (g : BTrialCoins spec.q spec.m spec.P → ℝ) (hg0 : ∀ bc, 0 ≤ g bc) (hg1 : ∀ bc, g bc ≤ 1)
    {P : (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) → Prop} [DecidablePred P]
    {mu c₀ e₀ : ℝ} {k : ℕ} (hc₀ : 0 ≤ c₀) (hsum_c : c₀ + e₀ = 50 / 1000)
    (hiff : ∀ y, P y → (spec.q : ℝ) * ((∑ b, g (y b)) / (paramNB spec.q : ℝ)) ≤
      (spec.q : ℝ) * mu - 50 / 1000)
    (hmean : (spec.q : ℝ) * mu - e₀ ≤
      (spec.q : ℝ) * ((∑ bc, g bc) / (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)))
    (hk : (k : ℝ) ≤ 2 * 5000 * c₀ ^ 2) :
    (Finset.dens {y : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P | P y} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k := by
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  refine (dens_uniform_avg_le_exp (paramNB_pos spec.hq) g one_pos hg0 hg1
    (div_nonneg hc₀ hq0.le) (t := mu - 50 / (1000 * (spec.q : ℝ)))
    (fun y hy => le_of_mul_le_mul_left (by
      rw [show (spec.q : ℝ) * (mu - 50 / (1000 * (spec.q : ℝ))) = (spec.q : ℝ) * mu - 50 / 1000 by
        field_simp]
      exact hiff y hy) hq0)
    (le_of_mul_le_mul_left (by
      rw [show (spec.q : ℝ) * (mu - 50 / (1000 * (spec.q : ℝ)) + c₀ / (spec.q : ℝ)) =
        (spec.q : ℝ) * mu - (50 / 1000 - c₀) by field_simp; ring]
      linarith) hq0)).trans ((Real.exp_le_exp.mpr (by
        simp only [paramNB]
        push_cast
        rw [show -2 * (5000 * (spec.q : ℝ) ^ 2) * (c₀ / (spec.q : ℝ)) ^ 2 / 1 ^ 2 =
          -(2 * 5000 * c₀ ^ 2) by field_simp]
        linarith)).trans (exp_neg_le_two_pow_inv k))

lemma dens_paramNB_q_avg_ge_two_pow_inv (spec : InstanceSpec)
    (g : BTrialCoins spec.q spec.m spec.P → ℝ) (hg0 : ∀ bc, 0 ≤ g bc) (hg1 : ∀ bc, g bc ≤ 1)
    {P : (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) → Prop} [DecidablePred P]
    {mu c₀ e₀ : ℝ} {k : ℕ} (hc₀ : 0 ≤ c₀) (hsum_c : c₀ + e₀ = 50 / 1000)
    (hiff : ∀ y, P y → (spec.q : ℝ) * mu + 50 / 1000 ≤
      (spec.q : ℝ) * ((∑ b, g (y b)) / (paramNB spec.q : ℝ)))
    (hmean : (spec.q : ℝ) * ((∑ bc, g bc) / (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)) ≤
      (spec.q : ℝ) * mu + e₀)
    (hk : (k : ℝ) ≤ 2 * 5000 * c₀ ^ 2) :
    (Finset.dens {y : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P | P y} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k := by
  refine dens_paramNB_q_avg_le_two_pow_inv spec (fun bc => 1 - g bc)
    (fun bc => sub_nonneg.mpr (hg1 bc)) (fun bc => sub_le_self 1 (hg0 bc)) (mu := 1 - mu)
    hc₀ hsum_c (fun y hy => ?_) ?_ hk
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_div,
      div_self (Nat.cast_ne_zero (R := ℝ).mpr (paramNB_pos spec.hq).ne'), mul_sub]
    linarith [hiff y hy]
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sub_div, div_self (Nat.cast_ne_zero (R := ℝ).mpr Fintype.card_ne_zero), mul_sub]
    linarith

lemma coins_two_thirds_of_good_fiber (spec : InstanceSpec)
    (P₂ : (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
      BitString (paramKj spec.q) →
      (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) → Prop)
    [∀ p₁, DecidablePred (P₂ p₁)] (Q : Coins spec.q spec.m spec.P → Bool)
    (hPQ : ∀ p₁ p₂, P₂ p₁ p₂ → Q ⟨p₁.1, p₁.2, p₂.1, p₂.2⟩ = true)
    (hfiber : ∀ piCoins jCoin,
      GoodPi spec piCoins →
      GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) jCoin) →
        (999 / 1000 : ℝ) ≤ (Finset.dens {p₂ :
          (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
          (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
          P₂ (piCoins, jCoin) p₂} : ℝ)) :
    2 * Fintype.card (Coins spec.q spec.m spec.P) ≤
      3 * #{c : Coins spec.q spec.m spec.P | Q c = true} := by
  classical
  let Ω₁ := (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
    BitString (paramKj spec.q)
  let Ω₂ := (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
    (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)
  let eC : Coins spec.q spec.m spec.P ≃ Ω₁ × Ω₂ :=
    ⟨fun c => ((c.piTrials, c.jCoin), (c.aTrials, c.bTrials)),
     fun ((piC, j), (a, b)) => ⟨piC, j, a, b⟩,
     fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  let P₁ : Ω₁ → Prop := fun p₁ => GoodPi spec p₁.1 ∧
    GoodMid spec (piHatNum spec p₁.1) (modIdx (paramR_pos spec.hq) p₁.2)
  have hprod := dens_prod_ge_of_fiber (P₁ := P₁) (P₂ := P₂) (α := 958 / 1000) (β := 999 / 1000)
    (by norm_num) (dens_filter_goodPi_and_goodMid_ge spec) fun p₁ hp₁ => by
      convert hfiber p₁.1 p₁.2 hp₁.1 hp₁.2
  have hcard_le : #{p : Ω₁ × Ω₂ | P₁ p.1 ∧ P₂ p.1 p.2} ≤
      #{c : Coins spec.q spec.m spec.P | Q c = true} :=
    Finset.card_le_card_of_injOn (fun p => eC.symm p)
      (fun p hp => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hPQ p.1 p.2 hp.2)
      (fun _ _ _ _ h => eC.symm.injective h)
  have hdens_ge :
      (2 / 3 : ℝ) ≤ (Finset.dens {c : Coins spec.q spec.m spec.P | Q c = true} : ℝ) := by
    refine (by norm_num : (2 / 3 : ℝ) ≤ (958 / 1000 : ℝ) * (999 / 1000 : ℝ)).trans (hprod.trans ?_)
    rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, NNRat.cast_div,
      NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.cast_natCast,
      NNRat.cast_natCast, Fintype.card_congr eC]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)] at hdens_ge
  exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)

lemma sum_aTrial_rand_div (spec : InstanceSpec) (f : BitString spec.m → ℝ) :
    (∑ ac : ATrialCoins spec.q spec.m, f ac.rand) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
      (∑ r : BitString spec.m, f r) / (2 : ℝ) ^ spec.m := by
  rw [sum_aTrial_single_coord spec ⟨0, spec.hq⟩ fun r _ _ => f r]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, BitString.card, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  field_simp

lemma sum_bTrial_coord_div (spec : InstanceSpec)
    (f : BitString (paramKi spec.q spec.P) → BitString spec.m →
      BitString (paramWH spec.q spec.m) → ℝ) :
    (∑ bc : BTrialCoins spec.q spec.m spec.P, f bc.idx bc.rand bc.hashSeed) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) =
      (∑ r : BitString spec.m, ∑ v : BitString (paramKi spec.q spec.P),
          (∑ s : BitString (paramWH spec.q spec.m), f v r s) /
            (2 : ℝ) ^ paramWH spec.q spec.m) /
        ((2 : ℝ) ^ spec.m * (2 : ℝ) ^ paramKi spec.q spec.P) := by
  let e : BTrialCoins spec.q spec.m spec.P ≃
      BitString (paramKi spec.q spec.P) × BitString spec.m × BitString (paramWH spec.q spec.m) :=
    ⟨fun bc => (bc.idx, bc.rand, bc.hashSeed), fun (i, r, s) => ⟨i, r, s⟩,
     fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  rw [Fintype.sum_equiv e (fun bc => f bc.idx bc.rand bc.hashSeed)
      (fun (i, r, s) => f i r s) (fun _ => rfl), card_bTrialCoins]
  push_cast
  sum_ring [Fintype.sum_prod_type, pow_add, div_eq_mul_inv, mul_inv]

lemma avg_bTrial_coord_le (spec : InstanceSpec) (g : Fin spec.q → BitString spec.m → ℝ)
    (hg0 : ∀ i r, 0 ≤ g i r) {U : ℝ}
    (hU : (∑ p : Fin spec.q × BitString spec.m, g p.1 p.2) /
        ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) ≤ U) :
    (∑ bc : BTrialCoins spec.q spec.m spec.P, g (modIdx spec.hq bc.idx) bc.rand) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      (1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * U := by
  rw [sum_bTrial_coord_div spec fun v r _ => g (modIdx spec.hq v) r]
  simp only [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ paramWH spec.q spec.m ≠ 0)]
  have hsum_r := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
      modIdx_expect_le (K := paramKi spec.q spec.P) spec.hq (fun i => g i r) (fun i => hg0 i r))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ spec.m)
  refine (le_of_eq (by sum_ring [div_eq_mul_inv, mul_inv])).trans
    ((hsum_r.trans_eq (by sum_ring [Fintype.sum_prod_type, div_eq_mul_inv, mul_inv])).trans
      (mul_le_mul_of_nonneg_left hU (by positivity)))

lemma avg_bTrial_coord_ge_sub (spec : InstanceSpec)
    (f : Fin spec.q → BitString spec.m → BitString (paramWH spec.q spec.m) → ℝ)
    (g : Fin spec.q → BitString spec.m → ℝ) (hg0 : ∀ i r, 0 ≤ g i r) (ε : ℝ)
    (hrow : ∀ i r, g i r - ε ≤
      (∑ s : BitString (paramWH spec.q spec.m), f i r s) / (2 : ℝ) ^ paramWH spec.q spec.m) :
    (1 - (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) *
        ((∑ p : Fin spec.q × BitString spec.m, g p.1 p.2) / ((spec.q : ℝ) * (2 : ℝ) ^ spec.m)) -
        ε ≤
      (∑ bc : BTrialCoins spec.q spec.m spec.P,
          f (modIdx spec.hq bc.idx) bc.rand bc.hashSeed) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) := by
  rw [sum_bTrial_coord_div spec fun v r s => f (modIdx spec.hq v) r s]
  have h2Ki : (0 : ℝ) < (2 : ℝ) ^ paramKi spec.q spec.P := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hsum_r := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun r _ => by
    have hge := modIdx_expect_ge (K := paramKi spec.q spec.P) spec.hq
      (fun i => g i r) (fun i => hg0 i r)
    have hsum_v := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := (Finset.univ : Finset (BitString (paramKi spec.q spec.P))))
        fun v _ => hrow (modIdx spec.hq v) r) h2Ki.le
    simp only [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, BitString.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2Ki.ne'] at hsum_v
    exact (sub_le_sub_right hge ε).trans hsum_v) h2m.le
  refine (le_of_eq ?_).trans (hsum_r.trans_eq (by sum_ring [div_eq_mul_inv, mul_inv]))
  simp only [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, BitString.card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2m.ne']
  sum_ring [Fintype.sum_prod_type, div_eq_mul_inv, mul_inv]

lemma card_spool_lt_of_oracle_false {spec : InstanceSpec} {piCoins} {j : Fin (paramR spec.q)}
    (O : GoodOracleAt spec piCoins j) {i : Fin spec.q} {r : BitString spec.m}
    (ha : isActive spec piCoins j (spec.Q i r) = true) (hO : O.oracle (spec.Q i r) = false) :
    #(spool spec (spec.Q i r)) <
      2 ^ (ellNat spec piCoins j (spec.tagOf (spec.Q i r)) - paramB spec.q) := by
  by_contra hle
  have htr := O.heavy_eq_true (spec.Q i r) (mem_queryRange_Q spec i r) ha (not_lt.mp hle)
  simp [hO] at htr

lemma avg_piSplitCoord_le {N : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : (Fin N → Ω) → ℝ) (M : ℝ) (b : Fin N)
    (hslice : ∀ other : ({k : Fin N // k ≠ b} → Ω),
      (∑ x : Ω, f ((piSplitCoord b).symm (x, other))) / (Fintype.card Ω : ℝ) ≤ M) :
    (∑ y : Fin N → Ω, f y) / (Fintype.card (Fin N → Ω) : ℝ) ≤ M := by
  let e := piSplitCoord (α := fun _ : Fin N => Ω) b
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    Fintype.sum_equiv e f (fun q => f (e.symm q)) (fun _ => by simp),
    Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_congr e, Fintype.card_prod]
  refine (Finset.sum_le_sum fun other _ =>
    (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).1 (hslice other)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  ring

lemma muACond_add_q_mul_muBCond_eq (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) :
    ((∑ r : BitString spec.m,
        (spec.F r (fun i => Ostar (spec.Q i r))).toNat : ℕ) : ℝ) / (2 : ℝ) ^ spec.m =
      muACond spec Ostar + (spec.q : ℝ) * muBCond spec Ostar - (spec.q : ℝ) := by
  have hid := expect_eq_decoupled spec.hq (R := BitString spec.m) spec.F
    (fun i r => Ostar (spec.Q i r))
  rw [show (Fintype.card (BitString spec.m) : ℝ) = (2 : ℝ) ^ spec.m by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]] at hid
  exact hid

/-! ### Verifier decision helpers and `honestProver` reductions -/

private lemma verifierAccepts_cleared_eq (spec : InstanceSpec)
    (c : Coins spec.q spec.m spec.P) (m2 : Msg2 spec.q spec.m) :
    ((muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) +
      (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) - (spec.q : ℝ)) *
      (2 * ((paramNA spec.q : ℝ) * (paramNB spec.q : ℝ))) =
      2 * (paramNB spec.q : ℝ) * (muANum spec c m2 : ℝ) +
      2 * (spec.q : ℝ) * (paramNA spec.q : ℝ) * (muBNum spec c m2 : ℝ) -
      2 * (spec.q : ℝ) * (paramNA spec.q : ℝ) * (paramNB spec.q : ℝ) := by
  have : (paramNA spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramNA_pos spec.q).ne'
  have : (paramNB spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramNB_pos spec.hq).ne'
  generalize (muANum spec c m2 : ℝ) = a
  generalize (muBNum spec c m2 : ℝ) = b
  field_simp

private lemma verifierAccepts_threshold_mul_pos (spec : InstanceSpec) :
    (0 : ℝ) < 2 * ((paramNA spec.q : ℝ) * (paramNB spec.q : ℝ)) := by
  have := paramNA_pos spec.q
  have := paramNB_pos spec.hq
  positivity

lemma verifierAccepts_of_real_bounds (spec : InstanceSpec)
    (c : Coins spec.q spec.m spec.P) (m2 : Msg2 spec.q spec.m) {muA muB : ℝ}
    (hA : muA - 50 / 1000 < (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ))
    (hB : (spec.q : ℝ) * muB - 50 / 1000 <
      (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)))
    (hgap : (2 / 3 : ℝ) ≤ muA + (spec.q : ℝ) * muB - (spec.q : ℝ)) :
    verifierAccepts spec c m2 = true := by
  have hlt := mul_lt_mul_of_pos_right (by linarith :
      (1 / 2 : ℝ) < (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) +
        (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) - (spec.q : ℝ))
    (verifierAccepts_threshold_mul_pos spec)
  rw [verifierAccepts_cleared_eq] at hlt
  exact decide_eq_true (Nat.cast_le (α := ℝ).mp (by push_cast; linarith))

lemma verifierAccepts_eq_false_of_real_bounds (spec : InstanceSpec)
    (c : Coins spec.q spec.m spec.P) (m2 : Msg2 spec.q spec.m) {muA muB : ℝ}
    (hA : (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) < muA + 50 / 1000)
    (hB : (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) <
      (spec.q : ℝ) * muB + 100 / 1000)
    (hgap : muA + (spec.q : ℝ) * muB - (spec.q : ℝ) ≤ (1 / 3 : ℝ)) :
    verifierAccepts spec c m2 = false := by
  have hlt := mul_lt_mul_of_pos_right (by linarith :
      (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) +
        (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) - (spec.q : ℝ) <
      (1 / 2 : ℝ))
    (verifierAccepts_threshold_mul_pos spec)
  rw [verifierAccepts_cleared_eq] at hlt
  exact decide_eq_false (not_le_of_gt (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)))

/-- Single-coordinate Batch-A honest response. -/
@[expose] def aHonestCoord (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (i : Fin spec.q) (r : BitString spec.m)
    (H : BitString (paramWH spec.q spec.m)) (u : BitString (paramWu spec.q spec.m)) : Bool :=
  let ys := spec.Q i r
  if _ha : isActive spec piCoins j ys = true then
    let L := ellNat spec piCoins j (spec.tagOf ys)
    let H' := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) H
    let u' := takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf ys)) u
    decide (2 ^ (L + paramB spec.q) ≤ #(spool spec ys) ∧
      ∃ p ∈ spool spec ys, toeplitzMul H' (embedIdx spec.q spec.m p.1 p.2) = u')
  else spec.smallAns ys

/-- Single-trial Batch-A answer produced by `honestProver`. -/
@[expose] def aHonest (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (ac : ATrialCoins spec.q spec.m) (i : Fin spec.q) : Bool :=
  aHonestCoord spec piCoins j i ac.rand (ac.hashSeeds i) (ac.hashTargets i)

/-- Single-coordinate Batch-B honest response. -/
@[expose] noncomputable def zHonestCoord (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (i_b : Fin spec.q) (r_b : BitString spec.m)
    (s : BitString (paramWH spec.q spec.m)) : Bool :=
  let ys := spec.Q i_b r_b
  if _ha : isActive spec piCoins j ys = true then
    let L := ellNat spec piCoins j (spec.tagOf ys)
    let H := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) s
    let u := toeplitzMul H (embedIdx spec.q spec.m i_b r_b)
    if h : #(spool spec ys) < 2 ^ (L - paramB spec.q) ∧
        ∃ p ∈ spool spec ys, toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) = u then
      decide (Classical.choose h.2 = (i_b, r_b))
    else decide ((⟨0, spec.hq⟩, fun _ => false) = (i_b, r_b))
  else !(spec.smallAns ys)

/-- Single-trial Batch-B indicator produced by `honestProver`. -/
@[expose] noncomputable def zHonest (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (bc : BTrialCoins spec.q spec.m spec.P) : Bool :=
  zHonestCoord spec piCoins j (modIdx spec.hq bc.idx) bc.rand bc.hashSeed

theorem tildeA_honestProver_eq (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (a : Fin (paramNA spec.q)) (i : Fin spec.q) :
    tildeA spec c (honestProver spec (msg1OfCoins spec c)) a i =
      aHonest spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) (c.aTrials a) i := by
  dsimp only [tildeA, aHonest, aHonestCoord]
  by_cases ha : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q i (c.aTrials a).rand) = true
  · simp only [ha, ↓reduceIte, ↓reduceDIte, honestProver, msg1OfCoins, ellNat,
      BitString.ofList_ofFn]
    split_ifs with hp
    · have hch := Classical.choose_spec hp.2
      rw [decide_eq_true (Finset.mem_filter.mp hch.1).2, decide_eq_true hch.2]
      exact (decide_eq_true hp).symm
    · exact (decide_eq_false hp).symm
  · simp only [ha, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]

theorem zB_honestProver_eq (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (b : Fin (paramNB spec.q)) :
    zB spec c (honestProver spec (msg1OfCoins spec c)) b =
      zHonest spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) (c.bTrials b) := by
  dsimp only [zB, zHonest, zHonestCoord]
  by_cases ha : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true
  · simp only [ha, ↓reduceIte, ↓reduceDIte, honestProver, msg1OfCoins, ellNat,
      BitString.ofList_ofFn]
    exact apply_dite
      (fun p => decide (p = (modIdx spec.hq (c.bTrials b).idx, (c.bTrials b).rand))) _ _ _
  · simp only [ha, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]

end Cslib.Complexity.PrivateCoinCollapse
