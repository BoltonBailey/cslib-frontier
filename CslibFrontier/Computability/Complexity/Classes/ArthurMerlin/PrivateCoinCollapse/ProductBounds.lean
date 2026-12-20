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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
    0 ≤ muBCond spec Ostar := by
  dsimp only [muBCond]
  have hden : 0 ≤ (spec.q : ℝ) * (2 : ℝ) ^ spec.m := by have := spec.hq; positivity
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hden

lemma muBCond_le_one (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) :
    muBCond spec Ostar ≤ 1 := by
  have hden : (0 : ℝ) < (spec.q : ℝ) * (2 : ℝ) ^ spec.m := by have := spec.hq; positivity
  rw [muBCond, div_le_one hden]
  have hle : (∑ p : Fin spec.q × BitString spec.m,
      if Ostar (spec.Q p.1 p.2) = false then (1 : ℝ) else 0) ≤
      ∑ _p : Fin spec.q × BitString spec.m, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
  simpa using hle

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
    rw [← Finset.card_sigma]
    refine Finset.card_equiv
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun s => (s.1, s.2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl } fun p => ?_
    simp [G₁, Finset.mem_sigma, Finset.mem_filter]
  have hc1 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hc2 : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at h1 ⊢
  rw [Fintype.card_prod, Nat.cast_mul, hprod, Nat.cast_sum, le_div_iff₀ (mul_pos hc1 hc2)]
  have h1' : α * (Fintype.card Ω₁ : ℝ) ≤ (G₁.card : ℝ) :=
    (le_div_iff₀ hc1).1 (by simpa [G₁] using h1)
  have h1m := mul_le_mul_of_nonneg_right h1' (mul_nonneg hβ hc2.le)
  have hsum : ∑ _x ∈ G₁, (β * (Fintype.card Ω₂ : ℝ)) ≤ ∑ x ∈ G₁, (#{y : Ω₂ | P₂ x y} : ℝ) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h2x := h2 x (Finset.mem_filter.mp hx).2
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      le_div_iff₀ hc2] at h2x
    exact h2x
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

lemma dens_prod_ge_of_indep {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂]
    {P₁ : Ω₁ → Prop} [DecidablePred P₁] {P₂ : Ω₂ → Prop} [DecidablePred P₂]
    [DecidablePred fun p : Ω₁ × Ω₂ => P₁ p.1 ∧ P₂ p.2]
    {δ₁ δ₂ : ℝ} (h1 : (Finset.dens {x : Ω₁ | ¬ P₁ x} : ℝ) ≤ δ₁)
    (h2 : (Finset.dens {y : Ω₂ | ¬ P₂ y} : ℝ) ≤ δ₂) :
    1 - (δ₁ + δ₂) ≤ (Finset.dens {p : Ω₁ × Ω₂ | P₁ p.1 ∧ P₂ p.2} : ℝ) := by
  have hnot_le : (Finset.dens {p : Ω₁ × Ω₂ | ¬ (P₁ p.1 ∧ P₂ p.2)} : ℝ) ≤ δ₁ + δ₂ := by
    classical
    have hsub : {p : Ω₁ × Ω₂ | ¬ (P₁ p.1 ∧ P₂ p.2)} ⊆
        {p : Ω₁ × Ω₂ | ¬ P₁ p.1} ∪ {p : Ω₁ × Ω₂ | ¬ P₂ p.2} := by
      intro ⟨x, y⟩ hxy
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hxy ⊢
      exact not_and_or.mp hxy
    have hc1 : (Fintype.card Ω₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hc2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hle1 : (Finset.dens {p : Ω₁ × Ω₂ | ¬ P₁ p.1} : ℝ) =
        (Finset.dens {x : Ω₁ | ¬ P₁ x} : ℝ) := by
      rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, NNRat.cast_div,
        NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.cast_natCast,
        NNRat.cast_natCast, Fintype.card_prod, Nat.cast_mul]
      have hcard : #{p : Ω₁ × Ω₂ | ¬ P₁ p.1} = #{x : Ω₁ | ¬ P₁ x} * Fintype.card Ω₂ := by
        rw [show Finset.univ.filter (fun p : Ω₁ × Ω₂ => ¬ P₁ p.1) =
            (Finset.univ.filter fun x : Ω₁ => ¬ P₁ x) ×ˢ Finset.univ from by ext ⟨x, y⟩; simp]
        simp [Finset.card_product]
      rw [hcard, Nat.cast_mul]; field_simp
    have hle2 : (Finset.dens {p : Ω₁ × Ω₂ | ¬ P₂ p.2} : ℝ) =
        (Finset.dens {y : Ω₂ | ¬ P₂ y} : ℝ) := by
      rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, NNRat.cast_div,
        NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.cast_natCast,
        NNRat.cast_natCast, Fintype.card_prod, Nat.cast_mul]
      have hcard : #{p : Ω₁ × Ω₂ | ¬ P₂ p.2} = Fintype.card Ω₁ * #{y : Ω₂ | ¬ P₂ y} := by
        rw [show Finset.univ.filter (fun p : Ω₁ × Ω₂ => ¬ P₂ p.2) =
            Finset.univ ×ˢ (Finset.univ.filter fun y : Ω₂ => ¬ P₂ y) from by ext ⟨x, y⟩; simp]
        simp [Finset.card_product]
      rw [hcard, Nat.cast_mul]; field_simp
    have hto : ((PMF.uniformOfFintype (Ω₁ × Ω₂)).toOuterMeasure
        {p : Ω₁ × Ω₂ | ¬ (P₁ p.1 ∧ P₂ p.2)}).toReal ≤
        ((PMF.uniformOfFintype (Ω₁ × Ω₂)).toOuterMeasure {p : Ω₁ × Ω₂ | ¬ P₁ p.1}).toReal +
        ((PMF.uniformOfFintype (Ω₁ × Ω₂)).toOuterMeasure {p : Ω₁ × Ω₂ | ¬ P₂ p.2}).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
        toOuterMeasure_ne_top _ _⟩)
        (((PMF.uniformOfFintype (Ω₁ × Ω₂)).toOuterMeasure.mono hsub).trans
          (MeasureTheory.measure_union_le
            (μ := (PMF.uniformOfFintype (Ω₁ × Ω₂)).toOuterMeasure) _ _))).trans_eq
        (ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _))
    rw [← dens_eq_toOuterMeasure_uniformOfFintype, ← dens_eq_toOuterMeasure_uniformOfFintype,
      ← dens_eq_toOuterMeasure_uniformOfFintype, hle1, hle2] at hto
    have h1' : (Finset.dens {x : Ω₁ | ¬ P₁ x} : ℝ) ≤ δ₁ := by convert h1
    have h2' : (Finset.dens {y : Ω₂ | ¬ P₂ y} : ℝ) ≤ δ₂ := by convert h2
    linarith
  have hc := dens_compl_eq_one_sub (fun p : Ω₁ × Ω₂ => P₁ p.1 ∧ P₂ p.2)
  linarith [hnot_le, hc]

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
  let e₁ : ATrialCoins spec.q spec.m ≃
      BitString spec.m × (Fin spec.q → BitString (paramWH spec.q spec.m)) ×
        (Fin spec.q → BitString (paramWu spec.q spec.m)) :=
    { toFun := fun ac => (ac.rand, ac.hashSeeds, ac.hashTargets)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let e₂ := piSplitCoord (α := fun _ : Fin spec.q => BitString (paramWH spec.q spec.m)) i
  let e₃ := piSplitCoord (α := fun _ : Fin spec.q => BitString (paramWu spec.q spec.m)) i
  have h1 : ∑ ac : ATrialCoins spec.q spec.m, f ac.rand (ac.hashSeeds i) (ac.hashTargets i) =
      ∑ r : BitString spec.m, ∑ hs : (Fin spec.q → BitString (paramWH spec.q spec.m)),
        ∑ ht : (Fin spec.q → BitString (paramWu spec.q spec.m)), f r (hs i) (ht i) := by
    have hs1 : ∑ ac : ATrialCoins spec.q spec.m, f ac.rand (ac.hashSeeds i) (ac.hashTargets i) =
        ∑ p : BitString spec.m × (Fin spec.q → BitString (paramWH spec.q spec.m)) ×
          (Fin spec.q → BitString (paramWu spec.q spec.m)), f p.1 (p.2.1 i) (p.2.2 i) :=
      Fintype.sum_equiv e₁ _ _ fun _ => rfl
    rw [hs1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hcol (r : BitString spec.m) (u : BitString (paramWH spec.q spec.m)) :
      ∑ ht : (Fin spec.q → BitString (paramWu spec.q spec.m)), f r u (ht i) =
        (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)) : ℝ) *
          ∑ v : BitString (paramWu spec.q spec.m), f r u v := by
    have hs3 : ∑ ht : (Fin spec.q → BitString (paramWu spec.q spec.m)), f r u (ht i) =
        ∑ q : BitString (paramWu spec.q spec.m) ×
          (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)), f r u q.1 :=
      Fintype.sum_equiv e₃ _ _ fun _ => rfl
    rw [hs3, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hrow (r : BitString spec.m) :
      (∑ hs : (Fin spec.q → BitString (paramWH spec.q spec.m)),
        ∑ ht : (Fin spec.q → BitString (paramWu spec.q spec.m)), f r (hs i) (ht i)) =
      (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWH spec.q spec.m)) : ℝ) *
        (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)) : ℝ) *
        ∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          f r p.1 p.2 := by
    have hs_eq : (∑ hs : (Fin spec.q → BitString (paramWH spec.q spec.m)),
        ∑ ht : (Fin spec.q → BitString (paramWu spec.q spec.m)), f r (hs i) (ht i)) =
        ∑ hs : (Fin spec.q → BitString (paramWH spec.q spec.m)),
          (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)) : ℝ) *
            ∑ v : BitString (paramWu spec.q spec.m), f r (hs i) v :=
      Finset.sum_congr rfl fun hs _ => hcol r (hs i)
    rw [hs_eq]
    have hs2 : (∑ hs : (Fin spec.q → BitString (paramWH spec.q spec.m)),
        (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)) : ℝ) *
          ∑ v : BitString (paramWu spec.q spec.m), f r (hs i) v) =
        ∑ q : BitString (paramWH spec.q spec.m) ×
          (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWH spec.q spec.m)),
          (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)) : ℝ) *
            ∑ v : BitString (paramWu spec.q spec.m), f r q.1 v :=
      Fintype.sum_equiv e₂ _ _ fun _ => rfl
    rw [hs2, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_prod_type,
      ← Finset.mul_sum]
    ring
  have hcard : (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
      (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWH spec.q spec.m)) : ℝ) *
        (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i}, BitString (paramWu spec.q spec.m)) : ℝ) *
        ((2 : ℝ) ^ spec.m * (2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) := by
    rw [Fintype.card_congr e₁, Fintype.card_prod, Fintype.card_prod, Fintype.card_congr e₂,
      Fintype.card_congr e₃, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [h1]
  simp_rw [hrow, ← Finset.mul_sum]
  rw [hcard]
  have h1ne : (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i},
      BitString (paramWH spec.q spec.m)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2ne : (Fintype.card (∀ k : {k : Fin spec.q // k ≠ i},
      BitString (paramWu spec.q spec.m)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3ne : (2 : ℝ) ^ spec.m * (2 : ℝ) ^ paramWH spec.q spec.m *
      (2 : ℝ) ^ paramWu spec.q spec.m ≠ 0 := by positivity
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
  have hcardA : (0 : ℝ) < Fintype.card (ATrialCoins spec.q spec.m) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ ac : ATrialCoins spec.q spec.m,
      ((monotoneLinear spec.q (spec.F ac.rand) (aL ac) : ℝ) -
        (monotoneLinear spec.q (spec.F ac.rand) (aR ac) : ℝ))) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (∑ ac : ATrialCoins spec.q spec.m, 2 * ∑ i : Fin spec.q, err ac i) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun ac _ => hpt ac) hcardA.le
  rw [Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc] at hsum
  conv_rhs at hsum => rw [Finset.sum_div]
  exact hsum

lemma q_mul_two_pow_inv_paramB_le (q : ℕ) :
    (q : ℝ) * (2 : ℝ)⁻¹ ^ paramB q ≤ (2 : ℝ)⁻¹ ^ 24 := by
  have hq_le : q ≤ 2 ^ (paramB q - 24) := by
    have h1 := Nat.le_pow_clog Nat.one_lt_two q
    have h2 : Nat.clog 2 q ≤ paramB q - 24 := by simp only [paramB]; omega
    exact h1.trans (Nat.pow_le_pow_right Nat.two_pos h2)
  have hB : 24 ≤ paramB q := paramB_ge q
  have hnat : 2 ^ 24 * q ≤ 2 ^ paramB q := by
    calc 2 ^ 24 * q ≤ 2 ^ 24 * 2 ^ (paramB q - 24) := Nat.mul_le_mul_left _ hq_le
      _ = 2 ^ (24 + (paramB q - 24)) := (pow_add 2 _ _).symm
      _ = 2 ^ paramB q := by congr 1; omega
  have hreal : (2 : ℝ) ^ 24 * (q : ℝ) ≤ (2 : ℝ) ^ paramB q := by exact_mod_cast hnat
  have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ paramB q := by positivity
  calc (q : ℝ) * (2 : ℝ)⁻¹ ^ paramB q
      = ((2 : ℝ) ^ 24 * (q : ℝ)) * ((2 : ℝ) ^ paramB q)⁻¹ * ((2 : ℝ) ^ 24)⁻¹ := by
        rw [inv_pow]; field_simp
    _ ≤ (2 : ℝ) ^ paramB q * ((2 : ℝ) ^ paramB q)⁻¹ * ((2 : ℝ) ^ 24)⁻¹ := by gcongr
    _ = (2 : ℝ)⁻¹ ^ 24 := by rw [inv_pow]; field_simp

lemma q_sq_div_two_pow_Ki_le (q P : ℕ) :
    (q : ℝ) * ((q : ℝ) / (2 : ℝ) ^ paramKi q P) ≤ (2 : ℝ)⁻¹ ^ 40 := by
  have hqlog : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog Nat.one_lt_two q
  have hnat : 2 ^ 40 * (q * q) ≤ 2 ^ paramKi q P := by
    calc 2 ^ 40 * (q * q) ≤ 2 ^ 40 * (2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 q) := by gcongr
      _ ≤ 2 ^ 40 * (2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 (P + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
      _ = 2 ^ paramKi q P := by simp only [paramKi, two_mul, pow_add]; ring
  have hreal : (2 : ℝ) ^ 40 * ((q : ℝ) * q) ≤ (2 : ℝ) ^ paramKi q P := by exact_mod_cast hnat
  calc (q : ℝ) * ((q : ℝ) / (2 : ℝ) ^ paramKi q P)
      = ((2 : ℝ) ^ 40 * ((q : ℝ) * q)) * ((2 : ℝ) ^ paramKi q P)⁻¹ * ((2 : ℝ) ^ 40)⁻¹ := by
        field_simp
    _ ≤ (2 : ℝ) ^ paramKi q P * ((2 : ℝ) ^ paramKi q P)⁻¹ * ((2 : ℝ) ^ 40)⁻¹ := by gcongr
    _ = (2 : ℝ)⁻¹ ^ 40 := by rw [inv_pow]; field_simp

lemma sum_takeBits_div_two_pow {L₁ B₁ : ℕ} (h : L₁ ≤ B₁) (f : BitString L₁ → ℝ) :
    (∑ s : BitString B₁, f (takeBits h s)) / (2 : ℝ) ^ B₁ =
      (∑ s : BitString L₁, f s) / (2 : ℝ) ^ L₁ := by
  have hsum := sum_takeBits h f
  have hB : (2 : ℝ) ^ B₁ = (2 : ℝ) ^ (B₁ - L₁) * (2 : ℝ) ^ L₁ := by
    rw [← pow_add]; congr 1; omega
  have hnz : (2 : ℝ) ^ (B₁ - L₁) ≠ 0 := by positivity
  rw [hsum, hB]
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
  have hsum_take := sum_takeBits_prod hL₁ hL₂
    (fun q : BitString (L + paramMtot spec.q spec.m - 1) × BitString L =>
      if cond (decide (∃ q' ∈ spool spec ys,
          toeplitzMul q.1 (embedIdx spec.q spec.m q'.1 q'.2) = q.2)) then (1 : ℝ) else 0)
  have hsum_eq : (∑ q : BitString (L + paramMtot spec.q spec.m - 1) × BitString L,
      if cond (decide (∃ q' ∈ spool spec ys,
          toeplitzMul q.1 (embedIdx spec.q spec.m q'.1 q'.2) = q.2)) then (1 : ℝ) else 0) =
      ∑ q : BitString (L + paramMtot spec.q spec.m - 1) × BitString L,
        if cond (decide (∃ w ∈ zSpool spec ys, toeplitzMul q.1 w = q.2)) then
          (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have hex : (∃ q' ∈ spool spec ys,
        toeplitzMul q.1 (embedIdx spec.q spec.m q'.1 q'.2) = q.2) ↔
        (∃ w ∈ zSpool spec ys, toeplitzMul q.1 w = q.2) := by simp [zSpool]
    simp only [hex]
  have hWH : (2 : ℝ) ^ paramWH spec.q spec.m =
      (2 : ℝ) ^ (paramWH spec.q spec.m - (L + paramMtot spec.q spec.m - 1)) *
        (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hWu : (2 : ℝ) ^ paramWu spec.q spec.m =
      (2 : ℝ) ^ (paramWu spec.q spec.m - L) * (2 : ℝ) ^ L := by
    rw [← pow_add]; congr 1; omega
  have hnz1 : (2 : ℝ) ^ (paramWH spec.q spec.m - (L + paramMtot spec.q spec.m - 1)) ≠ 0 := by
    positivity
  have hnz2 : (2 : ℝ) ^ (paramWu spec.q spec.m - L) ≠ 0 := by positivity
  rw [show (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
      if cond (decide (∃ q ∈ spool spec ys,
          toeplitzMul (takeBits hL₁ p.1) (embedIdx spec.q spec.m q.1 q.2) =
          takeBits hL₂ p.2)) then (1 : ℝ) else 0) = _ from hsum_take, hsum_eq, hWH, hWu]
  field_simp

private lemma pi_uniform_avg_eq {N : ℕ} (hN : 0 < N) {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) :
    (∑ _k : Fin N, (∑ ω : Ω, g ω) / (Fintype.card Ω : ℝ)) / (N : ℝ) =
      (∑ ω : Ω, g ω) / (Fintype.card Ω : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma dens_uniform_avg_le_exp {N : ℕ} (hN : 0 < N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {C : ℝ} (hC : 0 < C) (hg0 : ∀ ω, 0 ≤ g ω) (hgC : ∀ ω, g ω ≤ C)
    {P : (Fin N → Ω) → Prop} [DecidablePred P] {t δ : ℝ} (hδ : 0 ≤ δ)
    (hiff : ∀ y, P y → (∑ k, g (y k)) / (N : ℝ) ≤ t)
    (hsub_mean : t + δ ≤ (∑ ω : Ω, g ω) / (Fintype.card Ω : ℝ)) :
    (Finset.dens {y : Fin N → Ω | P y} : ℝ) ≤ Real.exp (-2 * (N : ℝ) * δ ^ 2 / C ^ 2) := by
  have hhoef := hoeffding_pi_uniform_le hN (fun _ => g) hC (fun _ => hg0) (fun _ => hgC) hδ
  dsimp only at hhoef
  rw [pi_uniform_avg_eq hN g, PMF.pi_uniformOfFintype] at hhoef
  rw [dens_eq_toOuterMeasure_uniformOfFintype]
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((PMF.uniformOfFintype _).toOuterMeasure.mono fun y hy => by
      rw [Set.mem_ofPred_eq] at hy ⊢; linarith [hiff y hy])).trans hhoef

lemma dens_paramNA_avg_le_two_pow_inv (spec : InstanceSpec) (g : ATrialCoins spec.q spec.m → ℝ)
    (hg0 : ∀ ac, 0 ≤ g ac) (hgC : ∀ ac, g ac ≤ (spec.q + 1 : ℝ))
    {P : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) → Prop} [DecidablePred P]
    {t δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hiff : ∀ y, P y → (∑ a, g (y a)) / (paramNA spec.q : ℝ) ≤ t)
    (hmean : t + δ ≤ (∑ ac, g ac) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ))
    (hk : (k : ℝ) ≤ 2 * 5000 * δ ^ 2) :
    (Finset.dens {y : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m | P y} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k := by
  have hcalc : -2 * (paramNA spec.q : ℝ) * δ ^ 2 / (spec.q + 1 : ℝ) ^ 2 ≤ -(k : ℝ) := by
    have hqpos : (0 : ℝ) < spec.q + 1 := by positivity
    simp only [paramNA]; push_cast
    have : -2 * (5000 * (spec.q + 1 : ℝ) ^ 2) * δ ^ 2 / (spec.q + 1 : ℝ) ^ 2 =
        -(2 * 5000 * δ ^ 2) := by field_simp
    linarith
  exact (dens_uniform_avg_le_exp (paramNA_pos spec.q) g (by positivity : (0 : ℝ) < spec.q + 1)
    hg0 hgC hδ hiff hmean).trans ((Real.exp_le_exp.mpr hcalc).trans (exp_neg_le_two_pow_inv k))

lemma dens_paramNA_avg_ge_two_pow_inv (spec : InstanceSpec) (g : ATrialCoins spec.q spec.m → ℝ)
    (hg0 : ∀ ac, 0 ≤ g ac) (hgC : ∀ ac, g ac ≤ (spec.q + 1 : ℝ))
    {P : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) → Prop} [DecidablePred P]
    {t δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hiff : ∀ y, P y → t ≤ (∑ a, g (y a)) / (paramNA spec.q : ℝ))
    (hmean : (∑ ac, g ac) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) + δ ≤ t)
    (hk : (k : ℝ) ≤ 2 * 5000 * δ ^ 2) :
    (Finset.dens {y : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m | P y} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k := by
  have hna : (paramNA spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramNA_pos spec.q).ne'
  have hcard : (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine dens_paramNA_avg_le_two_pow_inv spec (fun ac => (spec.q + 1 : ℝ) - g ac)
    (fun ac => sub_nonneg.mpr (hgC ac)) (fun ac => sub_le_self _ (hg0 ac))
    (t := (spec.q + 1 : ℝ) - t) hδ (fun y hy => ?_) ?_ hk
  · have hsum_y : (∑ a : Fin (paramNA spec.q), ((spec.q + 1 : ℝ) - g (y a))) /
        (paramNA spec.q : ℝ) = (spec.q + 1 : ℝ) - (∑ a, g (y a)) / (paramNA spec.q : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hna]
    rw [hsum_y]; linarith [hiff y hy]
  · have hsum_all : (∑ ac : ATrialCoins spec.q spec.m, ((spec.q + 1 : ℝ) - g ac)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
        (spec.q + 1 : ℝ) - (∑ ac, g ac) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hcard]
    rw [hsum_all]; linarith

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
  have hm' : (mu - 50 / (1000 * (spec.q : ℝ))) + c₀ / (spec.q : ℝ) ≤
      (∑ bc, g bc) / (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) := by
    have h1 : (spec.q : ℝ) * (mu - e₀ / (spec.q : ℝ)) ≤
        (spec.q : ℝ) * ((∑ bc, g bc) / (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)) := by
      have : (spec.q : ℝ) * (mu - e₀ / (spec.q : ℝ)) = (spec.q : ℝ) * mu - e₀ := by field_simp
      rw [this]; exact hmean
    have h2 : mu - 50 / (1000 * (spec.q : ℝ)) + c₀ / (spec.q : ℝ) = mu - e₀ / (spec.q : ℝ) := by
      have h50 : (50 : ℝ) / (1000 * (spec.q : ℝ)) = (c₀ + e₀) / (spec.q : ℝ) := by
        calc (50 : ℝ) / (1000 * (spec.q : ℝ)) = (50 / 1000) / (spec.q : ℝ) := by ring
          _ = (c₀ + e₀) / (spec.q : ℝ) := by rw [hsum_c]
      rw [h50]; ring
    linarith [le_of_mul_le_mul_left h1 hq0]
  have hcalc : -2 * (paramNB spec.q : ℝ) * (c₀ / (spec.q : ℝ)) ^ 2 / 1 ^ 2 ≤ -(k : ℝ) := by
    simp only [paramNB]; push_cast
    have heq : -2 * (5000 * (spec.q : ℝ) ^ 2) * (c₀ / (spec.q : ℝ)) ^ 2 / 1 ^ 2 =
        -(2 * 5000 * c₀ ^ 2) := by field_simp
    rw [heq]; linarith
  refine (dens_uniform_avg_le_exp (paramNB_pos spec.hq) g one_pos hg0 hg1
    (div_nonneg hc₀ hq0.le) (fun y hy => by
      have hy' : (spec.q : ℝ) * ((∑ b, g (y b)) / (paramNB spec.q : ℝ)) ≤
          (spec.q : ℝ) * (mu - 50 / (1000 * (spec.q : ℝ))) := by
        have : (spec.q : ℝ) * (mu - 50 / (1000 * (spec.q : ℝ))) =
            (spec.q : ℝ) * mu - 50 / 1000 := by
          field_simp
        rw [this]; exact hiff y hy
      exact le_of_mul_le_mul_left hy' hq0) hm').trans ?_
  exact (Real.exp_le_exp.mpr hcalc).trans (exp_neg_le_two_pow_inv k)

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
  have hnb : (paramNB spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramNB_pos spec.hq).ne'
  have hcard : (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine dens_paramNB_q_avg_le_two_pow_inv spec (fun bc => 1 - g bc)
    (fun bc => sub_nonneg.mpr (hg1 bc)) (fun bc => sub_le_self 1 (hg0 bc)) (mu := 1 - mu)
    hc₀ hsum_c (fun y hy => ?_) ?_ hk
  · have hsum_y : (∑ b : Fin (paramNB spec.q), (1 - g (y b))) / (paramNB spec.q : ℝ) =
        1 - (∑ b, g (y b)) / (paramNB spec.q : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sub_div, div_self hnb]
    rw [hsum_y, mul_sub, mul_one, mul_sub, mul_one]; linarith [hiff y hy]
  · have hsum_all : (∑ bc : BTrialCoins spec.q spec.m spec.P, (1 - g bc)) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) =
        1 - (∑ bc, g bc) / (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sub_div, div_self hcard]
    rw [hsum_all, mul_sub, mul_one, mul_sub, mul_one]; linarith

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
  let eC : Coins spec.q spec.m spec.P ≃
      ((Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
        BitString (paramKj spec.q)) ×
      ((Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)) :=
    { toFun := fun c => ((c.piTrials, c.jCoin), (c.aTrials, c.bTrials))
      invFun := fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let P₁ : (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
      BitString (paramKj spec.q) → Prop :=
    fun p₁ => GoodPi spec p₁.1 ∧
      GoodMid spec (piHatNum spec p₁.1) (modIdx (paramR_pos spec.hq) p₁.2)
  have hprod := dens_prod_ge_of_fiber (P₁ := P₁) (P₂ := P₂) (α := 958 / 1000) (β := 999 / 1000)
    (by norm_num) (dens_filter_goodPi_and_goodMid_ge spec) fun p₁ hp₁ => by
      convert hfiber p₁.1 p₁.2 hp₁.1 hp₁.2
  have hcard_eq : #{c : Coins spec.q spec.m spec.P | Q c = true} =
      #{p : ((Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
        BitString (paramKj spec.q)) ×
        ((Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)) |
        Q ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ = true} :=
    Finset.card_equiv eC fun c => by
      cases c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eC, Equiv.coe_fn_mk]
  have hsub_all : (Finset.dens {p :
      ((Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
        BitString (paramKj spec.q)) ×
      ((Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)) |
      P₁ p.1 ∧ P₂ p.1 p.2} : ℝ) ≤
      (Finset.dens {c : Coins spec.q spec.m spec.P | Q c = true} : ℝ) := by
    rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, NNRat.cast_div,
      NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.cast_natCast,
      NNRat.cast_natCast, Fintype.card_congr eC, hcard_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_))
      (Nat.cast_nonneg _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hPQ p.1 p.2 hp.2
  have hdens_ge : (2 / 3 : ℝ) ≤ (Finset.dens {c : Coins spec.q spec.m spec.P | Q c = true} : ℝ) :=
    (by norm_num : (2 / 3 : ℝ) ≤ (958 / 1000 : ℝ) * (999 / 1000 : ℝ)).trans
      (hprod.trans hsub_all)
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)] at hdens_ge
  exact_mod_cast (by push_cast; linarith :
    ((2 * Fintype.card (Coins spec.q spec.m spec.P) : ℕ) : ℝ) ≤
      ((3 * #{c : Coins spec.q spec.m spec.P | Q c = true} : ℕ) : ℝ))

lemma sum_aTrial_rand_div (spec : InstanceSpec) (f : BitString spec.m → ℝ) :
    (∑ ac : ATrialCoins spec.q spec.m, f ac.rand) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
      (∑ r : BitString spec.m, f r) / (2 : ℝ) ^ spec.m := by
  let e : ATrialCoins spec.q spec.m ≃ BitString spec.m ×
      ((Fin spec.q → BitString (paramWH spec.q spec.m)) ×
        (Fin spec.q → BitString (paramWu spec.q spec.m))) :=
    { toFun := fun ac => (ac.rand, ac.hashSeeds, ac.hashTargets)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hs : ∑ ac : ATrialCoins spec.q spec.m, f ac.rand =
      (Fintype.card ((Fin spec.q → BitString (paramWH spec.q spec.m)) ×
        (Fin spec.q → BitString (paramWu spec.q spec.m))) : ℝ) * ∑ r : BitString spec.m, f r := by
    have h1 : ∑ ac : ATrialCoins spec.q spec.m, f ac.rand =
        ∑ p : BitString spec.m × ((Fin spec.q → BitString (paramWH spec.q spec.m)) ×
          (Fin spec.q → BitString (paramWu spec.q spec.m))), f p.1 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) =
      (Fintype.card ((Fin spec.q → BitString (paramWH spec.q spec.m)) ×
        (Fin spec.q → BitString (paramWu spec.q spec.m))) : ℝ) * (2 : ℝ) ^ spec.m := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    simp [mul_comm]
  rw [hs, hc]
  have hne : (Fintype.card ((Fin spec.q → BitString (paramWH spec.q spec.m)) ×
      (Fin spec.q → BitString (paramWu spec.q spec.m))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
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
    { toFun := fun bc => (bc.idx, bc.rand, bc.hashSeed)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1' : ∑ bc : BTrialCoins spec.q spec.m spec.P, f bc.idx bc.rand bc.hashSeed =
      ∑ r : BitString spec.m, ∑ v : BitString (paramKi spec.q spec.P),
        ∑ s : BitString (paramWH spec.q spec.m), f v r s := by
    have he : ∑ bc : BTrialCoins spec.q spec.m spec.P, f bc.idx bc.rand bc.hashSeed =
        ∑ p : BitString (paramKi spec.q spec.P) × BitString spec.m ×
          BitString (paramWH spec.q spec.m), f p.1 p.2.1 p.2.2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [he, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [h1', card_bTrialCoins]
  push_cast
  sum_ring [pow_add, div_eq_mul_inv, mul_inv]

lemma avg_bTrial_coord_le (spec : InstanceSpec) (g : Fin spec.q → BitString spec.m → ℝ)
    (hg0 : ∀ i r, 0 ≤ g i r) {U : ℝ}
    (hU : (∑ p : Fin spec.q × BitString spec.m, g p.1 p.2) /
        ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) ≤ U) :
    (∑ bc : BTrialCoins spec.q spec.m spec.P, g (modIdx spec.hq bc.idx) bc.rand) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      (1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * U := by
  have hsum_b := sum_bTrial_coord_div spec fun v r _ => g (modIdx spec.hq v) r
  have h2wh : (2 : ℝ) ^ paramWH spec.q spec.m ≠ 0 := by positivity
  have hconst_s (r : BitString spec.m) (v : BitString (paramKi spec.q spec.P)) :
      (∑ _s : BitString (paramWH spec.q spec.m), g (modIdx spec.hq v) r) /
        (2 : ℝ) ^ paramWH spec.q spec.m = g (modIdx spec.hq v) r := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2wh]
  simp_rw [hconst_s] at hsum_b
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hsum_r := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
      modIdx_expect_le (K := paramKi spec.q spec.P) spec.hq (fun i => g i r) (fun i => hg0 i r))
    h2m.le
  have hswap : ∑ r : BitString spec.m, ∑ i : Fin spec.q, g i r =
      ∑ p : Fin spec.q × BitString spec.m, g p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ paramKi spec.q spec.P) _] at hsum_r
  rw [← Finset.mul_sum, mul_div_assoc, ← Finset.sum_div, div_div, hswap] at hsum_r
  have h1Ki : 0 ≤ 1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P := by positivity
  exact hsum_b.le.trans (hsum_r.trans (mul_le_mul_of_nonneg_left hU h1Ki))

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
  have hsum_b := sum_bTrial_coord_div spec fun v r s => f (modIdx spec.hq v) r s
  have h2Ki : (0 : ℝ) < (2 : ℝ) ^ paramKi spec.q spec.P := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hrow_v (r : BitString spec.m) :
      (1 - (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) *
          ((∑ i : Fin spec.q, g i r) / (spec.q : ℝ)) - ε ≤
        (∑ v : BitString (paramKi spec.q spec.P),
          (∑ s : BitString (paramWH spec.q spec.m), f (modIdx spec.hq v) r s) /
            (2 : ℝ) ^ paramWH spec.q spec.m) /
          (2 : ℝ) ^ paramKi spec.q spec.P := by
    have hge := modIdx_expect_ge (K := paramKi spec.q spec.P) spec.hq
      (fun i => g i r) (fun i => hg0 i r)
    have hsum_v := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := (Finset.univ : Finset (BitString (paramKi spec.q spec.P))))
        fun v _ => hrow (modIdx spec.hq v) r)
      h2Ki.le
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ h2Ki.ne'] at hsum_v
    linarith
  have hsum_r := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hrow_v r) h2m.le
  have hswap : ∑ r : BitString spec.m, ∑ i : Fin spec.q, g i r =
      ∑ p : Fin spec.q × BitString spec.m, g p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ h2m.ne', ← Finset.mul_sum, mul_div_assoc, ← Finset.sum_div, div_div,
    hswap] at hsum_r
  rw [← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ paramKi spec.q spec.P) _] at hsum_r
  exact hsum_r.trans_eq hsum_b.symm

lemma card_spool_lt_of_oracle_false {spec : InstanceSpec} {piCoins} {j : Fin (paramR spec.q)}
    (O : GoodOracleAt spec piCoins j) {i : Fin spec.q} {r : BitString spec.m}
    (ha : isActive spec piCoins j (spec.Q i r) = true) (hO : O.oracle (spec.Q i r) = false) :
    #(spool spec (spec.Q i r)) <
      2 ^ (ellNat spec piCoins j (spec.tagOf (spec.Q i r)) - paramB spec.q) := by
  by_contra hle; rw [not_lt] at hle
  have htr := O.heavy_eq_true (spec.Q i r) (mem_queryRange_Q spec i r) ha hle
  simp [hO] at htr

lemma avg_piSplitCoord_le {N : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : (Fin N → Ω) → ℝ) (M : ℝ) (b : Fin N)
    (hslice : ∀ other : ({k : Fin N // k ≠ b} → Ω),
      (∑ x : Ω, f ((piSplitCoord b).symm (x, other))) / (Fintype.card Ω : ℝ) ≤ M) :
    (∑ y : Fin N → Ω, f y) / (Fintype.card (Fin N → Ω) : ℝ) ≤ M := by
  let e := piSplitCoord (α := fun _ : Fin N => Ω) b
  have hs : ∑ y : Fin N → Ω, f y =
      ∑ other : ({k : Fin N // k ≠ b} → Ω), ∑ x : Ω, f (e.symm (x, other)) := by
    rw [Fintype.sum_equiv e f (fun q => f (e.symm q)) (fun y => by simp),
      Fintype.sum_prod_type, Finset.sum_comm]
  have hcard : (Fintype.card (Fin N → Ω) : ℝ) =
      (Fintype.card ({k : Fin N // k ≠ b} → Ω) : ℝ) * (Fintype.card Ω : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; ring
  have hcO : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hcT : (0 : ℝ) < Fintype.card (Fin N → Ω) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcT, hs, hcard]
  calc ∑ other, ∑ x, f (e.symm (x, other))
      ≤ ∑ _other : ({k : Fin N // k ≠ b} → Ω), M * (Fintype.card Ω : ℝ) :=
        Finset.sum_le_sum fun other _ => (div_le_iff₀ hcO).1 (hslice other)
    _ = M * ((Fintype.card ({k : Fin N // k ≠ b} → Ω) : ℝ) * (Fintype.card Ω : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma muACond_add_q_mul_muBCond_eq (spec : InstanceSpec) (Ostar : List Bool × ℕ → Bool) :
    ((∑ r : BitString spec.m,
        (spec.F r (fun i => Ostar (spec.Q i r))).toNat : ℕ) : ℝ) / (2 : ℝ) ^ spec.m =
      muACond spec Ostar + (spec.q : ℝ) * muBCond spec Ostar - (spec.q : ℝ) := by
  have hid := expect_eq_decoupled spec.hq (R := BitString spec.m) spec.F
    (fun i r => Ostar (spec.Q i r))
  have hcardm : (Fintype.card (BitString spec.m) : ℝ) = (2 : ℝ) ^ spec.m := by simp
  rw [hcardm] at hid
  simpa only [muACond, muBCond] using hid

/-! ### Verifier decision helpers and `honestProver` reductions -/

private lemma verifierAccepts_cleared_eq (spec : InstanceSpec)
    (c : Coins spec.q spec.m spec.P) (m2 : Msg2 spec.q spec.m) :
    ((muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) +
      (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) - (spec.q : ℝ)) *
      (2 * ((paramNA spec.q : ℝ) * (paramNB spec.q : ℝ))) =
      2 * (paramNB spec.q : ℝ) * (muANum spec c m2 : ℝ) +
      2 * (spec.q : ℝ) * (paramNA spec.q : ℝ) * (muBNum spec c m2 : ℝ) -
      2 * (spec.q : ℝ) * (paramNA spec.q : ℝ) * (paramNB spec.q : ℝ) := by
  have hNA : (0 : ℝ) < paramNA spec.q := Nat.cast_pos.mpr (paramNA_pos spec.q)
  have hNB : (0 : ℝ) < paramNB spec.q := Nat.cast_pos.mpr (paramNB_pos spec.hq)
  have hdivA : (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) *
      (2 * ((paramNA spec.q : ℝ) * (paramNB spec.q : ℝ))) =
      2 * (paramNB spec.q : ℝ) * (muANum spec c m2 : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hNA.ne']; ring
  have hdivB : (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) *
      (2 * ((paramNA spec.q : ℝ) * (paramNB spec.q : ℝ))) =
      2 * (spec.q : ℝ) * (paramNA spec.q : ℝ) * (muBNum spec c m2 : ℝ) := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hNB.ne']; ring
  rw [sub_mul, add_mul, hdivA, hdivB]; ring

private lemma verifierAccepts_threshold_mul_pos (spec : InstanceSpec) :
    (0 : ℝ) < 2 * ((paramNA spec.q : ℝ) * (paramNB spec.q : ℝ)) := by
  have hNA : (0 : ℝ) < paramNA spec.q := Nat.cast_pos.mpr (paramNA_pos spec.q)
  have hNB : (0 : ℝ) < paramNB spec.q := Nat.cast_pos.mpr (paramNB_pos spec.hq)
  positivity

lemma verifierAccepts_of_real_bounds (spec : InstanceSpec)
    (c : Coins spec.q spec.m spec.P) (m2 : Msg2 spec.q spec.m) {muA muB : ℝ}
    (hA : muA - 50 / 1000 < (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ))
    (hB : (spec.q : ℝ) * muB - 50 / 1000 <
      (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)))
    (hgap : (2 / 3 : ℝ) ≤ muA + (spec.q : ℝ) * muB - (spec.q : ℝ)) :
    verifierAccepts spec c m2 = true := by
  have hlt_mul := mul_lt_mul_of_pos_right (by linarith :
      (1 / 2 : ℝ) < (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) +
        (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) - (spec.q : ℝ))
    (verifierAccepts_threshold_mul_pos spec)
  have h2 := verifierAccepts_cleared_eq spec c m2
  have hnat : paramNA spec.q * paramNB spec.q + 2 * spec.q * paramNA spec.q * paramNB spec.q ≤
      2 * paramNB spec.q * muANum spec c m2 + 2 * spec.q * paramNA spec.q * muBNum spec c m2 := by
    exact_mod_cast (by push_cast; linarith : ((paramNA spec.q * paramNB spec.q +
      2 * spec.q * paramNA spec.q * paramNB spec.q : ℕ) : ℝ) ≤
      ((2 * paramNB spec.q * muANum spec c m2 +
        2 * spec.q * paramNA spec.q * muBNum spec c m2 : ℕ) : ℝ))
  exact decide_eq_true hnat

lemma verifierAccepts_eq_false_of_real_bounds (spec : InstanceSpec)
    (c : Coins spec.q spec.m spec.P) (m2 : Msg2 spec.q spec.m) {muA muB : ℝ}
    (hA : (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) < muA + 50 / 1000)
    (hB : (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) <
      (spec.q : ℝ) * muB + 100 / 1000)
    (hgap : muA + (spec.q : ℝ) * muB - (spec.q : ℝ) ≤ (1 / 3 : ℝ)) :
    verifierAccepts spec c m2 = false := by
  have hlt_mul := mul_lt_mul_of_pos_right (by linarith :
      (muANum spec c m2 : ℝ) / (paramNA spec.q : ℝ) +
        (spec.q : ℝ) * ((muBNum spec c m2 : ℝ) / (paramNB spec.q : ℝ)) - (spec.q : ℝ) <
      (1 / 2 : ℝ))
    (verifierAccepts_threshold_mul_pos spec)
  have h2 := verifierAccepts_cleared_eq spec c m2
  have hnat : 2 * paramNB spec.q * muANum spec c m2 +
      2 * spec.q * paramNA spec.q * muBNum spec c m2 <
      paramNA spec.q * paramNB spec.q + 2 * spec.q * paramNA spec.q * paramNB spec.q := by
    exact_mod_cast (by push_cast; linarith : ((2 * paramNB spec.q * muANum spec c m2 +
      2 * spec.q * paramNA spec.q * muBNum spec c m2 : ℕ) : ℝ) <
      ((paramNA spec.q * paramNB spec.q +
        2 * spec.q * paramNA spec.q * paramNB spec.q : ℕ) : ℝ))
  exact decide_eq_false (not_le_of_gt hnat)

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

private lemma honestProver_a_some (spec : InstanceSpec) (msg : Msg1 spec.q spec.m spec.P)
    (a : Fin (paramNA spec.q)) (i : Fin spec.q) (ys : List Bool × ℕ) (L : ℕ)
    (hL : L = ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf ys))
    (H : BitString (L + paramMtot spec.q spec.m - 1)) (u : BitString L)
    (hmsg : msg.aActive a i = some (ys, List.ofFn H, List.ofFn u)) :
    ((honestProver spec msg).aHat a i, (honestProver spec msg).aWit a i) =
      if h : 2 ^ (L + paramB spec.q) ≤ #(spool spec ys) ∧
          ∃ p ∈ spool spec ys, toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) = u then
        (true, Classical.choose h.2)
      else (false, (⟨0, spec.hq⟩, fun _ => false)) := by
  subst hL
  simp only [honestProver, hmsg, BitString.ofList_ofFn]

private lemma honestProver_b_some (spec : InstanceSpec) (msg : Msg1 spec.q spec.m spec.P)
    (b : Fin (paramNB spec.q)) (ys : List Bool × ℕ) (L : ℕ)
    (hL : L = ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf ys))
    (H : BitString (L + paramMtot spec.q spec.m - 1)) (u : BitString L)
    (hmsg : msg.bActive b = some (ys, List.ofFn H, List.ofFn u)) :
    (honestProver spec msg).bGuess b =
      if h : #(spool spec ys) < 2 ^ (L - paramB spec.q) ∧
          ∃ p ∈ spool spec ys, toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) = u then
        Classical.choose h.2
      else (⟨0, spec.hq⟩, fun _ => false) := by
  subst hL
  simp only [honestProver, hmsg, BitString.ofList_ofFn]

theorem tildeA_honestProver_eq (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (a : Fin (paramNA spec.q)) (i : Fin spec.q) :
    tildeA spec c (honestProver spec (msg1OfCoins spec c)) a i =
      aHonest spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) (c.aTrials a) i := by
  dsimp only [tildeA, aHonest, aHonestCoord]
  by_cases ha : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q i (c.aTrials a).rand) = true
  · let j := modIdx (paramR_pos spec.hq) c.jCoin
    let ys := spec.Q i (c.aTrials a).rand
    let L := ellNat spec c.piTrials j (spec.tagOf ys)
    let H := takeBits (ellNat_seed_le_WH spec c.piTrials j (spec.tagOf ys))
      ((c.aTrials a).hashSeeds i)
    let u := takeBits (ellNat_le_Wu spec c.piTrials j (spec.tagOf ys))
      ((c.aTrials a).hashTargets i)
    have hpro := honestProver_a_some spec (msg1OfCoins spec c) a i ys L rfl H u
      (by simp only [msg1OfCoins, ha, ↓reduceIte]; rfl)
    simp only [ha, ↓reduceIte, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change ((honestProver spec (msg1OfCoins spec c)).aHat a i = true ∧
        spec.Q ((honestProver spec (msg1OfCoins spec c)).aWit a i).1
          ((honestProver spec (msg1OfCoins spec c)).aWit a i).2 = ys) ∧
        toeplitzMul H (embedIdx spec.q spec.m ((honestProver spec (msg1OfCoins spec c)).aWit a i).1
          ((honestProver spec (msg1OfCoins spec c)).aWit a i).2) = u ↔
      2 ^ (L + paramB spec.q) ≤ #(spool spec ys) ∧
        ∃ p ∈ spool spec ys, toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) = u
    have haHat : (honestProver spec (msg1OfCoins spec c)).aHat a i = _ := congrArg Prod.fst hpro
    have haWit : (honestProver spec (msg1OfCoins spec c)).aWit a i = _ := congrArg Prod.snd hpro
    rw [haHat, haWit]
    split_ifs with hp
    · have hch := Classical.choose_spec hp.2
      exact iff_of_true ⟨⟨rfl, (Finset.mem_filter.mp hch.1).2⟩, hch.2⟩ hp
    · exact iff_of_false (fun h => by cases h.1.1) hp
  · simp only [ha, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]

theorem zB_honestProver_eq (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (b : Fin (paramNB spec.q)) :
    zB spec c (honestProver spec (msg1OfCoins spec c)) b =
      zHonest spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) (c.bTrials b) := by
  dsimp only [zB, zHonest, zHonestCoord]
  by_cases ha : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true
  · let i_b := modIdx spec.hq (c.bTrials b).idx
    let r_b := (c.bTrials b).rand
    let j := modIdx (paramR_pos spec.hq) c.jCoin
    let ys := spec.Q i_b r_b
    let L := ellNat spec c.piTrials j (spec.tagOf ys)
    let H := takeBits (ellNat_seed_le_WH spec c.piTrials j (spec.tagOf ys))
      (c.bTrials b).hashSeed
    let u := toeplitzMul H (embedIdx spec.q spec.m i_b r_b)
    have hpro := honestProver_b_some spec (msg1OfCoins spec c) b ys L rfl H u
      (by simp only [msg1OfCoins, ha, ↓reduceIte]; rfl)
    simp only [ha, ↓reduceIte, ↓reduceDIte, hpro]
    split_ifs <;> rfl
  · simp only [ha, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]

end Cslib.Complexity.PrivateCoinCollapse
