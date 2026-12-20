/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Quantile-Rounding Sandwiching ROBPs

Inductive quantile-rounding sandwiching read-once branching programs for additive real-valued
thresholds ([MekaZuckerman2013]; [GopalanODonnellWuZuckerman2010]): for any additive function
`∑ i, B i (x i) ≤ θ` on `Fin L → X` (with arbitrary unbounded real values `B i`), width-`(W + 1)`
read-once branching programs `upperSumROBP` and `lowerSumROBP` satisfy
`upperSumROBP ≤ decide (∑ B ≤ θ) ≤ lowerSumROBP` pointwise and agree on all but a `2 * L / W`
fraction of uniform inputs (`dens_lowerSumROBP_sub_upperSumROBP_le`), with zero precision
assumptions on the weights.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.upperSumROBP`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lowerSumROBP`: quantile-rounding sandwiching ROBPs.
* `Cslib.Circuits.Boolean.WeightedThreshold.splitPrefixEquiv`: prefix/suffix splitting equivalence.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.dens_lowerSumROBP_sub_upperSumROBP_le`: sandwich gap.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_dens_sum_le_sub_of_robp_fool`: sandwiching ROBP
  transfer for real-valued additive threshold tests.

## References

* [P. Gopalan, R. O'Donnell, Y. Wu, D. Zuckerman, *Fooling Functions of Halfspaces under Product
  Distributions*][GopalanODonnellWuZuckerman2010]
* [R. Meka, D. Zuckerman, *Pseudorandom Generators for Polynomial Threshold
  Functions*][MekaZuckerman2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BranchingPrograms Finset Real
open scoped BigOperators

/-! ### Section 2: Inductive Quantile-Rounding Sandwiching ROBPs -/

section QuantileROBP

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Sorted values `v : Fin |Ω| → ℝ` of `f : Ω → ℝ`, monotone nondecreasing, with the exact same
value counts as `f`. -/
private noncomputable def sortedValues (f : Ω → ℝ) : Fin (Fintype.card Ω) → ℝ :=
  open Classical in
  let e := Fintype.equivFin Ω
  let φ : Ω → ℝ ×ₗ Fin (Fintype.card Ω) := fun ω => toLex (f ω, e ω)
  have hφ : Function.Injective φ := fun _ _ h => e.injective (congrArg (Prod.snd ∘ ofLex) h)
  have hs : (univ.image φ).card = Fintype.card Ω := by
    rw [card_image_of_injective _ hφ, card_univ]
  fun r => (ofLex ((univ.image φ).orderEmbOfFin hs r)).1

omit [Nonempty Ω] in
private theorem sortedValues_spec (f : Ω → ℝ) :
    Monotone (sortedValues f) ∧
    ∃ σ : Fin (Fintype.card Ω) ≃ Ω, ∀ r, sortedValues f r = f (σ r) := by
  classical
  let e := Fintype.equivFin Ω
  let φ : Ω → ℝ ×ₗ Fin (Fintype.card Ω) := fun ω => toLex (f ω, e ω)
  have hs : (univ.image φ).card = Fintype.card Ω := by
    rw [card_image_of_injective (f := φ) _ fun _ _ h => e.injective (congrArg (Prod.snd ∘ ofLex) h),
      card_univ]
  let g := (univ.image φ).orderEmbOfFin hs
  have hmem (r) : φ (e.symm (ofLex (g r)).2) = g r := by
    obtain ⟨ω, _, hω⟩ := mem_image.mp (orderEmbOfFin_mem _ hs r)
    rw [← hω]
    simp [φ]
  refine ⟨fun _ _ h => (Prod.Lex.le_iff.mp (g.monotone h)).elim le_of_lt (le_of_eq ∘ And.left),
    Equiv.ofBijective (fun r => e.symm (ofLex (g r)).2)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun r₁ r₂ h => g.injective (hmem r₁ ▸ hmem r₂ ▸ congrArg φ h), Fintype.card_fin _⟩),
    fun r => by simpa [sortedValues, g, φ] using congrArg (Prod.fst ∘ ofLex) (hmem r).symm⟩

/-- `W + 1` exact quantiles of `f : Ω → ℝ` for `1 ≤ W`:
`quantiles f W r` is `sortedValues f (min (M - 1) (r * M / W))` for `r < W` and `max f` at `W`. -/
private noncomputable def quantiles (f : Ω → ℝ) (W : ℕ) (r : Fin (W + 1)) : ℝ :=
  let M := Fintype.card Ω
  have hM : 0 < M := Fintype.card_pos
  let idx : ℕ := if r.val < W then min (M - 1) (r.val * M / W) else M - 1
  sortedValues f ⟨idx, by dsimp only [idx]; split_ifs <;> omega⟩

private theorem quantiles_mono (f : Ω → ℝ) (W : ℕ) : Monotone (quantiles f W) := fun _ _ hle =>
  (sortedValues_spec f).1 <| Fin.mk_le_mk.mpr <| by
    split_ifs
    · exact min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ hle))
    · exact min_le_left _ _
    · omega
    · exact le_rfl

private theorem quantiles_zero_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (ω : Ω) :
    quantiles f W 0 ≤ f ω := by
  obtain ⟨hmv, σ, hσ⟩ := sortedValues_spec f
  rw [← Equiv.apply_symm_apply σ ω, ← hσ, quantiles]
  have h0 : 0 < W := hW
  simpa only [Fin.val_zero, h0, ↓reduceIte, zero_mul, Nat.zero_div, min_eq_right (Nat.zero_le _)]
    using hmv (Nat.zero_le (σ.symm ω))

private theorem le_quantiles_last (f : Ω → ℝ) (W : ℕ) (ω : Ω) :
    f ω ≤ quantiles f W (Fin.last W) := by
  obtain ⟨hmv, σ, hσ⟩ := sortedValues_spec f
  rw [← Equiv.apply_symm_apply σ ω, ← hσ, quantiles]
  simpa only [Fin.val_last, lt_self_iff_false, ↓reduceIte]
    using hmv (Nat.le_sub_one_of_lt (σ.symm ω).isLt)

/-- Upper rounding index into `Fin (W + 1)`: smallest `r` with `x ≤ q r`, defaulting to `W`. -/
private noncomputable def roundUpIdx {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Fin (W + 1) :=
  open Classical in
  if h : (univ.filter fun r : Fin (W + 1) => x ≤ q r).Nonempty then
    (univ.filter fun r : Fin (W + 1) => x ≤ q r).min' h
  else Fin.last W

/-- Lower rounding index into `Fin (W + 1)`: largest `r` with `q r ≤ x`, defaulting to `0`. -/
private noncomputable def roundDownIdx {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Fin (W + 1) :=
  open Classical in
  if h : (univ.filter fun r : Fin (W + 1) => q r ≤ x).Nonempty then
    (univ.filter fun r : Fin (W + 1) => q r ≤ x).max' h
  else 0

private theorem roundUpIdx_spec {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ}
    (hx : x ≤ q (Fin.last W)) :
    x ≤ q (roundUpIdx q x) ∧ ∀ r : Fin (W + 1), r < roundUpIdx q x → q r < x := by
  classical
  have hne : (univ.filter fun r : Fin (W + 1) => x ≤ q r).Nonempty := ⟨Fin.last W, by simpa⟩
  simp only [roundUpIdx, dite_eq_left hne]
  exact ⟨(mem_filter.mp (min'_mem _ hne)).2, fun r hr =>
    lt_of_not_ge fun h => not_le_of_gt hr (min'_le _ r (mem_filter.mpr ⟨mem_univ _, h⟩))⟩

private theorem roundDownIdx_spec {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ}
    (hx : q 0 ≤ x) :
    q (roundDownIdx q x) ≤ x ∧ ∀ r : Fin (W + 1), roundDownIdx q x < r → x < q r := by
  classical
  have hne : (univ.filter fun r : Fin (W + 1) => q r ≤ x).Nonempty := ⟨0, by simpa⟩
  simp only [roundDownIdx, dite_eq_left hne]
  exact ⟨(mem_filter.mp (max'_mem _ hne)).2, fun r hr =>
    lt_of_not_ge fun h => not_le_of_gt hr (le_max' _ r (mem_filter.mpr ⟨mem_univ _, h⟩))⟩

private theorem dens_sub_round_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (u s : ℝ) (hs1 : -1 ≤ s)
    (hs2 : s ≤ 1) (idx : Ω → Fin (W + 1))
    (hmid : ∀ r : Fin W, quantiles f W r.castSucc ≤ u → u < quantiles f W r.succ →
      ∀ ω, (f ω ≤ quantiles f W r.castSucc → quantiles f W (idx ω) ≤ u) ∧
        (quantiles f W r.succ ≤ f ω → u < quantiles f W (idx ω))) :
    s * ((dens (univ.filter fun ω : Ω => f ω ≤ u) : ℝ) -
      dens (univ.filter fun ω : Ω => quantiles f W (idx ω) ≤ u)) ≤ 1 / (W : ℝ) := by
  by_cases hmid_u : quantiles f W 0 ≤ u ∧ u < quantiles f W (Fin.last W)
  swap
  · rw [show (univ.filter fun ω : Ω => f ω ≤ u) =
        univ.filter fun ω : Ω => quantiles f W (idx ω) ≤ u from
      filter_congr fun ω _ => by
        rcases lt_or_ge u (quantiles f W 0) with h0 | h0
        · simp [not_le.mpr (h0.trans_le (quantiles_zero_le f hW ω)),
            not_le.mpr (h0.trans_le (quantiles_mono f W (Fin.zero_le (idx ω))))]
        · have h1 : quantiles f W (Fin.last W) ≤ u := not_lt.mp fun hlt => hmid_u ⟨h0, hlt⟩
          simp [(le_quantiles_last f W ω).trans h1,
            (quantiles_mono f W (Fin.le_last (idx ω))).trans h1], sub_self, mul_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg W)
  obtain ⟨hru, hru_gt⟩ := roundDownIdx_spec hmid_u.1
  have hrlt : (roundDownIdx (quantiles f W) u).val < W :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp (roundDownIdx _ u).isLt) fun heq =>
      hmid_u.2.not_ge
        (by rwa [show roundDownIdx (quantiles f W) u = Fin.last W from Fin.ext heq] at hru)
  let r : Fin W := ⟨(roundDownIdx (quantiles f W) u).val, hrlt⟩
  have hnext : u < quantiles f W r.succ := hru_gt r.succ (Nat.lt_succ_self _)
  have hdom : s * ((dens {ω : Ω | f ω ≤ u} : ℝ) - dens {ω : Ω | quantiles f W (idx ω) ≤ u}) ≤
      dens {ω : Ω | quantiles f W r.castSucc < f ω ∧ f ω < quantiles f W r.succ} := by
    simp only [← Fintype.expect_boole, ← expect_sub_distrib, mul_expect]
    refine expect_le_expect fun ω _ => ?_
    obtain ⟨hl, hr⟩ := hmid r hru hnext ω
    rcases le_or_gt (f ω) (quantiles f W r.castSucc) with hle | hgt
    · simp [hle.trans hru, hl hle, not_lt.mpr hle]
    rcases le_or_gt (quantiles f W r.succ) (f ω) with hge | hlt
    · simp [not_le.mpr (hnext.trans_le hge), not_le.mpr (hr hge), not_lt.mpr hge]
    · simp only [hgt, hlt, and_self, ↓reduceIte]
      split_ifs <;> linarith
  refine hdom.trans ?_
  let M := Fintype.card Ω
  obtain ⟨hmv, σ, hσ⟩ := sortedValues_spec f
  let lo := r.val * M / W
  have hlo_lt : lo < M :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right r.isLt Fintype.card_pos)
  have hcard : #{ω : Ω | quantiles f W r.castSucc < f ω ∧ f ω < quantiles f W r.succ} ≤ M / W := by
    have hioo : #{ω : Ω | quantiles f W r.castSucc < f ω ∧ f ω < quantiles f W r.succ} ≤
        #(Finset.Ioo lo ((r.val + 1) * M / W)) := by
      refine card_le_card_of_injOn (fun ω => (σ.symm ω).val) (fun ω hω => ?_)
        (fun _ _ _ _ h => σ.symm.injective (Fin.ext h))
      obtain ⟨hl, hr⟩ := (mem_filter.mp hω).2
      rw [← Equiv.apply_symm_apply σ ω, ← hσ] at hl hr
      have hql : quantiles f W r.castSucc = sortedValues f ⟨lo, hlo_lt⟩ :=
        congrArg (sortedValues f) <| Fin.ext <|
          (ite_eq_left r.isLt).trans (min_eq_right (Nat.le_sub_one_of_lt hlo_lt))
      refine Finset.mem_Ioo.mpr ⟨hmv.reflect_lt (hql ▸ hl), ?_⟩
      by_cases hlt : r.val + 1 < W
      · exact (Fin.lt_def.mp (hmv.reflect_lt hr)).trans_le
          ((ite_eq_left hlt).trans_le (min_le_right _ _))
      · rw [show r.val + 1 = W by omega, Nat.mul_div_cancel_left _ hW]
        exact (σ.symm ω).isLt
    have hdiv : (r.val + 1) * M / W ≤ lo + M / W + 1 :=
      Nat.lt_succ_iff.mp <| Nat.div_lt_of_lt_mul <| by
        dsimp only [lo]
        nlinarith [Nat.div_add_mod (r.val * M) W, Nat.div_add_mod M W,
          Nat.mod_lt (r.val * M) hW, Nat.mod_lt M hW]
    rw [Nat.card_Ioo] at hioo
    exact hioo.trans (Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add.mpr
      (by simpa only [add_comm _ lo, ← add_assoc] using hdiv)))
  rw [nnratCast_dens, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hW),
    one_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg W)).trans
    (by exact_mod_cast Nat.div_mul_le_self M W)

section InductiveLayers

variable {X : Type*} [Fintype X] [Nonempty X] {L : ℕ}

/-- Inductive quantile table `(q_0, …, q_L)` and rounding states for `B : Fin L → X → ℝ`
parametrized by a rounding map `round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)`: at layer `k`, `q_k`
holds the `W + 1` quantiles of `q_{k - 1}(s_{k - 1}(x_{< k - 1})) + B (k - 1) (x_{k - 1})`. -/
private noncomputable def quantTable (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) :
    (k : ℕ) → k ≤ L → (Fin (W + 1) → ℝ) × ((Fin k → X) → Fin (W + 1))
  | 0, _ => (fun _ => 0, fun _ => 0)
  | k + 1, hk =>
    let prev := quantTable W round B k (Nat.le_of_succ_le hk)
    let preSum : (Fin (k + 1) → X) → ℝ := fun x =>
      prev.fst (prev.snd (Fin.init x)) + B ⟨k, hk⟩ (x (Fin.last k))
    let q := quantiles preSum W
    (q, fun x => round q (preSum x))

/-- Width-`(W + 1)` read-once branching program driven by `quantTable W round B`. -/
private noncomputable def sumROBP (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (θ : ℝ) : ReadOnceProgram L (Fin (W + 1)) X where
  start := 0
  step i s a :=
    let qPrev := (quantTable W round B i.val i.isLt.le).fst
    let qNext := (quantTable W round B (i.val + 1) i.isLt).fst
    round qNext (qPrev s + B i a)
  accept s := decide ((quantTable W round B L le_rfl).fst s ≤ θ)

/-- Upper-rounding width-`(W + 1)` read-once branching program sandwiching `∑ i, B i (x i) ≤ θ`
from below (`upperSumROBP.eval x = true → ∑ i, B i (x i) ≤ θ`). -/
noncomputable def upperSumROBP (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) :
    ReadOnceProgram L (Fin (W + 1)) X :=
  sumROBP W roundUpIdx B θ

/-- Lower-rounding width-`(W + 1)` read-once branching program sandwiching `∑ i, B i (x i) ≤ θ`
from above (`∑ i, B i (x i) ≤ θ → lowerSumROBP.eval x = true`). -/
noncomputable def lowerSumROBP (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) :
    ReadOnceProgram L (Fin (W + 1)) X :=
  sumROBP W roundDownIdx B θ

private theorem sumROBP_eval_iff (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (θ : ℝ) (x : Fin L → X) :
    (sumROBP W round B θ).eval x = true ↔
      (quantTable W round B L le_rfl).fst ((quantTable W round B L le_rfl).snd x) ≤ θ := by
  have hfold : ∀ (k : ℕ) (hk : k ≤ L),
      Fin.foldl k
        (fun s (i : Fin k) => (sumROBP W round B θ).step (i.castLE hk) s (x (i.castLE hk)))
        (sumROBP W round B θ).start =
      (quantTable W round B k hk).snd (fun j : Fin k => x (j.castLE hk)) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last]
      exact congrArg ((sumROBP W round B θ).step ⟨k, hk⟩ · (x ⟨k, hk⟩)) (ih (Nat.le_of_succ_le hk))
  have hfs : (sumROBP W round B θ).finalState x = (quantTable W round B L le_rfl).snd x := by
    simpa only [ReadOnceProgram.finalState, Fin.castLE_rfl, id_eq] using hfold L le_rfl
  rw [ReadOnceProgram.eval, hfs]
  simp only [sumROBP, decide_eq_true_eq]

private theorem quantTable_rel_sum (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (R : ℝ → ℝ → Prop)
    (h0 : R 0 0) (hadd : ∀ a b c, R a b → R (a + c) (b + c))
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ {k : ℕ} (g : (Fin (k + 1) → X) → ℝ) (x : Fin (k + 1) → X),
      R (g x) (quantiles g W (round (quantiles g W) (g x)))) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → X),
      R (∑ i : Fin k, B (i.castLE hk) (x i))
        ((quantTable W round B k hk).fst ((quantTable W round B k hk).snd x))
  | 0, _, _ => by simpa only [Finset.univ_eq_empty, Finset.sum_empty, quantTable] using h0
  | k + 1, hk, x => by
    rw [Fin.sum_univ_castSucc]
    let prev := quantTable W round B k (Nat.le_of_succ_le hk)
    let preSum : (Fin (k + 1) → X) → ℝ := fun y =>
      prev.fst (prev.snd (Fin.init y)) + B ⟨k, hk⟩ (y (Fin.last k))
    exact htrans _ (preSum x) _
      (hadd _ _ _ (quantTable_rel_sum W round B R h0 hadd htrans hstep k
        (Nat.le_of_succ_le hk) (Fin.init x)))
      (hstep preSum x)

/-- Pointwise lower sandwich: whenever `upperSumROBP` accepts `x`, `∑ i, B i (x i) ≤ θ`. -/
theorem sum_le_of_upperSumROBP_eval (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) (x : Fin L → X)
    (h : (upperSumROBP B θ W).eval x = true) :
    ∑ i : Fin L, B i (x i) ≤ θ := by
  have hsum := quantTable_rel_sum W roundUpIdx B (· ≤ ·) le_rfl
    (fun _ _ _ hab => add_le_add hab le_rfl) (fun _ _ _ => le_trans)
    (fun g y => (roundUpIdx_spec (le_quantiles_last g W y)).1) L le_rfl x
  simpa only [Fin.castLE_rfl, id_eq] using hsum.trans ((sumROBP_eval_iff W roundUpIdx B θ x).mp h)

/-- Pointwise upper sandwich: whenever `∑ i, B i (x i) ≤ θ`, `lowerSumROBP` accepts `x`. -/
theorem lowerSumROBP_eval_of_sum_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W)
    (x : Fin L → X) (h : ∑ i : Fin L, B i (x i) ≤ θ) :
    (lowerSumROBP B θ W).eval x = true := by
  have hsum : (quantTable W roundDownIdx B L le_rfl).fst
      ((quantTable W roundDownIdx B L le_rfl).snd x) ≤ ∑ i : Fin L, B i (x i) := by
    simpa only [Fin.castLE_rfl, id_eq] using
      quantTable_rel_sum W roundDownIdx B (fun a b => b ≤ a) le_rfl
        (fun _ _ _ hab => add_le_add hab le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)
        (fun g y => (roundDownIdx_spec (quantiles_zero_le g hW y)).1) L le_rfl x
  exact (sumROBP_eval_iff W roundDownIdx B θ x).mpr (hsum.trans h)

/-- Direct prefix/suffix splitting equivalence for `Fin L → X` at cut `m ≤ L`. -/
@[expose] def splitPrefixEquiv {m : ℕ} (hm : m ≤ L) :
    (Fin L → X) ≃ (Fin m → X) × (Fin (L - m) → X) where
  toFun x := (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
    fun j => x ⟨m + j.val, by have := j.isLt; omega⟩)
  invFun p i :=
    if hi : i.val < m then p.fst ⟨i.val, hi⟩ else p.snd ⟨i.val - m, by have := i.isLt; omega⟩
  left_inv x := funext fun i => by
    have := i.isLt
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext
    (funext fun i => by simp only [i.isLt, ↓reduceDIte])
    (funext fun j => by
      have := j.isLt
      have hnot : ¬ (m + j.val < m) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left])

private noncomputable def quantHybrid (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (k : ℕ) (hk : k ≤ L) (x : Fin L → X) : ℝ :=
  (quantTable W round B k hk).fst
    ((quantTable W round B k hk).snd (fun j : Fin k => x (j.castLE hk))) +
  ∑ i : Fin L, if k ≤ i.val then B i (x i) else 0

private theorem dens_sumROBP_gap_le (W : ℕ)
    (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)) (B : Fin L → X → ℝ) (θ s : ℝ)
    (hgap : ∀ (k : ℕ) (g : (Fin (k + 1) → X) → ℝ) (u : ℝ),
      s * ((dens (univ.filter fun x : Fin (k + 1) → X => g x ≤ u) : ℝ) -
        dens (univ.filter fun x : Fin (k + 1) → X =>
          quantiles g W (round (quantiles g W) (g x)) ≤ u)) ≤ 1 / (W : ℝ)) :
    s * ((dens (univ.filter fun x : Fin L → X => ∑ i, B i (x i) ≤ θ) : ℝ) -
      dens (univ.filter fun x : Fin L → X => (sumROBP W round B θ).eval x = true)) ≤
    (L : ℝ) / (W : ℝ) := by
  have htel : ∀ (k : ℕ) (hk : k ≤ L),
      s * ((dens (univ.filter fun x : Fin L → X => quantHybrid W round B 0 (Nat.zero_le L) x ≤ θ) :
          ℝ) -
        dens (univ.filter fun x : Fin L → X => quantHybrid W round B k hk x ≤ θ)) ≤
      (k : ℝ) / (W : ℝ) := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkle : k ≤ L := Nat.le_of_succ_le hk
      suffices hstep : s * ((dens {x : Fin L → X | quantHybrid W round B k hkle x ≤ θ} : ℝ) -
          dens {x : Fin L → X | quantHybrid W round B (k + 1) hk x ≤ θ}) ≤ 1 / (W : ℝ) by
        have := ih hkle
        rw [Nat.cast_add, Nat.cast_one, add_div]
        linarith
      let e := splitPrefixEquiv (X := X) (L := L) hk
      let preSum : (Fin (k + 1) → X) → ℝ := fun u =>
        (quantTable W round B k hkle).fst ((quantTable W round B k hkle).snd (Fin.init u)) +
          B ⟨k, hk⟩ (u (Fin.last k))
      let sufSum : (Fin (L - (k + 1)) → X) → ℝ := fun v =>
        ∑ i : Fin L, if h : k + 1 ≤ i.val then B i (v ⟨i.val - (k + 1), by omega⟩) else 0
      simp only [← Fintype.expect_boole, ← expect_sub_distrib, mul_expect]
      rw [← Fintype.expect_equiv e.symm _ _ (fun _ => rfl), Fintype.expect_prod_type, expect_comm]
      refine expect_le univ_nonempty fun v _ => (le_of_eq ?_).trans (hgap k preSum (θ - sufSum v))
      simp only [← Fintype.expect_boole, ← expect_sub_distrib, mul_expect]
      refine expect_congr rfl fun u _ => ?_
      have he_lt (j : Fin (k + 1)) : e.symm (u, v) (j.castLE hk) = u j := by
        dsimp only [e, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
        simp only [Fin.val_castLE, j.isLt, ↓reduceDIte]
      have hsuf : (∑ i : Fin L, if k + 1 ≤ i.val then B i (e.symm (u, v) i) else 0) = sufSum v :=
        sum_congr rfl fun i _ => by
          dsimp only [e, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
          split_ifs <;> first | rfl | omega
      have htail : (∑ i : Fin L, if k ≤ i.val then B i (e.symm (u, v) i) else 0) =
          B ⟨k, hk⟩ (u (Fin.last k)) + sufSum v := by
        rw [← hsuf, ← he_lt (Fin.last k), ← add_sum_erase _ _ (mem_univ (⟨k, hk⟩ : Fin L)),
          ← add_sum_erase _ _ (mem_univ (⟨k, hk⟩ : Fin L))]
        simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self, zero_add]
        exact congrArg _ <| sum_congr rfl fun i hi => by
          have : i.val ≠ k := fun h => (mem_erase.mp hi).1 (Fin.ext h)
          split_ifs <;> first | rfl | omega
      simp only [quantHybrid,
        show (fun j : Fin k => e.symm (u, v) (j.castLE hkle)) = Fin.init u from
          funext fun j => he_lt j.castSucc,
        show (fun j : Fin (k + 1) => e.symm (u, v) (j.castLE hk)) = u from funext he_lt,
        htail, hsuf, ← add_assoc, quantTable, preSum, le_sub_iff_add_le]
  have h0 : (univ.filter fun x : Fin L → X => quantHybrid W round B 0 (Nat.zero_le L) x ≤ θ) =
      univ.filter fun x : Fin L → X => ∑ i, B i (x i) ≤ θ :=
    filter_congr fun x _ => by simp [quantHybrid, quantTable]
  have hL : (univ.filter fun x : Fin L → X => quantHybrid W round B L le_rfl x ≤ θ) =
      univ.filter fun x : Fin L → X => (sumROBP W round B θ).eval x = true :=
    filter_congr fun x _ => by
      rw [sumROBP_eval_iff]
      simp only [quantHybrid, Fin.castLE_rfl, id_eq]
      rw [sum_eq_zero fun (i : Fin L) _ => ite_eq_right (not_le.mpr i.isLt), add_zero]
  simpa only [h0, hL] using htel L le_rfl

private theorem dens_sandwich_gaps (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    ((dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ} : ℝ) -
      dens {x : Fin L → X | (upperSumROBP B θ W).eval x = true} ≤ (L : ℝ) / (W : ℝ)) ∧
    ((dens {x : Fin L → X | (lowerSumROBP B θ W).eval x = true} : ℝ) -
      dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ} ≤ (L : ℝ) / (W : ℝ)) := by
  constructor
  · have h := dens_sumROBP_gap_le W roundUpIdx B θ 1 fun _ g u =>
      dens_sub_round_le g hW u 1 (by linarith) le_rfl (fun x => roundUpIdx (quantiles g W) (g x))
        fun r hrl hru ω =>
          ⟨fun hle => (quantiles_mono g W <| le_of_not_gt fun hgt =>
            not_le_of_gt ((roundUpIdx_spec (le_quantiles_last g W ω)).2 _ hgt) hle).trans hrl,
           fun hge => hru.trans_le (hge.trans (roundUpIdx_spec (le_quantiles_last g W ω)).1)⟩
    change _ - (dens {x : Fin L → X | (sumROBP W roundUpIdx B θ).eval x = true} : ℝ) ≤ _
    linarith
  · have h := dens_sumROBP_gap_le W roundDownIdx B θ (-1) fun _ g u =>
      dens_sub_round_le g hW u (-1) le_rfl (by linarith)
        (fun x => roundDownIdx (quantiles g W) (g x))
        fun r hrl hru ω =>
          ⟨fun hle => ((roundDownIdx_spec (quantiles_zero_le g hW ω)).1.trans hle).trans hrl,
           fun hge => hru.trans_le <| quantiles_mono g W <| le_of_not_gt fun hgt =>
            not_le_of_gt ((roundDownIdx_spec (quantiles_zero_le g hW ω)).2 _ hgt) hge⟩
    change (dens {x : Fin L → X | (sumROBP W roundDownIdx B θ).eval x = true} : ℝ) - _ ≤ _
    linarith

/-- Total sandwich gap between `lowerSumROBP` and `upperSumROBP` is at most `2 * L / W`. -/
theorem dens_lowerSumROBP_sub_upperSumROBP_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | (lowerSumROBP B θ W).eval x = true} : ℝ) -
      dens {x : Fin L → X | (upperSumROBP B θ W).eval x = true} ≤ 2 * (L : ℝ) / (W : ℝ) := by
  obtain ⟨h1, h2⟩ := dens_sandwich_gaps B θ hW
  linarith [show 2 * (L : ℝ) / (W : ℝ) = (L : ℝ) / (W : ℝ) + (L : ℝ) / (W : ℝ) by ring]

/-- **Sandwiching ROBP transfer for additive real thresholds**: any generator `G` that `η`-fools
width-`(W + 1)` ROBPs of length `L` over `X` fools every threshold test `∑ i, B i (x i) ≤ θ`
(with arbitrary real `B i`) up to error `L / W + η`. -/
theorem abs_dens_sum_le_sub_of_robp_fool {Seed : Type*} [Fintype Seed]
    (G : Seed → Fin L → X) {W : ℕ} (hW : 1 ≤ W) {η : ℝ}
    (hG : ∀ P : ReadOnceProgram L (Fin (W + 1)) X,
      |(dens {s : Seed | P.eval (G s) = true} : ℝ) -
        dens {x : Fin L → X | P.eval x = true}| ≤ η)
    (B : Fin L → X → ℝ) (θ : ℝ) :
    |(dens {s : Seed | ∑ i, B i (G s i) ≤ θ} : ℝ) -
      dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ}| ≤ (L : ℝ) / (W : ℝ) + η := by
  classical
  have hle {P Q : Seed → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ s, P s → Q s) :
      (dens {s : Seed | P s} : ℝ) ≤ dens {s : Seed | Q s} := by
    exact_mod_cast dens_le_dens fun s hs => mem_filter.mpr ⟨mem_univ _, h s (mem_filter.mp hs).2⟩
  have hGU := abs_le.mp (hG (upperSumROBP B θ W))
  have hGL := abs_le.mp (hG (lowerSumROBP B θ W))
  obtain ⟨hgapU, hgapL⟩ := dens_sandwich_gaps B θ hW
  exact abs_le.mpr
    ⟨by linarith [hle fun s => sum_le_of_upperSumROBP_eval B θ W (G s)],
     by linarith [hle fun s => lowerSumROBP_eval_of_sum_le B θ hW (G s)]⟩

end InductiveLayers

end QuantileROBP

end Cslib.Circuits.Boolean.WeightedThreshold
