/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Matrix.Card
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `(h, c)`-Submatrix Rank Property Over Finite Fields

Defines `Cslib.BranchingPrograms.HasSubmatrixRankProperty` ([Grigoriev1976], [Abrahamson1991]),
proves `hasSubmatrixRankProperty_of_isTotallyRegular` (`(n / 2, 2)`, [Valiant1977], [Yesha1984]),
and establishes all-finite-field probabilistic existence `exists_hasSubmatrixRankProperty`
(`(n / 8, 5)` for all `n ≥ 24`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset _root_.Matrix
open scoped BigOperators

/-- Division-free `(h, c)`-submatrix rank property: removing at most `h` columns leaves every row
subset `E` with `E.card ≤ c * rank(A[E, U])` ([Grigoriev1976], [Abrahamson1991]). -/
def HasSubmatrixRankProperty {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (h c : ℕ) : Prop :=
  ∀ (E U : Finset (Fin n)), n - h ≤ U.card →
    E.card ≤ c * (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank

/-- Unfolding lemma for `HasSubmatrixRankProperty`. -/
theorem hasSubmatrixRankProperty_iff {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (h c : ℕ) :
    HasSubmatrixRankProperty A h c ↔
      ∀ (E U : Finset (Fin n)), n - h ≤ U.card →
        E.card ≤ c * (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank := by
  rfl

private theorem rank_submatrix_mono {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) {E₁ E₂ U₁ U₂ : Finset (Fin n)}
    (hE : E₁ ⊆ E₂) (hU : U₁ ⊆ U₂) :
    (A.submatrix (fun i : E₁ => i.val) (fun k : U₁ => k.val)).rank ≤
      (A.submatrix (fun i : E₂ => i.val) (fun k : U₂ => k.val)).rank :=
  Matrix.rank_submatrix_le_of_finite_width (A.submatrix (fun i : E₂ => i.val) (fun k : U₂ => k.val))
    (fun i : E₁ => ⟨i.val, hE i.property⟩) (fun k : U₁ => ⟨k.val, hU k.property⟩)

/-- Every totally regular `n × n` matrix satisfies `HasSubmatrixRankProperty (n / 2) 2`. -/
theorem hasSubmatrixRankProperty_of_isTotallyRegular {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsTotallyRegular) :
    HasSubmatrixRankProperty A (n / 2) 2 := by
  classical
  intro E U hU
  set r := min E.card U.card
  obtain ⟨E', hE'E, hE'c⟩ := Finset.exists_subset_card_eq (min_le_left E.card U.card)
  obtain ⟨U', hU'U, hU'c⟩ := Finset.exists_subset_card_eq (min_le_right E.card U.card)
  let eE : Fin r ≃ E' := (Fintype.equivFinOfCardEq ((Fintype.card_coe E').trans hE'c)).symm
  let eU : Fin r ≃ U' := (Fintype.equivFinOfCardEq ((Fintype.card_coe U').trans hU'c)).symm
  have hdet : (A.submatrix (fun i => (eE i).val) (fun k => (eU k).val)).det ≠ 0 :=
    hA r (fun i => (eE i).val) (fun k => (eU k).val)
      (Subtype.val_injective.comp eE.injective) (Subtype.val_injective.comp eU.injective)
  have hr_le : r ≤ (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank :=
    calc r = (A.submatrix (fun i => (eE i).val) (fun k => (eU k).val)).rank := by
          rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
      _ ≤ (A.submatrix (fun i : E' => i.val) (fun k : U' => k.val)).rank :=
          Matrix.rank_submatrix_le_of_finite_width
            (A.submatrix (fun i : E' => i.val) (fun k : U' => k.val)) eE eU
      _ ≤ (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank :=
          rank_submatrix_mono A hE'E hU'U
  have hEn : E.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ E
  have : E.card ≤ 2 * r := by omega
  exact this.trans (Nat.mul_le_mul_left 2 hr_le)

/-! ### All-finite-field probabilistic existence of `(n / 8, 5)`-rank matrices -/

private theorem card_matrix_rank_le {α β F : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Field F] [Fintype F] (k : ℕ) :
    (Finset.univ.filter fun M : Matrix α β F => M.rank ≤ k).card ≤
      (Fintype.card F) ^ (k * (Fintype.card α + Fintype.card β)) := by
  classical
  let mulPair : Matrix α (Fin k) F × Matrix (Fin k) β F → Matrix α β F := fun p => p.1 * p.2
  have hsub : (Finset.univ.filter fun M : Matrix α β F => M.rank ≤ k) ⊆
      Finset.univ.image mulPair := by
    intro M hM
    have hrk : Module.finrank F (LinearMap.range M.mulVecLin) ≤ k := by
      rw [Matrix.finrank_range_mulVecLin]
      exact (Finset.mem_filter.mp hM).2
    let d := Module.finrank F (LinearMap.range M.mulVecLin)
    let b := Module.finBasis F (LinearMap.range M.mulVecLin)
    have hcol (j : β) : M.col j ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, by
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    let L : Matrix α (Fin k) F := fun i l =>
      if h : l.val < d then (b ⟨l.val, h⟩).val i else 0
    let R : Matrix (Fin k) β F := fun l j =>
      if h : l.val < d then b.repr ⟨M.col j, hcol j⟩ ⟨l.val, h⟩ else 0
    refine Finset.mem_image.mpr ⟨(L, R), Finset.mem_univ _, Matrix.ext fun i j => ?_⟩
    have hsum := congrFun (congrArg Subtype.val (b.sum_repr ⟨M.col j, hcol j⟩)) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply] at hsum
    simp only [mulPair, Matrix.mul_apply]
    rw [← hsum]
    calc ∑ l : Fin k, L i l * R l j
        = ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < d), L i l * R l j :=
          (Finset.sum_filter_of_ne fun l _ hne => by
            by_contra h
            simp [L, h] at hne).symm
      _ = ∑ l : Fin d, b.repr ⟨M.col j, hcol j⟩ l * (b l).val i :=
          Finset.sum_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
            (fun l _ => ⟨Fin.castLE hrk l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
            (fun l hl => by
              have hlt : l.val < d := (Finset.mem_filter.mp hl).2
              simp [L, R, hlt, mul_comm])
  calc (Finset.univ.filter fun M : Matrix α β F => M.rank ≤ k).card
      ≤ (Finset.univ.image mulPair).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Matrix α (Fin k) F × Matrix (Fin k) β F)).card :=
        Finset.card_image_le
    _ = (Fintype.card F) ^ (k * (Fintype.card α + Fintype.card β)) := by
        rw [Finset.card_univ, Fintype.card_prod, Cslib.Matrix.card_eq_pow,
          Cslib.Matrix.card_eq_pow, Fintype.card_fin, ← pow_add]
        congr 1
        ring

private noncomputable def splitSubmatrixEquiv {F : Type*} {n : ℕ} (E U : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) F ≃
      Matrix E U F × ({p : Fin n × Fin n // ¬ (p.1 ∈ E ∧ p.2 ∈ U)} → F) :=
  open scoped Classical in
  { toFun := fun A => (A.submatrix Subtype.val Subtype.val, fun p => A p.val.1 p.val.2)
    invFun := fun ⟨M, g⟩ i j =>
      if h : i ∈ E ∧ j ∈ U then M ⟨i, h.1⟩ ⟨j, h.2⟩ else g ⟨(i, j), h⟩
    left_inv := fun A => Matrix.ext fun i j => by
      dsimp only
      split_ifs <;> rfl
    right_inv := fun ⟨M, g⟩ => Prod.ext
      (Matrix.ext fun i j => by
        change (if h : i.val ∈ E ∧ j.val ∈ U then M ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
          else g ⟨(i.val, j.val), h⟩) = M i j
        rw [dite_eq_left ⟨i.property, j.property⟩])
      (funext fun ⟨⟨i, j⟩, h⟩ => by simp [h]) }

private theorem card_submatrix_rank_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (E U : Finset (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
        (A.submatrix (fun i : E => i.val) (fun j : U => j.val)).rank ≤ k).card ≤
      (Fintype.card F) ^ (k * (E.card + U.card)) *
        (Fintype.card F) ^ (n * n - E.card * U.card) := by
  classical
  let outIdx := {p : Fin n × Fin n // ¬ (p.1 ∈ E ∧ p.2 ∈ U)}
  let low := Finset.univ.filter fun M : Matrix E U F => M.rank ≤ k
  have hout : Fintype.card outIdx = n * n - E.card * U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, ← Finset.card_product,
      ← Fintype.card_coe]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_product.symm)
  have hcard_eq :
      (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
          (A.submatrix (fun i : E => i.val) (fun j : U => j.val)).rank ≤ k).card =
        (low ×ˢ (Finset.univ : Finset (outIdx → F))).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr <| (splitSubmatrixEquiv (F := F) E U).subtypeEquiv fun A => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, low]
      rfl
  rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, hout]
  simpa [Fintype.card_coe] using
    Nat.mul_le_mul_right _ (card_matrix_rank_le (α := E) (β := U) (F := F) k)

private theorem card_submatrix_rank_div_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (E U : Finset (Fin n)) (k : ℕ) (hk : k * (E.card + U.card) ≤ E.card * U.card) :
    ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
        (A.submatrix (fun i : E => i.val) (fun j : U => j.val)).rank ≤ k).card : ℝ) /
      (Fintype.card F : ℝ) ^ (n * n) ≤
      (2 : ℝ) ^ (-((E.card * U.card - k * (E.card + U.card) : ℕ) : ℝ)) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set a := k * (E.card + U.card)
  set b := E.card * U.card
  have hbn : b ≤ n * n :=
    Nat.mul_le_mul (by simpa using E.card_le_univ) (by simpa using U.card_le_univ)
  have hden : (q : ℝ) ^ (n * n) = (q : ℝ) ^ (a + (n * n - b)) * (q : ℝ) ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  calc _ ≤ ((q : ℝ) ^ a * (q : ℝ) ^ (n * n - b)) / (q : ℝ) ^ (n * n) :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_submatrix_rank_le E U k) (by positivity)
    _ = ((q : ℝ) ^ (b - a))⁻¹ := by
        rw [← pow_add, hden, div_mul_eq_div_div, div_self (by positivity), one_div]
    _ ≤ (2 : ℝ) ^ (-((b - a : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        exact inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq2) _)

private theorem card_biUnion_div_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → Finset β) {D B : ℝ} (hD : 0 ≤ D)
    (hf : ∀ a ∈ S, ((f a).card : ℝ) / D ≤ B) :
    ((S.biUnion f).card : ℝ) / D ≤ (S.card : ℝ) * B := by
  calc ((S.biUnion f).card : ℝ) / D
      ≤ (∑ a ∈ S, ((f a).card : ℝ)) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) hD
    _ = ∑ a ∈ S, ((f a).card : ℝ) / D := Finset.sum_div ..
    _ ≤ ∑ _a ∈ S, B := Finset.sum_le_sum hf
    _ = (S.card : ℝ) * B := by simp

private theorem choose_div_eight_le_rpow (n : ℕ) :
    (n.choose (n / 8) : ℝ) ≤ (2 : ℝ) ^ (5 * (n : ℝ) / 8) := by
  have hsum : (n.choose (n / 8) : ℝ) ≤ ∑ j ∈ Finset.range (n / 8 + 1), (n.choose j : ℝ) :=
    Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have ht_le : ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast Nat.div_mul_le_self n 8
  have hbase : Real.exp 1 * 8 ≤ (2 : ℝ) ^ (5 : ℝ) := by
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    norm_num
    linarith
  calc (n.choose (n / 8) : ℝ)
      ≤ Real.exp ((n : ℝ) / 8) * (8 : ℝ) ^ (n / 8) :=
        hsum.trans (Cslib.sum_choose_le_exp_mul_pow n (n / 8) 8 (by norm_num))
    _ ≤ (Real.exp 1) ^ ((n : ℝ) / 8) * (8 : ℝ) ^ ((n : ℝ) / 8) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
    _ = (Real.exp 1 * 8) ^ ((n : ℝ) / 8) :=
        (Real.mul_rpow (Real.exp_pos 1).le (by norm_num)).symm
    _ ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ ((n : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (2 : ℝ) ^ (5 * (n : ℝ) / 8) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        ring

private theorem card_biUnion_powersetCard_div_le {α β : Type*} [DecidableEq β]
    {n : ℕ} (S : Finset α) (f : α → Finset (Fin n) → Finset β) {D B : ℝ} (hD : 0 ≤ D)
    (hB : 0 ≤ B)
    (hf : ∀ a ∈ S, ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - n / 8),
      ((f a U).card : ℝ) / D ≤ B) :
    ((S.biUnion fun a => ((Finset.univ : Finset (Fin n)).powersetCard (n - n / 8)).biUnion
        (f a)).card : ℝ) / D ≤
      (S.card : ℝ) * ((2 : ℝ) ^ (5 * (n : ℝ) / 8) * B) := by
  have h1 := card_biUnion_div_le S _ hD fun a ha =>
    card_biUnion_div_le ((Finset.univ : Finset (Fin n)).powersetCard (n - n / 8)) _ hD (hf a ha)
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_symm (Nat.div_le_self n 8)] at h1
  refine h1.trans ?_
  gcongr
  exact choose_div_eight_le_rpow n

private theorem seven_eighths_le_sub_div_eight (n : ℕ) :
    7 * (n : ℝ) / 8 ≤ ((n - n / 8 : ℕ) : ℝ) := by
  have ht_le : ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast Nat.div_mul_le_self n 8
  rw [Nat.cast_sub (Nat.div_le_self n 8)]
  linarith

private theorem pow4_lt_two_pow {m : ℕ} (hm : 24 ≤ m) : (2 * m) ^ 4 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 6 * m ^ 3 ≤ m ^ 4 := by
      rw [show m ^ 4 = m * m ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 12 * m ^ 2 ≤ 2 * m ^ 3 := by
      rw [show 2 * m ^ 3 = (2 * m) * m ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * m + 1 ≤ 6 * m ^ 2 := by nlinarith
    have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
    have hstep4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by omega
    calc (2 * (m + 1)) ^ 4 = 16 * (m + 1) ^ 4 := by ring
      _ ≤ 16 * (2 * m ^ 4) := Nat.mul_le_mul_left 16 hstep4
      _ = 2 * (2 * m) ^ 4 := by ring
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih two_pos
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private noncomputable def badRowSet (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) :=
  open scoped Classical in
  (Finset.univ : Finset (Fin n)).biUnion fun i =>
    ((Finset.univ : Finset (Fin n)).powersetCard (n - n / 8)).biUnion fun U =>
      Finset.univ.filter fun A =>
        (A.submatrix (fun a : ({i} : Finset (Fin n)) => a.val) (fun b : U => b.val)).rank ≤ 0

private noncomputable def badHighSet (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) :=
  open scoped Classical in
  ((Finset.univ : Finset (Finset (Fin n))).filter fun E => 5 ≤ E.card ∧ E.card ≤ n - n / 8).biUnion
    fun E =>
      ((Finset.univ : Finset (Fin n)).powersetCard (n - n / 8)).biUnion fun U =>
        Finset.univ.filter fun A =>
          (A.submatrix (fun a : E => a.val) (fun b : U => b.val)).rank ≤ (E.card - 1) / 4

private theorem card_badRowSet_div_lt {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 24 ≤ n) :
    ((badRowSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n) < 1 / 2 := by
  classical
  set s := n - n / 8
  have hbi : ((badRowSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n) ≤
      (n : ℝ) * ((2 : ℝ) ^ (5 * (n : ℝ) / 8) * (2 : ℝ) ^ (-(s : ℝ))) := by
    simpa [badRowSet, Fintype.card_fin] using
      card_biUnion_powersetCard_div_le (n := n) (Finset.univ : Finset (Fin n)) _ (by positivity)
        (by positivity) fun i _ U hU => by
          have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
          simpa [hUc] using card_submatrix_rank_div_le (F := F) {i} U 0 (by simp)
  have hstep : ((badRowSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n) ≤
      (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 4) := by
    have hs_ge := seven_eighths_le_sub_div_eight n
    calc _ ≤ (n : ℝ) * ((2 : ℝ) ^ (5 * (n : ℝ) / 8) * (2 : ℝ) ^ (-(s : ℝ))) := hbi
      _ = (n : ℝ) * (2 : ℝ) ^ (5 * (n : ℝ) / 8 - (s : ℝ)) := by
          rw [← Real.rpow_add two_pos, ← sub_eq_add_neg]
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 4) := by
          gcongr
          · norm_num
          · linarith
  refine hstep.trans_lt ?_
  have h4 : (2 * (n : ℝ)) ^ 4 < (2 : ℝ) ^ n := by exact_mod_cast pow4_lt_two_pow hn
  have h2n : 2 * (n : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by positivity) hge 4
    have hexp : (n : ℝ) / 4 * (4 : ℕ) = (n : ℝ) := by
      push_cast
      ring
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), hexp,
      Real.rpow_natCast] at hpow
    linarith
  rw [neg_div, Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) two_pos]
  linarith

private theorem card_badHighSet_div_lt {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 24 ≤ n) :
    ((badHighSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n) < 1 / 4 := by
  classical
  set s := n - n / 8
  have hbi := card_biUnion_powersetCard_div_le (n := n)
    ((Finset.univ : Finset (Finset (Fin n))).filter fun E => 5 ≤ E.card ∧ E.card ≤ s)
    (fun E U => Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
      (A.submatrix (fun a : E => a.val) (fun b : U => b.val)).rank ≤ (E.card - 1) / 4)
    (D := (Fintype.card F : ℝ) ^ (n * n)) (B := (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)))
    (by positivity) (by positivity) fun E hE U hU => by
      have ⟨hE5, hEs⟩ := (Finset.mem_filter.mp hE).2
      have hUs : U.card = s := (Finset.mem_powersetCard.mp hU).2
      set r := E.card
      set k := (r - 1) / 4
      have h4k : 4 * k ≤ r := by omega
      have h2diff : r * s ≤ 2 * (r * s - k * (r + s)) := by
        have : 2 * (k * (r + s)) ≤ r * s := by nlinarith
        omega
      have hk_le : k * (E.card + U.card) ≤ E.card * U.card := by
        rw [hUs]
        nlinarith
      refine (card_submatrix_rank_div_le E U k hk_le).trans ?_
      rw [hUs]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      cast_nlinarith [seven_eighths_le_sub_div_eight n]
  have hEcnt :
      (((Finset.univ : Finset (Finset (Fin n))).filter fun E => 5 ≤ E.card ∧ E.card ≤ s).card :
        ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Finset.card_filter_le _ _).trans
      (by simp [Fintype.card_finset, Fintype.card_fin])
  calc ((badHighSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n)
      ≤ (2 : ℝ) ^ (n : ℝ) * ((2 : ℝ) ^ (5 * (n : ℝ) / 8) * (2 : ℝ) ^ (-(35 * (n : ℝ) / 16))) :=
        hbi.trans (mul_le_mul_of_nonneg_right hEcnt (by positivity))
    _ = (2 : ℝ) ^ (-(9 * (n : ℝ) / 16)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
    _ < (2 : ℝ) ^ (-(2 : ℝ)) := by
        apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        cast_linarith
    _ = 1 / 4 := by norm_num

private theorem hasSubmatrixRankProperty_of_notMem_bad {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 24 ≤ n) {A : Matrix (Fin n) (Fin n) F}
    (hnotRow : A ∉ badRowSet n F) (hnotHigh : A ∉ badHighSet n F) :
    HasSubmatrixRankProperty A (n / 8) 5 := by
  classical
  set s := n - n / 8
  intro E U hU
  obtain ⟨U', hU'U, hU'c⟩ := Finset.exists_subset_card_eq hU
  have hhigh (E' : Finset (Fin n)) (h5 : 5 ≤ E'.card) (hs : E'.card ≤ s) :
      (E'.card - 1) / 4 <
        (A.submatrix (fun a : E' => a.val) (fun b : U' => b.val)).rank := by
    by_contra hle
    push Not at hle
    exact hnotHigh <| Finset.mem_biUnion.mpr
      ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5, hs⟩,
        Finset.mem_biUnion.mpr
          ⟨U', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'c⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩⟩
  by_cases hE0 : E.card = 0
  · omega
  · by_cases hE4 : E.card ≤ 4
    · obtain ⟨i, hiE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
      have hpos : 1 ≤ (A.submatrix (fun a : ({i} : Finset (Fin n)) => a.val)
          (fun b : U' => b.val)).rank := by
        by_contra h0
        exact hnotRow <| Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨U', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'c⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩⟩
      have := hpos.trans (rank_submatrix_mono A (Finset.singleton_subset_iff.mpr hiE) hU'U)
      omega
    · by_cases hEs : E.card ≤ s
      · have := (hhigh E (by omega) hEs).trans_le (rank_submatrix_mono A (subset_refl E) hU'U)
        omega
      · obtain ⟨E', hE'E, hE'c⟩ := Finset.exists_subset_card_eq (by omega : s ≤ E.card)
        have := (hhigh E' (by omega) (by omega)).trans_le (rank_submatrix_mono A hE'E hU'U)
        have hEn : E.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ E
        omega

/-- **All-finite-field existence of `(n / 8, 5)`-rank matrices**
([Grigoriev1976], [Abrahamson1991]): holds for every finite field `F` (including `ZMod 2`) and
every `n ≥ 24`. -/
theorem exists_hasSubmatrixRankProperty {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 24 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F, HasSubmatrixRankProperty A (n / 8) 5 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (n * n) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
    positivity
  let totalBad := badRowSet n F ∪ badHighSet n F
  have hfrac : (totalBad.card : ℝ) / (q : ℝ) ^ (n * n) < 1 :=
    calc (totalBad.card : ℝ) / (q : ℝ) ^ (n * n)
        ≤ ((badRowSet n F).card : ℝ) / (q : ℝ) ^ (n * n) +
            ((badHighSet n F).card : ℝ) / (q : ℝ) ^ (n * n) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Finset.card_union_le (badRowSet n F) (badHighSet n F)) hden_pos.le
      _ < 1 / 2 + 1 / 4 := add_lt_add (card_badRowSet_div_lt hn) (card_badHighSet_div_lt hn)
      _ < 1 := by norm_num
  have hnat_lt : totalBad.card < (Finset.univ : Finset (Matrix (Fin n) (Fin n) F)).card := by
    have hreal : (totalBad.card : ℝ) < (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
      rw [Cslib.Matrix.card_eq_pow (α := Fin n) (β := Fin n) (R := F), Fintype.card_fin]
      push_cast
      exact (div_lt_one hden_pos).mp hfrac
    rw [Finset.card_univ]
    exact_mod_cast hreal
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat_lt
  exact ⟨A, hasSubmatrixRankProperty_of_notMem_bad hn
    (fun h => hA (Finset.mem_union_left _ h)) (fun h => hA (Finset.mem_union_right _ h))⟩

end Cslib.BranchingPrograms
