/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ConstrainedMCA
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Tactic.Positivity

/-!
# List-Decoding-Regime Affine-Subspace MCA Past `δ/2` via Puncturing Invariance

Proves Theorem 6 (`affineSubspace_mca_listDecoding`): across the entire cubic regime
`(1 - e/n)^3 > 1 - d/n`—including strictly past the unique-decoding radius `δ/2` whenever
`δ > 3 - √5`—for every `m ≥ 1`, every linear code `C` with `d ≤ minDist C` over a finite field `F`
satisfies `m`-dimensional affine-subspace Mutual Correlated Agreement with exception fraction at
most `(∑_{t < m} L^t) * (curveMcaBound n d 1 1 (n - e) + 1) / |F|`, where
`L = max 1 ⌊johnsonListBound n d e⌋₊`.

The proof proceeds by induction on `m`, combining Markov averaging across 1D slices, the
alphabet-independent interleaved Johnson list bound (`interleaved_johnson_list_bound`), and
puncturing invariance (`Cslib.Code.punctureLinear` + `puncturing_params_mono`).

## Main results

* `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_listDecoding`: list-decoding-regime
  affine-subspace Mutual Correlated Agreement across all `(1 - e/n)^3 > 1 - d/n`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Difference of two affine evaluations equals the homogeneous evaluation on the difference. -/
private lemma affineEval_sub_zero {F ι : Type*} [Field F] {m : ℕ}
    (u₀ : ι → F) (u : Fin m → ι → F) (x y : Fin m → F) :
    affineEval 0 u (x - y) = affineEval u₀ u x - affineEval u₀ u y := by
  ext i
  simp only [affineEval, Pi.zero_apply, zero_add, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Puncturing a linear code `C` of minimum distance at least `d` at strictly fewer than `d`
coordinates `E` is injective on `C`. -/
private lemma punctureLinear_injOn {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ} (E : Finset ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) (hEd : E.card < d)
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : LinearMap.funLeft F F (Subtype.val : {i : ι // i ∉ E} → ι) c₁ =
      LinearMap.funLeft F F (Subtype.val : {i : ι // i ∉ E} → ι) c₂) :
    c₁ = c₂ := by_contra fun hne => by
  have hd_le := le_hammingDist_zero_of_le_minDist hmin (C.sub_mem hc₁ hc₂) (sub_ne_zero.2 hne)
  have hle : hammingDist (c₁ - c₂) 0 ≤ E.card :=
    Finset.card_le_card fun i hi => by_contra fun hiE =>
      (sub_ne_zero.1 (Finset.mem_filter.1 hi).2) (congrFun heq ⟨i, hiE⟩)
  omega

/-- Puncturing a linear code `C` at a set `E` of coordinates lowers its minimum distance by at
most `E.card`. -/
private lemma minDist_punctureLinear_sub {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι] {C : Submodule F (ι → F)} {d : ℕ} (E : Finset ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    ((d - E.card : ℕ) : ℕ∞) ≤
      minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
        Set ({i : ι // i ∉ E} → F)) := by
  classical
  have hle := hmin.trans (coe_punctureLinear C _ ▸ minDist_le_minDist_puncture_add (C : Set (ι → F))
    (Subtype.val : {i : ι // i ∉ E} → ι))
  rw [show Finset.univ \ Finset.univ.image (Subtype.val : {i : ι // i ∉ E} → ι) = E from
    Finset.ext fun i => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, Subtype.exists,
        not_exists]
      exact ⟨fun h => by_contra fun hi => h i hi rfl, fun hi _ hx hxi => hx (hxi ▸ hi)⟩] at hle
  cases hm : minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
      Set ({i : ι // i ∉ E} → F)) with
  | top => exact le_top
  | coe m =>
    rw [hm, ← Nat.cast_add, Nat.cast_le] at hle
    exact Nat.cast_le.2 (by omega)

/-- Slicing cardinality identity for `S ⊆ (Fin (k + 1) → F)` along the last coordinate via
`Fin.snoc`. -/
private lemma card_eq_sum_snoc_slice {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (S : Finset (Fin (k + 1) → F)) :
    S.card = ∑ xbar : Fin k → F, (Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card :=
  card_eq_sum_equiv_slice
    ⟨fun p => Fin.snoc p.1 p.2, fun x => (Fin.init x, x (Fin.last k)),
      fun ⟨_, _⟩ => by simp, Fin.snoc_init_self⟩ S

/-- Markov slicing bound on `F ^ (k + 1)`: splitting last-coordinate slices of `S` at threshold
`M ≥ 0` bounds `|S| / |F| ^ (k + 1)` by `M / |F| + |Heavy| / |F| ^ k`. -/
private lemma heavy_slice_markov_bound {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {k : ℕ}
    (S : Finset (Fin (k + 1) → F)) {M : ℝ} (hM : 0 ≤ M) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
      M / (Fintype.card F : ℝ) +
        ((Finset.univ.filter (fun xbar : Fin k → F =>
          M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) /
          (Fintype.card F : ℝ) ^ k := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
  have hsum_ub := sum_filter_split_le_card_mul (Finset.univ : Finset (Fin k → F))
    (fun xbar => ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))
    (q : ℝ) M (fun _ _ => Nat.cast_le.2 (Finset.card_le_univ _)) hM
  rw [show (∑ xbar : Fin k → F,
        ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ)) =
      (S.card : ℝ) by exact_mod_cast (card_eq_sum_snoc_slice S).symm,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hsum_ub
  rw [div_le_iff₀ (pow_pos hq_pos (k + 1)), add_mul, pow_succ, mul_left_comm (M / q),
    div_mul_cancel₀ _ hq_pos.ne', ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq_pos k).ne']
  linarith

/-- One-dimensional base case (`m = 1`) of list-decoding affine-subspace MCA, reducing to
`unweighted_mca_line_beyond_unique`. -/
private lemma affineSubspace_mca_dim_one
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin 1 → ι → F) (S : Finset (Fin 1 → F))
    (hS : ∀ x ∈ S, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e ∧
      ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ≤
      (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let S₁ : Finset F := S.image (· 0)
  have hS₁_card : S₁.card = S.card :=
    Finset.card_image_of_injective S fun _ _ h => funext fun j => Subsingleton.elim j 0 ▸ h
  let u_line : Fin 2 → ι → F := fun j => if j = 0 then u₀ else u 0
  have hline_le := unweighted_mca_line_beyond_unique hn hd hdn he hmin hη u_line S₁ fun _ hβ => by
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hβ
    obtain ⟨c, hcC, hdist, hunexp⟩ := hS x hxS
    have hev_eq : curveEval u_line (x 0) = affineEval u₀ u x := funext fun _ => by
      simp [curveEval, Fin.sum_univ_two, affineEval, u_line]
    refine ⟨c, hcC, hev_eq.symm ▸ hdist, fun v hv => ?_⟩
    have hveq : curveEval v (x 0) = affineEval (v 0) (fun _ => v 1) x := funext fun _ => by
      simp [curveEval, Fin.sum_univ_two, affineEval]
    refine hveq ▸ hunexp (v 0) (fun _ => v 1) ⟨hv.1 0, fun _ => hv.1 1,
      (Finset.card_le_card fun _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with h0 | ⟨j, hj⟩
        · exact ⟨0, by simpa only [u_line, ↓reduceIte] using h0⟩
        · exact ⟨1, by
            simpa only [u_line, one_ne_zero, ↓reduceIte, Subsingleton.elim j 0] using hj⟩).trans
        hv.2⟩
  linarith [show (S₁.card : ℝ) = S.card by exact_mod_cast hS₁_card]

/-- Heavy 1D fiber witness: if the last-coordinate slice of `S` above `xbar` has size strictly
greater than `curveMcaBound n d 1 1 (n - e)`, then the fiber line admits a correlated codeword
pair `(v_bar, w_bar)` matching some witness `c_wit (Fin.snoc xbar α)`. -/
private lemma heavy_slice_correl_line
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e k : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin (k + 2) → ι → F)
    (S : Finset (Fin (k + 2) → F))
    (c_wit : ∀ x ∈ S, ι → F)
    (hc_mem : ∀ x (hx : x ∈ S), c_wit x hx ∈ C)
    (hc_dist : ∀ x (hx : x ∈ S), hammingDist (affineEval u₀ u x) (c_wit x hx) ≤ e)
    (xbar : Fin (k + 1) → F)
    (hgt : curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) <
      ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ)) :
    ∃ (v_bar w_bar : ι → F) (α : F) (hα : Fin.snoc xbar α ∈ S),
      v_bar ∈ C ∧ w_bar ∈ C ∧
      (Finset.univ.filter (fun i : ι =>
        affineEval u₀ (fun j => u j.castSucc) xbar i ≠ v_bar i ∨
          u (Fin.last (k + 1)) i ≠ w_bar i)).card ≤ e ∧
      c_wit (Fin.snoc xbar α) hα = fun i => v_bar i + α * w_bar i := by
  classical
  let g : Fin 2 → ι → F := fun j =>
    if j = 0 then affineEval u₀ (fun l => u l.castSucc) xbar else u (Fin.last (k + 1))
  have hg_eval (α : F) : curveEval g α = affineEval u₀ u (Fin.snoc xbar α) := funext fun _ => by
    simp [curveEval, g, affineEval, Fin.sum_univ_castSucc]
    ring
  by_contra! hno
  have hle := unweighted_mca_line_beyond_unique hn hd hdn he hmin hη g
    (Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)) fun α hα => by
      have hαS : Fin.snoc xbar α ∈ S := (Finset.mem_filter.1 hα).2
      refine ⟨c_wit _ hαS, hc_mem _ hαS, (hg_eval α).symm ▸ hc_dist _ hαS, fun v hv => ?_⟩
      have hveq : curveEval v α = fun i => v 0 i + α * v 1 i := funext fun _ => by
        simp [curveEval, Fin.sum_univ_two]
      exact hveq ▸ hno (v 0) (v 1) α hαS (hv.1 0) (hv.1 1)
        ((Finset.card_le_card fun _ hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with h0 | h1
          · exact ⟨0, by simpa only [g, ↓reduceIte] using h0⟩
          · exact ⟨1, by simpa only [g, one_ne_zero, ↓reduceIte] using h1⟩).trans hv.2)
  linarith

/-- Johnson list-size bound for the set of slope codewords `w ∈ C` within Hamming distance `e` of
a single target word `u_last`. -/
private lemma card_slope_list_le_johnson
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u_last : ι → F) (W_list : Finset (ι → F))
    (hW : ∀ w ∈ W_list, w ∈ C ∧ (Finset.univ.filter (fun i : ι => u_last i ≠ w i)).card ≤ e) :
    W_list.card ≤ max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) := by
  classical
  have hJ := interleaved_johnson_list_bound hn hd hdn he hmin (sq_gap_of_cubic_gap hn hη)
    (fun _ : Fin 1 => u_last) (W_list.image fun w _ => w) fun _ hv => by
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨fun _ => (hW w hwW).1, (Finset.card_le_card fun _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.choose_spec).trans (hW w hwW).2⟩
  rw [Finset.card_image_of_injective _ fun _ _ h => congrFun h 0] at hJ
  exact (Nat.le_floor hJ).trans (le_max_right 1 _)

/-- Zero-distance (`e = 0`) affine-subspace MCA: any set `H` of points `x ∈ F^(k + 1)` admitting an
unexplained exact codeword `affineEval u₀ u x ∈ C` lies in a proper coset and therefore has
cardinality at most `|F| ^ k`. -/
private lemma affineSubspace_mca_dist_zero
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {k : ℕ}
    (u₀ : ι → F) (u : Fin (k + 1) → ι → F) (H : Finset (Fin (k + 1) → F))
    (hH : ∀ x ∈ H, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ 0 ∧
      ∀ v₀ v, IsAffineCorrAgree C 0 u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    H.card ≤ (Fintype.card F) ^ k := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | ⟨xb0, hxb0⟩
  · exact Nat.zero_le _
  obtain ⟨c0, hc0C, hc0d, hc0unexp⟩ := hH xb0 hxb0
  rw [Nat.le_zero, hammingDist_eq_zero] at hc0d
  have hW0_ne_top : affineEvalSubmodule C u ∅ ≠ ⊤ := fun htop => by
    obtain ⟨v₀, v, haff, heq⟩ := isAffineCorrAgree_of_evalSubspace_top hc0C
      (fun i _ => congrFun hc0d i) htop
    rw [Finset.card_empty] at haff
    exact hc0unexp v₀ v haff <| by
      rw [show v₀ = u₀ from funext fun i => (heq i (Finset.notMem_empty i)).1,
        show v = u from funext fun j => funext fun i => (heq i (Finset.notMem_empty i)).2 j, hc0d]
  have hcard_le := card_proper_submodule_le (Nat.succ_pos k) _ hW0_ne_top (H.image (· - xb0))
    fun _ hy => by
      obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨cx, hcxC, hcxd, _⟩ := hH x hxH
      rw [Nat.le_zero, hammingDist_eq_zero] at hcxd
      rw [mem_affineEvalSubmodule_empty_iff, affineEval_sub_zero u₀ u x xb0, hcxd, hc0d]
      exact C.sub_mem hcxC hc0C
  simpa only [Finset.card_image_of_injective _ fun _ _ h => sub_left_inj.1 h,
    Nat.succ_sub_one] using hcard_le

/-- Puncturing lift: given a fixed slope `w0 ∈ C` with error support `E0 = {i | u_last i ≠ w0 i}`
of size `≤ e < d`, any point `xbar` with an unexplained witness `v_bar + α • w0` yields an
unexplained witness `res v_bar` in the punctured code `punctureLinear C Subtype.val` at radius
`e - E0.card`. -/
private lemma puncture_unexplained_lift
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    {C : Submodule F (ι → F)} {d e k : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (u₀ : ι → F) (u : Fin (k + 2) → ι → F)
    (w0 v_bar : ι → F) (hw0C : w0 ∈ C) (hv_bar_mem : v_bar ∈ C)
    (xbar : Fin (k + 1) → F) (α : F)
    (hE0_lt_d : (Finset.univ.filter (fun i : ι => u (Fin.last (k + 1)) i ≠ w0 i)).card < d)
    (hbar_dis : (Finset.univ.filter (fun i : ι =>
      affineEval u₀ (fun j => u j.castSucc) xbar i ≠ v_bar i ∨
        u (Fin.last (k + 1)) i ≠ w0 i)).card ≤ e)
    (hunexp : ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v →
      (fun i => v_bar i + α * w0 i) ≠ affineEval v₀ v (Fin.snoc xbar α)) :
    let E0 := Finset.univ.filter (fun i : ι => u (Fin.last (k + 1)) i ≠ w0 i)
    let res : (ι → F) →ₗ[F] ({i : ι // i ∉ E0} → F) := LinearMap.funLeft F F Subtype.val
    let C' := punctureLinear C (Subtype.val : {i : ι // i ∉ E0} → ι)
    ∃ c' ∈ C',
      hammingDist (affineEval (res u₀) (fun j => res (u j.castSucc)) xbar) c' ≤ e - E0.card ∧
      ∀ v₀' v', IsAffineCorrAgree C' (e - E0.card) (res u₀) (fun j => res (u j.castSucc)) v₀' v' →
        c' ≠ affineEval v₀' v' xbar := by
  classical
  intro E0 res C'
  let u_pre : Fin (k + 1) → ι → F := fun j => u j.castSucc
  refine ⟨res v_bar, mem_punctureLinear.2 ⟨v_bar, hv_bar_mem, rfl⟩, ?_, ?_⟩
  · have hle_tot := Finset.card_le_card (show E0 ∪ Finset.univ.filter (fun i : ι =>
        i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar i) ⊆
        Finset.univ.filter (fun i : ι =>
          affineEval u₀ u_pre xbar i ≠ v_bar i ∨ u (Fin.last (k + 1)) i ≠ w0 i) from fun _ hi =>
      (Finset.mem_union.1 hi).elim
        (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.1 h).2⟩)
        (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.1 h).2.2⟩))
    have hbij : hammingDist (affineEval (res u₀) (fun j => res (u j.castSucc)) xbar) (res v_bar) =
        (Finset.univ.filter (fun i : ι => i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar i)).card :=
      Finset.card_bij (fun (i : {i : ι // i ∉ E0}) _ => i.val)
        (fun i hi =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, i.property, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.1 hi).2.1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.2⟩, rfl⟩)
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_left.2 fun _ hiE hi2 => (Finset.mem_filter.1 hi2).2.1 hiE),
      ← hbij] at hle_tot
    exact Nat.le_sub_of_add_le' (hle_tot.trans hbar_dis)
  · intro v₀' v' hv' hceq'
    obtain ⟨v₀_lift, hv₀C, rfl⟩ := mem_punctureLinear.1 hv'.1
    choose v_pre_lift hv_preC hv_pre_eq using fun j => mem_punctureLinear.1 (hv'.2.1 j)
    let v_full : Fin (k + 2) → ι → F := Fin.snoc v_pre_lift w0
    have hcorr_full : IsAffineCorrAgree C e u₀ u v₀_lift v_full := by
      refine ⟨hv₀C, fun j => Fin.lastCases (by simpa [v_full] using hw0C)
        (fun j' => by simpa [v_full] using hv_preC j') j, ?_⟩
      let D' := Finset.univ.filter (fun i : {i : ι // i ∉ E0} =>
        res u₀ i ≠ res v₀_lift i ∨ ∃ j : Fin (k + 1), res (u_pre j) i ≠ v' j i)
      have hsub : Finset.univ.filter (fun i : ι => u₀ i ≠ v₀_lift i ∨ ∃ j, u j i ≠ v_full j i) ⊆
          E0 ∪ D'.image Subtype.val := fun i hi => by
        by_cases hiE : i ∈ E0
        · exact Finset.mem_union_left _ hiE
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨i, hiE⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hi).2.imp_right fun ⟨j, hj⟩ =>
                Fin.lastCases (fun hlast => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    by simpa [v_full] using hlast⟩) hiE)
                  (fun j' hj' => ⟨j', by
                    rw [← congrFun (hv_pre_eq j') ⟨i, hiE⟩]
                    simpa only [res, u_pre, v_full, LinearMap.funLeft_apply, Function.comp_apply,
                      Fin.snoc_castSucc] using hj'⟩) j hj⟩, rfl⟩)
      have hE0_le : E0.card ≤ e := (Finset.card_le_card fun _ hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.1 hi).2⟩).trans hbar_dis
      exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
        (Nat.add_le_add_left (Finset.card_image_le.trans hv'.2.2) _).trans_eq
          (Nat.add_sub_of_le hE0_le)
    have hvbar_eq : v_bar = affineEval v₀_lift v_pre_lift xbar :=
      punctureLinear_injOn E0 hmin hE0_lt_d hv_bar_mem
        (affineEval_mem_of_mem hv₀C hv_preC xbar) <| hceq'.trans <| funext fun i' => by
          simpa only [affineEval, LinearMap.funLeft_apply, Function.comp_apply] using
            congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
              congrArg (xbar j * ·) (congrFun (hv_pre_eq j) i').symm)
    exact hunexp v₀_lift v_full hcorr_full <| funext fun _ => by
      simp only [hvbar_eq, affineEval, v_full, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      ring

/-- Inductive fiber bound for a fixed error set `E0`: bounds the fraction of points `xbar ∈ Hw`
with unexplained punctured witnesses by `G_sum * (M_line + 1) / |F|`, handling both the `|E0| = e`
zero-distance case and the `|E0| < e` punctured inductive step. -/
private lemma puncture_fiber_bound.{u_F, u_ι}
    {F : Type u_F} {ι : Type u_ι} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    {C : Submodule F (ι → F)} {d e k : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin (k + 2) → ι → F)
    (E0 : Finset ι) (hE0_le : E0.card ≤ e)
    (Hw : Finset (Fin (k + 1) → F))
    (hHw_unexp : ∀ xbar ∈ Hw,
      let res : (ι → F) →ₗ[F] ({i : ι // i ∉ E0} → F) := LinearMap.funLeft F F Subtype.val
      let C' := punctureLinear C (Subtype.val : {i : ι // i ∉ E0} → ι)
      ∃ c' ∈ C',
        hammingDist (affineEval (res u₀) (fun j => res (u j.castSucc)) xbar) c' ≤ e - E0.card ∧
        ∀ v₀' v', IsAffineCorrAgree C' (e - E0.card) (res u₀) (fun j => res (u j.castSucc))
          v₀' v' → c' ≠ affineEval v₀' v' xbar)
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {C' : Submodule F (ι' → F)} {d' e' : ℕ},
      0 < Fintype.card ι' → 0 < d' → d' ≤ Fintype.card ι' → e' ≤ Fintype.card ι' →
      (d' : ℕ∞) ≤ minDist (C' : Set (ι' → F)) →
      0 < (1 - (e' : ℝ) / Fintype.card ι') ^ 3 - (1 - (d' : ℝ) / Fintype.card ι') →
      ∀ (u₀' : ι' → F) (u' : Fin (k + 1) → ι' → F) (S' : Finset (Fin (k + 1) → F)),
        (∀ x ∈ S', ∃ c' ∈ C', hammingDist (affineEval u₀' u' x) c' ≤ e' ∧
          ∀ v₀' v', IsAffineCorrAgree C' e' u₀' u' v₀' v' → c' ≠ affineEval v₀' v' x) →
        (S'.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
          (∑ t ∈ Finset.range (k + 1),
            ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι') d' e')) : ℕ) : ℝ) ^ t) *
            (curveMcaBound (Fintype.card ι') d' 1 1 (Fintype.card ι' - e') + 1) /
            (Fintype.card F : ℝ)) :
    (Hw.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
      (∑ t ∈ Finset.range (k + 1),
        ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) : ℕ) : ℝ) ^ t) *
        (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card F
  set M_line := curveMcaBound n d 1 1 (n - e)
  set L_nat : ℕ := max 1 (Nat.floor (johnsonListBound n d e))
  set G_sum : ℝ := ∑ t ∈ Finset.range (k + 1), (L_nat : ℝ) ^ t
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
  have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he hη
  have hGsum_nn : 0 ≤ G_sum := Finset.sum_nonneg fun _ _ => by positivity
  let res : (ι → F) →ₗ[F] ({i : ι // i ∉ E0} → F) := LinearMap.funLeft F F Subtype.val
  by_cases hE0_eq : E0.card = e
  · have hcard_le : Hw.card ≤ q ^ k := affineSubspace_mca_dist_zero (res u₀)
      (fun j => res (u j.castSucc)) Hw (by simpa only [hE0_eq, Nat.sub_self] using hHw_unexp)
    have hGsum_ge1 : (1 : ℝ) ≤ G_sum := (pow_zero (L_nat : ℝ)).symm ▸
      Finset.single_le_sum (f := fun t => (L_nat : ℝ) ^ t) (fun _ _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos k))
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)).trans <|
      (show (q : ℝ) ^ k / (q : ℝ) ^ (k + 1) = 1 / q by
        rw [pow_succ]
        field_simp [hq_pos.ne', (pow_pos hq_pos k).ne']).trans_le <|
        div_le_div_of_nonneg_right (by nlinarith) hq_pos.le
  · have hn'_eq : Fintype.card {i : ι // i ∉ E0} = n - E0.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    obtain ⟨hn'_pos, hd'_pos, hdn', hen', hη_mono, hM_mono, hJ_mono⟩ :=
      puncturing_params_mono hn hd hdn he hE0_le (by have := lt_of_cubic_gap hn he hη; omega) hη
    have hIH := ih (ι' := {i : ι // i ∉ E0}) (C' := punctureLinear C Subtype.val)
      (d' := d - E0.card) (e' := e - E0.card) (hn'_eq.symm ▸ hn'_pos) hd'_pos
      (hn'_eq.symm ▸ hdn') (hn'_eq.symm ▸ hen') (minDist_punctureLinear_sub E0 hmin)
      (hn'_eq.symm ▸ hη.trans_le hη_mono) (res u₀) (fun j => res (u j.castSucc)) Hw hHw_unexp
    rw [hn'_eq] at hIH
    refine hIH.trans (div_le_div_of_nonneg_right (mul_le_mul
      (Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.2 (max_le_max_left 1 (Nat.floor_mono hJ_mono))) t)
      (by linarith) (by linarith [curveMcaBound_line_nonneg hn'_pos hen' (hη.trans_le hη_mono)])
      hGsum_nn) hq_pos.le)

/-- **Theorem 6 (List-Decoding-Regime Affine-Subspace MCA Past `δ/2` via Puncturing Invariance).**
Over any finite field `F`, for every linear code `C` with `d ≤ minDist C`, every dimension `m ≥ 1`,
and every `e ≤ n` across the full regime `(1 - e/n)^3 > 1 - d/n` (including `e ≥ d/2` whenever
`d/n > 3 - √5`), the fraction of `x ∈ F^m` admitting an unexplained close codeword satisfies
`|S| / |F|^m ≤ (∑_{t < m} L^t) * (curveMcaBound n d 1 1 (n - e) + 1) / |F|`, where
`L = max 1 ⌊johnsonListBound n d e⌋₊`. -/
theorem affineSubspace_mca_listDecoding
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e m : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hm : 1 ≤ m) (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin m → ι → F)
    (S : Finset (Fin m → F))
    (hS : ∀ x ∈ S, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e ∧
      ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ m ≤
      (∑ t ∈ Finset.range m,
        ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) : ℕ) : ℝ) ^ t) *
        (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k generalizing ι C d e with
  | zero =>
    simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
      using affineSubspace_mca_dim_one hn hd hdn he hmin hη u₀ u S hS
  | succ k ih =>
    set n := Fintype.card ι
    set q := Fintype.card F
    set M_line := curveMcaBound n d 1 1 (n - e)
    set L_nat : ℕ := max 1 (Nat.floor (johnsonListBound n d e))
    set G_sum : ℝ := ∑ t ∈ Finset.range (k + 1), (L_nat : ℝ) ^ t
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
    have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he hη
    rw [show ∑ t ∈ Finset.range (k + 2), (L_nat : ℝ) ^ t = 1 + (L_nat : ℝ) * G_sum by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ => pow_succ' _ _)]
    choose c_wit hc_mem hc_dist hc_unexp using hS
    let Heavy : Finset (Fin (k + 1) → F) := Finset.univ.filter fun xbar =>
      M_line < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ)
    have hmarkov := heavy_slice_markov_bound S hM_nonneg
    choose v_bar w_bar α_wit hαS hv_bar_mem hw_bar_mem hbar_dis hc_eq using
      fun xbar (hxbar : xbar ∈ Heavy) => heavy_slice_correl_line hn hd hdn he hmin hη u₀ u S
        c_wit hc_mem hc_dist xbar (Finset.mem_filter.1 hxbar).2
    have hE_le (xbar : Fin (k + 1) → F) (hx : xbar ∈ Heavy) :
        (Finset.univ.filter (fun i => u (Fin.last (k + 1)) i ≠ w_bar xbar hx i)).card ≤ e :=
      (Finset.card_le_card fun _ hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.1 hi).2⟩).trans
        (hbar_dis xbar hx)
    let W_list : Finset (ι → F) := Heavy.attach.image (fun p => w_bar p.val p.property)
    have hW_card_le : W_list.card ≤ L_nat :=
      card_slope_list_le_johnson hn hd hdn he hmin hη (u (Fin.last (k + 1))) W_list fun _ hw => by
        obtain ⟨⟨xbar, hxbar⟩, _, rfl⟩ := Finset.mem_image.1 hw
        exact ⟨hw_bar_mem xbar hxbar, hE_le xbar hxbar⟩
    have hHeavy_le :
        (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1) ≤ (L_nat : ℝ) * (G_sum * (M_line + 1) / q) := by
      have hnat : Heavy.card ≤ ∑ wstar ∈ W_list,
          (Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card :=
        Finset.card_le_sum_card fun xbar hxbar =>
          ⟨w_bar xbar hxbar, Finset.mem_image.2 ⟨⟨xbar, hxbar⟩, Finset.mem_attach _ _, rfl⟩,
            Finset.mem_filter.2 ⟨hxbar, hxbar, rfl⟩⟩
      have hreal : (Heavy.card : ℝ) ≤ ∑ wstar ∈ W_list,
          ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ) := by
        exact_mod_cast hnat
      refine (div_le_div_of_nonneg_right hreal (by positivity)).trans <|
        (Finset.sum_div W_list _ ((q : ℝ) ^ (k + 1))).trans_le <|
          (Finset.sum_le_sum (g := fun _ => G_sum * (M_line + 1) / (q : ℝ)) fun _ hwstar => by
          obtain ⟨⟨x₀, hx₀⟩, _, rfl⟩ := Finset.mem_image.1 hwstar
          let E0 := Finset.univ.filter fun i => u (Fin.last (k + 1)) i ≠ w_bar x₀ hx₀ i
          refine puncture_fiber_bound hn hd hdn he hmin hη u₀ u E0 (hE_le x₀ hx₀) _
            (fun xbar hxbar => ?_) (fun hn' hd' hdn' hen' hmin' hη' u₀' u' S' hS' =>
              ih hn' hd' hdn' hen' hmin' hη' u₀' u' S' hS')
          obtain ⟨hxH, _, hw_eq⟩ := Finset.mem_filter.1 hxbar
          exact puncture_unexplained_lift hmin u₀ u (w_bar x₀ hx₀) (v_bar xbar hxH)
            (hw_bar_mem x₀ hx₀) (hv_bar_mem xbar hxH) xbar (α_wit xbar hxH)
            ((hE_le x₀ hx₀).trans_lt (lt_of_cubic_gap hn he hη))
            (hw_eq ▸ hbar_dis xbar hxH) fun v₀ v hv =>
              by rw [← hw_eq, ← hc_eq xbar hxH]; exact hc_unexp _ (hαS xbar hxH) v₀ v hv).trans <|
          by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hW_card_le)
              (div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by linarith))
                hq_pos.le)
    linarith [div_nonneg zero_le_one hq_pos.le,
      show (1 + (L_nat : ℝ) * G_sum) * (M_line + 1) / q -
        (M_line / q + (L_nat : ℝ) * (G_sum * (M_line + 1) / q)) = 1 / q by ring]

end Cslib.Code.LinearCodeIOPP
