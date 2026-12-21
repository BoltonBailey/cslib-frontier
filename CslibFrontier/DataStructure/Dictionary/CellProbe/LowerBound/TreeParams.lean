/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.OuterGame
import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.Base

/-!
# Multi-Level Tree Parameter Helpers and Yao Wrappers

Numeric logarithm/power inequalities, the `iterLog` meta-tree parameter verifier
`iterLog_tree_bounds`, the single-node `NodeOuterHyp` interface, algebraic redundancy combination
helpers, and the Yao coin-fixing wrappers transferring deterministic lower bounds to randomized
schemes. Independent of the Section 8.1 modified inner game.

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.NodeOuterHyp`: uniform single-node `OuterLemma`
  hypothesis consumed by `LowerBound.ModeBounds`.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.iterLog_tree_bounds`: fanout and redundancy inequalities
  for the iterated-logarithm `MetaTree`.
* `Cslib.DataStructure.Dictionary.CellProbe.combine_iterLogStar_and_sublinear`: algebraic pairing of
  `Ω(log* n)` and `Ω(log(n / max R 1))` bounds.
* `Cslib.DataStructure.Dictionary.CellProbe.le_expectedSeqProbes_query_of_det`,
  `Cslib.DataStructure.Dictionary.CellProbe.le_expectedSeqProbes_update_of_det`: deterministic to
  zero-error randomized lifting helpers.
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary

theorem real_le_logb_of_two_pow_le {M U : ℕ} (h : 2 ^ M ≤ U) :
    (M : ℝ) ≤ Real.logb 2 U := by
  simpa only [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] using
    Real.logb_le_logb_of_le one_lt_two (pow_pos two_pos M)
      (by exact_mod_cast h : (2 : ℝ) ^ M ≤ U)

theorem logb_le_real_of_le_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ k) :
    Real.logb 2 x ≤ (k : ℝ) := by
  simpa only [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] using
    Real.logb_le_logb_of_le one_lt_two hx h

theorem probeThresh_le_gamma_logb {γ U : ℝ} {H : ℕ} (hγ : 0 ≤ γ)
    (hH : ((H - 1 : ℕ) : ℝ) ≤ Real.logb 2 U) :
    6 * (((H - 1 : ℕ) : ℝ) * (4 * γ / 25)) ≤ γ * Real.logb 2 U := by
  rw [mul_div_assoc', mul_left_comm ((H - 1 : ℕ) : ℝ) 4, mul_comm ((H - 1 : ℕ) : ℝ) γ]
  linarith only [mul_le_mul_of_nonneg_left hH hγ, mul_nonneg hγ (Nat.cast_nonneg (H - 1))]

/-- Single-node `OuterLemma` hypothesis shared by the `iterLog` and geometric meta-tree bounds. -/
@[expose] def NodeOuterHyp (withQueries : Bool) {U V n cells w : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (γ : ℝ)
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) : Prop :=
  ∀ {R t : ℝ}, ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R →
    ∀ (T : MetaTree), 0 < t → ∀ {ℓ b : ℕ}, 1 ≤ ℓ → T.nodeStop (ℓ + 1) b ≤ n →
      2 ^ 64 ≤ T.fanout (ℓ + 1) → 11 / γ ≤ Real.logb 2 U → 6 * t ≤ γ * Real.logb 2 U →
      (n : ℝ) ^ (1 - γ / 2) ≤ (T.blockSize ℓ : ℝ) →
      (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U →
      100 * R ≤ (T.blockSize (ℓ + 1) : ℝ) * Real.logb 2 (T.fanout (ℓ + 1)) →
      R ≤ (γ / 2) * (T.blockSize ℓ : ℝ) * Real.logb 2 U →
      (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
          ∑' ops, (modeDist withQueries U V n hU hV ops).toReal *
            (T.nodeCost D_det n (modeStride withQueries) ops ℓ b : ℝ) ∨
        (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t ≤
          ∑' ops, (modeDist withQueries U V n hU hV ops).toReal *
            (T.nodeProbes D_det n (modeStride withQueries) ops (ℓ + 1) b : ℝ)

private theorem floorLogStar_sub_one_le_logb {n U : ℕ} (hn : 2 ≤ n) (hnU : n ≤ U) :
    ((Nat.floorLogStar n - 1 : ℕ) : ℝ) ≤ Real.logb 2 U := by
  have hle1 : Nat.floorLogStar n - 1 ≤ Nat.log 2 n := by
    rw [Nat.floorLogStar_of_gt_one (by omega), Nat.add_sub_cancel]
    exact Nat.floorLogStar_le_self _
  exact ((Nat.cast_le.mpr hle1).trans (Real.natLog_le_logb n 2)).trans
    (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hnU))

private theorem eight_mul_le_two_pow {q : ℕ} (hq : 6 ≤ q) : 8 * q ≤ 2 ^ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  induction d with
  | zero => decide
  | succ d ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem logb_le_rpow_of_ge_pow {γ : ℝ} (hγ : 0 < γ) {n : ℕ}
    (hn_big : 2 ^ (2 * (Nat.ceil (4 / γ) + 1) * (2 * (Nat.ceil (4 / γ) + 1) + 2)) ≤ n) :
    Real.logb 2 n ≤ (n : ℝ) ^ (γ / 2) := by
  generalize hM_def : Nat.ceil (4 / γ) + 1 = M at hn_big
  have hM_pos : 1 ≤ M := hM_def ▸ Nat.le_add_left 1 _
  have hc : 4 / γ ≤ (M : ℝ) := by
    rw [← hM_def, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil (4 / γ)).trans (le_add_of_nonneg_right zero_le_one)
  clear hM_def
  have hn1 : 1 ≤ n := (Nat.one_le_pow _ _ Nat.two_pos).trans hn_big
  set L := Nat.log 2 n
  have hL_ge : 2 * M * (2 * M + 2) ≤ L :=
    (Nat.log_pow Nat.one_lt_two _).symm.trans_le (Nat.log_mono_right hn_big)
  set q := L / (2 * M)
  have hq_ge : 2 * M + 2 ≤ q := (Nat.le_div_iff_mul_le (Nat.mul_pos Nat.two_pos hM_pos)).mpr
    (Nat.mul_comm _ (2 * M) ▸ hL_ge)
  have hL1_pow : L + 1 ≤ 2 ^ (2 * q) := by
    have hmod := Nat.mod_lt L (Nat.mul_pos Nat.two_pos hM_pos)
    have hdiv : 2 * M * q + L % (2 * M) = L := Nat.div_add_mod L (2 * M)
    have hL1_le : L + 1 ≤ (2 * M + 1) * (q + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    exact hL1_le.trans <|
      (Nat.mul_le_mul ((Nat.lt_two_pow_self (n := 2 * M)).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega))) Nat.lt_two_pow_self).trans_eq
        ((Nat.pow_add 2 q q).symm.trans (congrArg (2 ^ ·) (Nat.two_mul q).symm))
  have hpow_le_n : ((2 : ℝ) ^ ((2 * q) * M : ℕ)) ≤ (n : ℝ) := by
    exact_mod_cast ((Nat.pow_le_pow_right Nat.two_pos
      (Nat.mul_right_comm 2 q M ▸ Nat.mul_div_le L (2 * M))).trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn1)))
  have hM_pos' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hrpow1 : (2 : ℝ) ^ (2 * q : ℕ) ≤ (n : ℝ) ^ (1 / (M : ℝ)) := by
    have h := Real.rpow_le_rpow (pow_nonneg zero_le_two _) hpow_le_n (one_div_nonneg.mpr hM_pos'.le)
    rwa [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, Nat.cast_mul, mul_assoc,
      mul_one_div_cancel hM_pos'.ne', mul_one, Real.rpow_natCast] at h
  have hrpow2 : (n : ℝ) ^ (1 / (M : ℝ)) ≤ (n : ℝ) ^ (γ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
      ((div_le_iff₀ hM_pos').mpr (by linarith only [(div_le_iff₀ hγ).mp hc]))
  exact (logb_le_real_of_le_two_pow (Nat.cast_pos.mpr hn1)
      (by exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le)).trans <|
    (by exact_mod_cast hL1_pow : ((L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * q)).trans (hrpow1.trans hrpow2)

/-- Lower bound `(iterLog (ℓ + 1) n) / 4 ≤ log₂(fanout (ℓ + 1))` for `iterLogMetaTree` whenever
`71 ≤ iterLog (ℓ + 1) n`. -/
private theorem quarter_iterLog_le_logb_fanout_iterLogMetaTree {n k' c_tree ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hx71 : 71 ≤ Nat.iterLog (ℓ + 1) n) :
    (Nat.iterLog (ℓ + 1) n : ℝ) / 4 ≤
      Real.logb 2 ((iterLogMetaTree n k' c_tree).fanout (ℓ + 1)) := by
  set x := Nat.iterLog (ℓ + 1) n
  set q := x / 3
  have hy71 : 71 ≤ Nat.iterLog ℓ n := hx71.trans (Nat.iterLog_anti_left n (Nat.le_succ ℓ))
  have h8q : 8 * q ≤ 2 ^ q := eight_mul_le_two_pow (by dsimp [q]; omega)
  have hpow_y : 2 ^ x ≤ Nat.iterLog ℓ n :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hy71))
  have hmul_pow : 2 * x * 2 ^ q ≤ Nat.iterLog ℓ n :=
    calc 2 * x * 2 ^ q ≤ (8 * q) * 2 ^ q := Nat.mul_le_mul_right _ (by dsimp [q]; omega)
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ h8q
      _ = 2 ^ (2 * q) := by rw [← Nat.pow_add, two_mul]
      _ ≤ 2 ^ x := Nat.pow_le_pow_right Nat.two_pos (by dsimp [q]; omega)
      _ ≤ Nat.iterLog ℓ n := hpow_y
  have hpow_le_F : 2 ^ q ≤ (iterLogMetaTree n k' c_tree).fanout (ℓ + 1) := by
    have hdiv_ge : 2 ^ q ≤ Nat.iterLog ℓ n / (2 * x) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_comm _ _ ▸ hmul_pow)
    rw [iterLogMetaTree_fanout, show ℓ + 1 = (ℓ - 1) + 2 by omega, iterLogFanout,
      show ℓ - 1 + 1 = ℓ by omega, show ℓ - 1 + 2 = ℓ + 1 by omega]
    exact (hdiv_ge.trans (_root_.le_max_right _ _)).trans (Nat.le_mul_of_pos_left _ Nat.two_pos)
  have hx4 : (x : ℝ) ≤ 4 * (q : ℝ) := mod_cast (show x ≤ 4 * q by clear h8q; dsimp [q]; omega)
  linarith only [hx4, real_le_logb_of_two_pow_le hpow_le_F]

/-- Shared `iterLogMetaTree` structural bounds across Theorems 1.1 and 1.3(1). -/
theorem iterLog_tree_bounds {γ c_R : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hcR : 0 ≤ c_R)
    {c_tree s_off n U k k' : ℕ}
    (hct8 : 8 ≤ c_tree) (hct_ceil : 808 * (c_R + 1) / γ ≤ (c_tree : ℝ))
    (hs_off : s_off = Nat.logStar (max 71 (4 * c_tree * (4 * c_tree + 71))) + 2)
    (hn : 2 ≤ n) (hnU : n ≤ U) (hfls : 4 ≤ Nat.floorLogStar n)
    (hk_lo : 2 * s_off + 6 ≤ k) (hk_hi : k ≤ Nat.logStar n)
    (hk' : k' = min k (Nat.floorLogStar n - 1)) :
    2 ≤ k' - s_off ∧ (k : ℝ) / 4 ≤ ((k' - s_off - 1 : ℕ) : ℝ) ∧
      ((k' - s_off - 1 : ℕ) : ℝ) ≤ Real.logb 2 U ∧
      ((max (Nat.iterLog k n) 1 : ℕ) : ℝ) ≤ (Nat.iterLog k' n : ℝ) ∧
      (n : ℝ) ≤ ((iterLogMetaTree n k' c_tree).blockSize 1 : ℝ) * Real.logb 2 n ∧
      (∀ ℓ ∈ Finset.Ico 1 (k' - s_off),
        (iterLogMetaTree n k' c_tree).blockSize (ℓ + 1) ≤ n / 2 ∧
          2 ^ 64 ≤ (iterLogMetaTree n k' c_tree).fanout (ℓ + 1) ∧
          ((iterLogMetaTree n k' c_tree).fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U ∧
          100 * (c_R * (n : ℝ) * (Nat.iterLog k' n : ℝ)) ≤
            ((iterLogMetaTree n k' c_tree).blockSize (ℓ + 1) : ℝ) *
              Real.logb 2 ((iterLogMetaTree n k' c_tree).fanout (ℓ + 1)) ∧
          c_R * (n : ℝ) * (Nat.iterLog k' n : ℝ) ≤
            (γ / 2) * ((iterLogMetaTree n k' c_tree).blockSize ℓ : ℝ) * Real.logb 2 U) := by
  generalize hs_def : Nat.logStar (max 71 (4 * c_tree * (4 * c_tree + 71))) = s at hs_off
  have hM_le_tw : max 71 (4 * c_tree * (4 * c_tree + 71)) ≤ Nat.twoTower (s + 1) :=
    (Nat.logStar_le_iff.mp hs_def.le).trans (Nat.twoTower_lt_twoTower_succ s).le
  have hct_γ : 808 * (c_R + 1) ≤ (c_tree : ℝ) * γ := (div_le_iff₀ hγ).mp hct_ceil
  have hct_808 : 808 * (c_R + 1) ≤ (c_tree : ℝ) :=
    hct_γ.trans (mul_le_of_le_one_right (Nat.cast_nonneg c_tree) hγ1)
  have := Nat.logStar_le_floorLogStar_add_one n
  have hH_ge : 2 ≤ k' - s_off := by omega
  have hiter_k'_gt1 : 1 < Nat.iterLog k' n := Nat.lt_floorLogStar_iff.mp (by omega)
  have h2n_le : 2 * Nat.iterLog 1 n ≤ 2 * n * Nat.iterLog k' n :=
    (Nat.mul_le_mul_left 2 (Nat.iterLog_le_self 1 n)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hH_le_height : k' - s_off ≤ (iterLogMetaTree n k' c_tree).height := by
    have hh := hs_def ▸ le_height_iterLogMetaTree_add (c := c_tree) hn (by omega)
      (h2n_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n (by omega))))
    omega
  clear hs_def
  generalize hT_def : iterLogMetaTree n k' c_tree = T at hH_le_height ⊢
  have hb1_mul : (c_tree - 2) * n * Nat.iterLog k' n ≤ T.blockSize 1 * Nat.iterLog 1 n := by
    have hm := hT_def ▸ mul_iterLog_le_blockSize_one_add_iterLogMetaTree hn k' c_tree
    rw [Nat.mul_assoc] at hm h2n_le
    rw [Nat.mul_assoc, Nat.sub_mul]
    omega
  have hn_le_b1 : (n : ℝ) ≤ (T.blockSize 1 : ℝ) * Real.logb 2 n :=
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n (by omega : 0 < c_tree - 2)).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans hb1_mul))).trans <| by
      simpa only [Nat.iterLog_succ, Nat.iterLog_zero, Nat.cast_mul, Nat.cast_ofNat] using
        mul_le_mul_of_nonneg_left (Real.natLog_le_logb n 2) (Nat.cast_nonneg (T.blockSize 1))
  have hlog1_logU : (Nat.iterLog 1 n : ℝ) ≤ Real.logb 2 U := by
    simpa only [Nat.iterLog_succ, Nat.iterLog_zero, Nat.cast_ofNat] using
      (Real.natLog_le_logb n 2).trans (Real.logb_le_logb_of_le one_lt_two
        (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hnU))
  have hct_sub : ((c_tree - 2 : ℕ) : ℝ) = (c_tree : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hblock_mul (r : ℕ) (hr1 : 1 ≤ r) (hr71 : 71 ≤ Nat.iterLog r n) :
      ((c_tree - 2 : ℕ) : ℝ) * ((n : ℝ) * (Nat.iterLog k' n : ℝ)) ≤
        2 * ((T.blockSize r : ℝ) * (Nat.iterLog r n : ℝ)) := by
    exact_mod_cast (Nat.mul_assoc .. ▸ hb1_mul).trans
      (hT_def ▸ blockSize_one_mul_iterLog_le_two_mul_iterLogMetaTree n k' c_tree hr1 hr71)
  refine ⟨hH_ge, (div_le_iff₀ (by linarith only : (0 : ℝ) < 4)).mpr
      (by exact_mod_cast (by omega : k ≤ (k' - s_off - 1) * 4)),
    (Nat.cast_le.mpr (by omega : k' - s_off - 1 ≤ Nat.floorLogStar n - 1)).trans
      (floorLogStar_sub_one_le_logb hn hnU),
    Nat.cast_le.mpr (max_le (Nat.iterLog_anti_left n (by omega)) (by omega)), hn_le_b1,
    fun ℓ hℓ => ?_⟩
  obtain ⟨hℓ_ge, hℓ1_le_H⟩ := Finset.mem_Ico.mp hℓ
  have hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1) :=
    hT_def ▸ two_pow_le_fanout_iterLogMetaTree n k' c_tree (by omega)
  have hx_ge_M : max 71 (4 * c_tree * (4 * c_tree + 71)) ≤ Nat.iterLog (ℓ + 1) n := by
    have h1 : 1 < Nat.iterLog (s + (ℓ + 1)) n :=
      hiter_k'_gt1.trans_le (Nat.iterLog_anti_left n (by clear hF_lo; omega))
    rw [Nat.iterLog_add, ← not_le, Nat.iterLog_le_one_iff_lt_twoTower, not_lt] at h1
    exact hM_le_tw.trans h1
  have hx71 : 71 ≤ Nat.iterLog (ℓ + 1) n := (_root_.le_max_left 71 _).trans hx_ge_M
  have hy71 : 71 ≤ Nat.iterLog ℓ n := hx71.trans (Nat.iterLog_anti_left n (Nat.le_succ ℓ))
  have hx_ge_ct : c_tree ≤ Nat.iterLog (ℓ + 1) n :=
    ((Nat.le_mul_of_pos_left _ (by decide)).trans
      (Nat.le_mul_of_pos_right _ (by clear hF_lo; omega))).trans
      ((_root_.le_max_right 71 _).trans hx_ge_M)
  set nI := (n : ℝ) * (Nat.iterLog k' n : ℝ)
  have hnI_nn : 0 ≤ nI := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hT_def ▸ (le_height_iterLogMetaTree_iff hn k' c_tree (ℓ + 1)).mp
      ((Nat.succ_le_of_lt hℓ1_le_H).trans (hT_def ▸ hH_le_height)), hF_lo, ?_, ?_, ?_⟩
  · have hfm := Nat.add_sub_cancel ℓ 1 ▸
      hT_def ▸ fanout_mul_iterLog_le_iterLogMetaTree n k' c_tree (by clear hF_lo; omega) hx71
    have h2 : (2 : ℝ) ≤ (Nat.iterLog (ℓ + 1) n : ℝ) * γ :=
      (by linarith only [hct_γ, hcR] : (2 : ℝ) ≤ (c_tree : ℝ) * γ).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx_ge_ct) hγ.le)
    have hmul := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (T.fanout (ℓ + 1)))).trans <|
      (mul_assoc (T.fanout (ℓ + 1) : ℝ) _ γ).symm ▸ mul_le_mul_of_nonneg_right
        (((Nat.cast_mul (T.fanout (ℓ + 1)) _ : (_ : ℝ) = _) ▸ Nat.cast_le.mpr
          (hfm.trans (Nat.iterLog_anti_left n hℓ_ge))).trans hlog1_logU)
        hγ.le
    rw [mul_comm _ γ] at hmul
    linarith only [hmul]
  · have hmul1 := (mul_le_mul_of_nonneg_right (by linarith only [hct_sub, hct_808, hcR] :
        800 * c_R ≤ ((c_tree - 2 : ℕ) : ℝ)) hnI_nn).trans
      (hblock_mul (ℓ + 1) (Nat.le_add_left 1 ℓ) hx71)
    have hmul2 := mul_le_mul_of_nonneg_left
      (hT_def ▸ quarter_iterLog_le_logb_fanout_iterLogMetaTree hℓ_ge hx71)
      (Nat.cast_nonneg (T.blockSize (ℓ + 1)))
    rw [mul_assoc (800 : ℝ)] at hmul1
    rw [mul_assoc c_R]
    linarith only [hmul1, hmul2]
  · have hct_r : 4 * c_R ≤ γ * ((c_tree - 2 : ℕ) : ℝ) := by
      rw [hct_sub, mul_sub, mul_comm γ]
      linarith only [hct_γ, hγ1, hcR]
    have hmul : 4 * (c_R * nI) ≤ 2 * (γ * ((T.blockSize ℓ : ℝ) * Real.logb 2 U)) :=
      ((mul_assoc 4 c_R nI).symm ▸ mul_le_mul_of_nonneg_right hct_r hnI_nn).trans <|
        (mul_assoc γ _ nI ▸ mul_le_mul_of_nonneg_left (hblock_mul ℓ hℓ_ge hy71) hγ.le).trans <|
          (mul_left_comm γ 2 _).trans_le <| mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((Nat.cast_le.mpr (Nat.iterLog_anti_left n hℓ_ge)).trans hlog1_logU)
              (Nat.cast_nonneg _)) hγ.le) zero_le_two
    rw [mul_assoc c_R, mul_assoc (γ / 2), div_mul_eq_mul_div]
    linarith only [hmul]

theorem outer_budget_time_le {γ t U m : ℝ} (hγ : 0 < γ) (hm : 0 ≤ m)
    (h11 : 11 / γ ≤ Real.logb 2 U) (ht : 6 * t ≤ γ * Real.logb 2 U) :
    7 * m + 2 * m * t ≤ 2 * γ * m * Real.logb 2 U := by
  have h1 := mul_le_mul_of_nonneg_right (mul_comm (Real.logb 2 U) γ ▸ (div_le_iff₀ hγ).mp h11) hm
  have h2 := mul_le_mul_of_nonneg_right ht hm
  rw [mul_right_comm γ (Real.logb 2 U) m] at h1 h2
  rw [mul_right_comm (6 : ℝ) t m] at h2
  linarith only [hm, h1, h2, mul_assoc 2 γ m, mul_assoc 2 (γ * m) (Real.logb 2 U)]

theorem exists_gamma_query {α c_w : ℝ} (hα : 0 < α) (hcw : 0 ≤ c_w) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (20 + 24 * c_w) * γ = α / (1 + α) := by
  have h1α : 0 < 1 + α := add_pos one_pos hα
  have h20 : 0 < 20 + 24 * c_w := by linarith only [hcw]
  exact ⟨α / ((20 + 24 * c_w) * (1 + α)), div_pos hα (mul_pos h20 h1α),
    (div_le_one (mul_pos h20 h1α)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right
        (by linarith only [hcw] : (1 : ℝ) ≤ 20 + 24 * c_w) h1α.le]),
    by rw [← div_div, mul_div_assoc', mul_div_cancel₀ _ h20.ne']⟩

theorem exists_gamma_update {α_V c_w : ℝ} (hα_V : 0 < α_V) (hcw : 0 ≤ c_w) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (5 + c_w) * γ ≤ min (1 / 4) (α_V / 16) := by
  have h5 : 0 < 5 + c_w := by linarith only [hcw]
  exact ⟨min (1 / 20) (min (1 / 4) (α_V / 16) / (5 + c_w)),
    lt_min (by linarith only)
      (div_pos (lt_min (by linarith only) (div_pos hα_V (by linarith only))) h5),
    (min_le_left _ _).trans (by linarith only),
    (mul_le_mul_of_nonneg_left (min_le_right _ _) h5.le).trans_eq (mul_div_cancel₀ _ h5.ne')⟩

theorem le_expectedSeqProbes_query_of_det {U V n cells w : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) {B : ℝ}
    (P : Cslib.CellProbe.Randomized.Scheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)).Contract
        ops ((P.runSeq ops).map Prod.fst))
    (hdet : ∀ {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w},
      (∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
        (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2) →
      B ≤ ∑' ops, (insertQueryDeleteDist U V n hU hV ops).toReal * (D_det.seqProbes ops : ℝ)) :
    ENNReal.ofReal B ≤
      ∑' ops, insertQueryDeleteDist U V n hU hV ops * P.expectedSeqProbes ops := by
  obtain ⟨D_det, _, hcorr_det, hle_exp⟩ :=
    exists_det_indexedScheme_insertQueryDeleteDist hU hV P hcorr
  exact (ofReal_le_tsum_seqProbes_of_toReal_le _ D_det (hdet hcorr_det)).trans hle_exp

theorem le_expectedSeqProbes_update_of_det {U V n cells w : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) {B : ℝ}
    (P : Cslib.CellProbe.Randomized.Scheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (3 * n + 1),
      ((Dynamic.spec U V n).toObliviousSequenceSpec (Dictionary.empty U)).Contract
        ops ((P.runSeq ops).map Prod.fst))
    (hdet : ∀ {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w},
      (∀ ops ∈ validHistoriesUpTo U V n (3 * n + 1),
        (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2) →
      B ≤ ∑' ops, (insertDeleteDist U V n hU hV ops).toReal * (D_det.seqProbes ops : ℝ)) :
    ENNReal.ofReal B ≤
      ∑' ops, insertDeleteDist U V n hU hV ops * P.expectedSeqProbes ops := by
  obtain ⟨D_det, _, hcorr_det, hle_exp⟩ :=
    exists_det_indexedScheme_insertDeleteDist hU hV P hcorr
  exact (ofReal_le_tsum_seqProbes_of_toReal_le _ D_det (hdet hcorr_det)).trans hle_exp

theorem iterLog_logStar_space_le {U V n cells w : ℕ} {c_R : ℝ} (hn : 2 ≤ n)
    (hspace : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + c_R * (n : ℝ)) :
    1 ≤ Nat.logStar n ∧
      ((cells * w : ℕ) : ℝ) ≤
        benchmarkBits U V n +
          c_R * (n : ℝ) * ((max (Nat.iterLog (Nat.logStar n) n) 1 : ℕ) : ℝ) := by
  have hle : Nat.iterLog (Nat.logStar n) n ≤ 1 :=
    (Nat.iterLog_anti_left n (Nat.floorLogStar_le_logStar n)).trans
      (Nat.iterLog_floorLogStar_le_one n)
  exact ⟨(by decide : 1 ≤ Nat.logStar 2).trans (Nat.logStar_mono hn),
    by simpa only [max_eq_right hle, Nat.cast_one, mul_one] using hspace⟩

theorem combine_iterLogStar_and_sublinear {c₁ c₂ L R E : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hL_nn : 0 ≤ L) (hE_nn : 0 ≤ E)
    (hb₁ : c₁ * (n : ℝ) * L ≤ E)
    (hb₂ : R ≤ (n : ℝ) → c₂ * (n : ℝ) * Real.logb 2 ((n : ℝ) / max R 1) ≤ E) :
    (min c₁ c₂ / 2) * (n : ℝ) * (L + max 0 (Real.logb 2 ((n : ℝ) / max R 1))) ≤ E := by
  have hm₁ := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg n)) hL_nn).trans hb₁
  have hm₂ : min c₁ c₂ * (n : ℝ) * max 0 (Real.logb 2 ((n : ℝ) / max R 1)) ≤ E := by
    have hmax_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (_root_.le_max_right R 1)
    by_cases hRn : R ≤ (n : ℝ)
    · have hlog_nn := Real.logb_nonneg one_lt_two ((one_le_div hmax_pos).mpr
        (max_le hRn (Nat.one_le_cast.mpr (Nat.le_trans (Nat.le_succ 1) hn))))
      rw [max_eq_right hlog_nn]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg n)) hlog_nn).trans
        (hb₂ hRn)
    · rwa [max_eq_left (Real.logb_nonpos one_lt_two (div_nonneg (Nat.cast_nonneg n) hmax_pos.le)
        ((div_le_one hmax_pos).mpr ((not_le.mp hRn).le.trans (_root_.le_max_left R 1)))), mul_zero]
  linarith only [hm₁, hm₂]

theorem mul_le_linear_of_le_half {c L n K : ℝ} (hn : 0 ≤ n) (hL_nn : 0 ≤ L)
    (hc1 : c ≤ 1 / (2 * K)) (hK : 0 < K) (hLK : L ≤ K) :
    c * n * L ≤ n / 2 := by
  rw [mul_right_comm, ← mul_one_div, mul_comm n]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hc1 hLK hL_nn (one_div_nonneg.mpr (mul_pos two_pos hK).le)).trans_eq <| by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hK.ne']) hn

end Cslib.DataStructure.Dictionary.CellProbe
