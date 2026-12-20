/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `AC⁰` lower bound for `k`-clique (after Rossman 2008)

This module proves a strengthening of Rossman's constant-depth circuit lower bound for fixed
`k ≥ 3` [Rossman2008, Theorem 1.2, p. 722]. It assembles the multi-layer `SignedPairDNF`
approximation from `Approximation.lean` with:

1. **Elementary asymptotic helpers** (`eventually_mul_rpow_le`, `eventually_rpow_exp_neg_le`) and
   asymptotic parameter instantiation (`exists_paramsLayerBudget`) showing that every condition in
   `ParamsLayerBudget` holds uniformly for all sufficiently large `n` and all circuits of AND/OR
   gate count at most `n ^ ((k + 1) / 4 - η)`.
2. **Vertex-subsample weight concentration** (`weight_concentrates`, using
   `BernoulliSubset.bernProb_card_dev_ge`):
   under `U_d ~ Bernoulli(Q)` with `Q = n ^ (-d * βStep)` (`d * βStep < 1`), the normalized
   `k`-subset weight `(#U_d).choose k / (n.choose k * Q ^ k)` concentrates in `L¹` around `1`.
3. **Final `SignedPairDNF` indistinguishability and main lower bounds**:
   * `rossman_avg_distinguish_le`: average-case indistinguishability on `G(n, n ^ (-2 / (k - 1)))`
     versus `G(n, n ^ (-2 / (k - 1))) ∪ K_k` for any depth-`d` `Unbounded.signature` circuit of
     AND/OR gate count `C.program.cost Unbounded.andOrCost ≤ n ^ ((k + 1) / 4 - η)`.
   * `clique_size_lower_bound`: unconditional worst-case AND/OR gate-count lower bound
     `(n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) < (C.program.cost Unbounded.andOrCost : ℝ)` for `k ≥ 3`,
     `d : ℕ`, `η > 0`, and sufficiently large `n`.
   * `cliqueTwoCircuit` / `clique_two_depth_one_size_one`: concrete 1-gate, AND/OR-depth-1 circuit
     computing `clique n 2`, establishing sharpness of the `k ≥ 3` threshold.

## Model and conventions

Formalization after [Rossman2008]:

* **Circuit model & size**: canonical unbounded fan-in Boolean DAGs
  `Circuit Unbounded.signature (edgeCount n) 1` (`Cslib.Circuits.Boolean.Unbounded`), with size
  measured by `C.program.cost Unbounded.andOrCost` (counting AND and OR gates with `.not` gates
  free; at most total gate count `C.size`, so the lower bound is strictly stronger than an
  all-gate size bound and unaffected by input-negation layers).
* **Depth measure**: `C.depthWith Unbounded.andOrCost` counts AND/OR layers (matching the
  free-`.not` size metric), while Rossman's depth counts every gate. The weighted depth is at most
  the source's depth by `Circuit.depthWith_le_depth` and `Unbounded.andOrCost_le_one`.
* **Graph encoding & distributions**: `n`-vertex simple graphs encoded as `BitString (edgeCount n)`
  via `toBitString` / `toBitString_edgeEquiv`; `G(n, n ^ (-2 / (k - 1)))` via `bernProb univ` /
  `bernExpect univ` (`BernoulliSubset`) at `p = n ^ (-cliqueAlpha k)`, and planted `k`-clique via
  `sliceProb univ k` over `plantClique G X`.
* **Parameter schedules**: width schedules (`widthAt`, `rRaw`, `rPosMax`), subsampling/spread
  exponents (`βStep`, `ε_γ`, `ε_sh`, `δ`, `s`, `m` in `ParamSetup`), and asymptotic thresholds
  (`∀ᶠ n in Filter.atTop`) are constructed for arbitrary `k ≥ 3`, `d : ℕ`, `η > 0`, `ε > 0`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.cliqueTwoCircuit`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.rossman_avg_distinguish_le`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_size_lower_bound`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_two_depth_one_size_one`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Filter Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

/-! ### Section 1: Elementary asymptotic, binomial, and algebraic helpers -/

/-- Lower bound on `(m.choose k : ℝ)` via `m.descFactorial k ≥ (m - k) ^ k`. -/
private theorem choose_ge_sub_pow_div_factorial {m k : ℕ} (hkm : k ≤ m) :
    ((m - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (m.choose k : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  have hnat : (m - k) ^ k ≤ m.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) k).trans (ih (by omega)))
  exact_mod_cast hnat

/-- Helper: `(n ^ 2 + 1) ^ t ≤ 2 ^ u * n ^ (2 * u)` for `n ≥ 1` and `t ≤ u`. -/
private theorem sq_add_one_pow_le {n t u : ℕ} (hn : 1 ≤ n) (htu : t ≤ u) :
    ((n ^ 2 + 1 : ℝ) ^ t) ≤ (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) := by
  have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  calc (n ^ 2 + 1 : ℝ) ^ t ≤ (2 * (n : ℝ) ^ 2) ^ t :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hsq1]) _
    _ ≤ (2 * (n : ℝ) ^ 2) ^ u := pow_le_pow_right₀ (by linarith only [hsq1]) htu
    _ = (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        real_log

/-- For any `C`, `e < 0`, `t > 0`, eventually `C * n ^ e ≤ t`. -/
private theorem eventually_mul_rpow_le {C e t : ℝ} (he : e < 0) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ e ≤ t := by
  filter_upwards [Cslib.eventually_mul_rpow_le_rpow he (C / t)] with n h
  rwa [Real.rpow_zero, div_mul_eq_mul_div, div_le_one ht] at h

/-- For `c₁ > 0`, `a > 0`, `t > 0`, eventually `C * n ^ b * exp (-c₁ * n ^ a) ≤ t`. -/
private theorem eventually_rpow_exp_neg_le {C b c₁ a t : ℝ} (hc₁ : 0 < c₁)
    (ha : 0 < a) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ b * Real.exp (-c₁ * (n : ℝ) ^ a) ≤ t := by
  have hM : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have ho := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    ((isLittleO_rpow_exp_pos_mul_atTop (b / a) hc₁).bound (div_pos ht hM))
  filter_upwards [eventually_ge_atTop 1, ho] with n hn1 h
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  simp only [Function.comp_apply, ← Real.rpow_mul hn0.le, mul_div_cancel₀ _ ha.ne',
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [neg_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left C 1) h (by positivity) hM.le)
    (Real.exp_pos _).le).trans_eq (by real_log)

/-- Parameter-minimum helper: `a ≤ b` and `x ≤ c / (d * b)` imply `a * x ≤ c / d`. -/
private theorem mul_le_div_of_le_div_mul {a b c d x : ℝ} (hab : a ≤ b) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 ≤ x) (h : x ≤ c / (d * b)) : a * x ≤ c / d :=
  (mul_le_mul_of_nonneg_right hab hx).trans <|
    (mul_le_mul_of_nonneg_left h hb.le).trans_eq (by field_simp [hb.ne', hd.ne'])

/-- Ceiling-plus-one multiplication bound `a ≤ (⌈a / b⌉₊ + 1) * b` for `0 < b`. -/
private theorem le_ceil_add_one_mul {a b : ℝ} (hb : 0 < b) :
    a ≤ ((Nat.ceil (a / b) + 1 : ℕ) : ℝ) * b :=
  (div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))

/-- Three-term weighted `s`-th power bound shared across truncation and node-weight estimates. -/
private theorem weighted_three_pow_le {c₁ c₂ c₃ u v x y z b : ℝ} {s : ℕ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxb : x ≤ b) (hyb : y ≤ b) (hzb : z ≤ b)
    (hu : u ≤ c₁) (h1 : 1 ≤ c₂) (hv : v ≤ c₃) :
    u * x ^ s + y ^ s + v * z ^ s ≤ (c₁ + c₂ + c₃) * b ^ s := by
  have hb : 0 ≤ b := hx.trans hxb
  linarith only [mul_le_mul hu (pow_le_pow_left₀ hx hxb s) (pow_nonneg hx s) (hu0.trans hu),
    (pow_le_pow_left₀ hy hyb s).trans (le_mul_of_one_le_left (pow_nonneg hb s) h1),
    mul_le_mul hv (pow_le_pow_left₀ hz hzb s) (pow_nonneg hz s) (hv0.trans hv)]

/-! ### Section 2: Asymptotic parameter instantiation (`exists_paramsLayerBudget`) -/

/-- Explicit parameter constructor for `n` vertices given fixed exponents and depth/moment
constants. -/
private noncomputable def mkApproxParams (k d s m : ℕ) (βStep ε_γ ε_sh δ : ℝ) (n : ℕ) :
    ApproxParams :=
  ⟨k, d, s, (n : ℝ) ^ (-cliqueAlpha k), (n : ℝ) ^ (-βStep), (n : ℝ) ^ (-ε_γ),
    (n : ℝ) ^ (-ε_sh), (n : ℝ) ^ (-(δ / 2)), (n : ℝ) ^ δ, βStep, m⟩

/-- Bundled fixed exponents and width/moment constants for `ParamsLayerBudget`. -/
private structure ParamSetup (k d : ℕ) (η ε : ℝ) where
  (s m : ℕ)
  (η₀ βStep ε_γ ε_sh δ : ℝ)
  hk : 3 ≤ k
  hε : 0 < ε
  hη₀_pos : 0 < η₀
  hη₀_le : η₀ ≤ η
  hη₀_half : η₀ ≤ 1 / 2
  hs1 : 1 ≤ s
  hβ_pos : 0 < βStep
  hβ_eta : ((d + 1 : ℕ) : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16
  hβ_alpha : βStep ≤ cliqueAlpha k / 16
  hβ_quarter : ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 8
  hεγ_eq : ε_γ = βStep / 8
  hεsh_eq : ε_sh = βStep / 2
  hs_γ : (k : ℝ) + 4 ≤ (s : ℝ) * (ε_γ / 2)
  hδ_pos : 0 < δ
  hδ_γ : ((s * rPosMax s d ^ 2 + rPosMax s d : ℕ) : ℝ) * δ ≤ ε_γ / 4
  hδ_β : ((s * rPosMax s d ^ 2 : ℕ) : ℝ) * δ ≤ βStep / 16
  hδ_η : ((s * rPosMax s d ^ 2 : ℕ) : ℝ) * δ ≤ η₀ / 16
  hm_gap : 3 * (k : ℝ) + 4 * (rRaw s (widthAt s d) : ℝ) + 4 * (rPosMax s d : ℝ) + 10 ≤
    (m : ℝ) * min (δ / 2) (βStep / 4)

private noncomputable abbrev δLayer (d : ℕ) (ε : ℝ) : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))

section ParamSetupLemmas

variable {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
include S

private noncomputable abbrev ParamSetup.mkP (n : ℕ) : ApproxParams :=
  mkApproxParams k d S.s S.m S.βStep S.ε_γ S.ε_sh S.δ n

private abbrev ParamSetup.rD : ℕ := widthAt S.s d
private abbrev ParamSetup.rPos : ℕ := rPosMax S.s d
private abbrev ParamSetup.rRawMax : ℕ := rRaw S.s S.rD
private abbrev ParamSetup.rNext : ℕ := widthAt S.s (d + 1)
private noncomputable abbrev ParamSetup.C_M : ℝ := (S.rPos : ℝ) * ((2 : ℝ) ^ (S.rPos + 4)) ^ S.rPos
private noncomputable abbrev ParamSetup.C_sh1 : ℝ := ((2 : ℝ) ^ (2 * S.s * S.rRawMax + 1)) ^ S.s
private noncomputable abbrev ParamSetup.C_Mboth : ℝ :=
  ((2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) * (1 + S.C_M)) ^ S.s * ((2 : ℝ) ^ S.rRawMax * 2)

private theorem ParamSetup.hεγ_pos : 0 < S.ε_γ := S.hεγ_eq ▸ div_pos S.hβ_pos (by norm_num)
private theorem ParamSetup.hεsh_pos : 0 < S.ε_sh := S.hεsh_eq ▸ div_pos S.hβ_pos (by norm_num)
private theorem ParamSetup.hδl_pos : 0 < δLayer d ε := div_pos S.hε (by positivity)

private theorem ParamSetup.one_add_C_M_le_C_Mboth : 1 + S.C_M ≤ S.C_Mboth := by
  have h1 : 1 + S.C_M ≤ (2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) * (1 + S.C_M) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have h2 := le_self_pow₀ (a := (2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) * (1 + S.C_M))
    (by linarith only [h1, show (0 : ℝ) ≤ S.C_M by positivity]) (Nat.ne_of_gt S.hs1)
  exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity)
    (by linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := S.rRawMax)]))

/-- Uniform layer-width and `n ≥ 1` monotonicity bundle for layer `ℓ < d`. -/
private structure ParamSetup.LayerBounds (n ℓ : ℕ) : Prop where
  hn_pos : (0 : ℝ) < (n : ℝ)
  hn_one : (1 : ℝ) ≤ (n : ℝ)
  hr_le : widthAt S.s ℓ ≤ S.rD
  hrp_le : (S.mkP n).rPosAt ℓ ≤ S.rPos
  hrraw_le : (S.mkP n).rRawAt ℓ ≤ S.rRawMax
  hrnext_le : widthAt S.s (ℓ + 1) ≤ S.rNext

private theorem ParamSetup.layerBounds {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    S.LayerBounds n ℓ :=
  let hr := widthAt_mono S.hs1 hℓ.le
  ⟨Nat.cast_pos.mpr hn1, Nat.one_le_cast.mpr hn1, hr, Nat.mul_le_mul_left (S.s + 1) hr,
    rRaw_mono hr, widthAt_mono S.hs1 (Nat.succ_le_succ hℓ.le)⟩

private theorem ParamSetup.rPos_sq_mul_δ_le_s :
    ((S.rPos ^ 2 : ℕ) : ℝ) * S.δ ≤ ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ :=
  mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_mul_of_pos_left (S.rPos ^ 2) S.hs1) S.hδ_pos.le

private theorem ParamSetup.cleanBound_nonneg {n ℓ : ℕ} (hn1 : 1 ≤ n) :
    0 ≤ (S.mkP n).cleanBound ℓ :=
  cleanSpreadBound_nonneg _ (add_nonneg ((S.mkP n).thresh_nonneg
    (Real.one_le_rpow (Nat.one_le_cast.mpr hn1) S.hδ_pos.le) 0) zero_le_one)

private theorem ParamSetup.one_le_rpow_rPos_sq {n : ℕ} (hn1 : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
  Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)

/-- Uniform bound on `P.τ⁻¹ ^ P.rPosAt ℓ` for `ℓ < d`. -/
private theorem ParamSetup.τ_inv_pow_le {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    (S.mkP n).τ⁻¹ ^ (S.mkP n).rPosAt ℓ ≤ (n : ℝ) ^ ((S.rPos : ℝ) * (S.δ / 2)) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have := S.hδ_pos
  have hle : (((S.s + 1) * widthAt S.s ℓ : ℕ) : ℝ) ≤ S.rPos :=
    Nat.cast_le.mpr (S.layerBounds hn1 hℓ).hrp_le
  dsimp only [ApproxParams.rPosAt, ParamSetup.mkP, mkApproxParams]
  real_log [hle]

/-- Deterministic upper bound on `P.cleanBound ℓ` for any `n ≥ 1` and layer `ℓ < d`. -/
private theorem ParamSetup.cleanSpreadBound_le {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    (S.mkP n).cleanBound ℓ ≤ S.C_M * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
  have lb := S.layerBounds hn1 hℓ
  have hn_pos := lb.hn_pos
  have h1n : (1 : ℝ) ≤ (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) :=
    Real.one_le_rpow lb.hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)
  have hth0 : (S.mkP n).thresh 0 = (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) := by
    dsimp only [ApproxParams.thresh, ParamSetup.mkP, mkApproxParams]
    rw [Nat.sub_zero]
    real_log
  have hth_nn : 0 ≤ (S.mkP n).thresh 0 + 1 := by linarith only [hth0, h1n]
  have hbase_le : (2 : ℝ) ^ ((S.mkP n).rPosAt ℓ + 3) * ((S.mkP n).thresh 0 + 1) ≤
      (2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) :=
    calc _ ≤ (2 : ℝ) ^ (S.rPos + 3) * (2 * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ)) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right lb.hrp_le 3))
            (by linarith only [hth0, h1n]) hth_nn (by positivity)
      _ = _ := by
          rw [pow_succ]
          ring
  have hbase1 : 1 ≤ (2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h1n
  have hrp_pos : (0 : ℝ) < S.rPos := Nat.cast_pos.mpr (rPosMax_pos S.hs1)
  calc (S.mkP n).cleanBound ℓ
      ≤ (S.rPos : ℝ) * ((2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ)) ^ S.rPos :=
        mul_le_mul (by exact_mod_cast lb.hrp_le)
          ((pow_le_pow_left₀ (by positivity) hbase_le _).trans (pow_le_pow_right₀ hbase1 lb.hrp_le))
          (by positivity) (by positivity)
    _ = S.C_M * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by real_log

private theorem ParamSetup.one_add_cleanSpreadBound_le {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    1 + (S.mkP n).cleanBound ℓ ≤ (1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
  linarith only [S.cleanSpreadBound_le hn1 hℓ, S.one_le_rpow_rPos_sq hn1]

private theorem ParamSetup.sh1_pow_le {rOut : ℕ} (hrraw_le : rOut ≤ S.rRawMax) :
    ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s ≤ S.C_sh1 :=
  pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * S.s) hrraw_le) 1)) S.s

/-- Comparison `(2 : ℝ) ^ (s * P.rRawAt ℓ) * P.γShrunk ≤ (2 : ℝ) ^ widthAt s (ℓ + 1) * γ₁`. -/
private theorem ParamSetup.two_pow_mul_γShrunk_le {n ℓ : ℕ} (hγsh0 : 0 < (S.mkP n).γShrunk) :
    (2 : ℝ) ^ (S.s * (S.mkP n).rRawAt ℓ) * (S.mkP n).γShrunk ≤
      (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (S.mkP n).shrunkStepSpread ℓ :=
  mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos S.s)))
    (le_mul_of_one_le_right hγsh0.le (one_le_pow₀ (one_le_pow₀ (by norm_num))))
    hγsh0.le (by positivity)

private theorem ParamSetup.pow_s_le_neg_k_add_4 {n : ℕ} {e : ℝ} (hn1 : 1 ≤ n)
    (he : S.ε_γ / 2 ≤ e) : ((n : ℝ) ^ (-e)) ^ S.s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  real_log [S.hs_γ, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg S.s)]

/-- Core layer-uniform asymptotic facts holding for all sufficiently large `n`. -/
private structure ParamSetup.AsympCore (n : ℕ) : Prop where
  h2k : 2 * k ≤ n
  hStepOK : ParamsStepOK n (S.mkP n)
  hD0W : ∀ ℓ < d, (S.mkP n).d0Weight ℓ ≤ 2
  hW : ∀ ℓ < d, (S.mkP n).cleanStepWeight ℓ ≤ (n : ℝ) ^ (-(S.ε_γ / 2))
  h2γ_pos : ∀ ℓ < d, (2 : ℝ) ^ (S.mkP n).rPosAt ℓ * (S.mkP n).γ ≤ (n : ℝ) ^ (-(S.ε_γ / 2))
  h2γ₁ : ∀ ℓ < d, (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (S.mkP n).shrunkStepSpread ℓ ≤
    (n : ℝ) ^ (-(S.ε_sh / 4))

private theorem ParamSetup.hn1 {n : ℕ} (h : S.AsympCore n) : 1 ≤ n :=
  (Nat.le_trans (by decide) S.hk).trans ((Nat.le_mul_of_pos_left k two_pos).trans h.h2k)

private theorem ParamSetup.two_pow_sr_mul_γ_le {n ℓ : ℕ} (hCore : S.AsympCore n) (hℓ : ℓ < d) :
    (2 : ℝ) ^ (S.s * widthAt S.s ℓ) * (S.mkP n).γ ≤ (n : ℝ) ^ (-(S.ε_γ / 2)) :=
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ S.s)))
    hCore.hStepOK.hγ0).trans (hCore.h2γ_pos ℓ hℓ)

/-- Deterministic derivation of `ParamsStepOK` from the three asymptotic layer bounds. -/
private theorem ParamSetup.paramsStepOK_of_layer_bounds {n : ℕ} (h2k : 2 * k ≤ n)
    (hW_clean : ∀ ℓ < d,
      (2 : ℝ) ^ (S.s * widthAt S.s ℓ + S.s * ((S.mkP n).rPosAt ℓ + widthAt S.s ℓ) +
        (S.mkP n).rPosAt ℓ) * (S.mkP n).γ * (S.mkP n).τ⁻¹ ^ (S.mkP n).rPosAt ℓ ≤
        (n : ℝ) ^ (-(S.ε_γ / 2)))
    (h2γ₁ : ∀ ℓ < d, (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (S.mkP n).shrunkStepSpread ℓ ≤
      (n : ℝ) ^ (-(S.ε_sh / 4)))
    (hN_sh2 : S.C_sh1 * ((2 : ℝ) ^ (2 * S.rNext + 2)) ^ (S.s + 1) * (n : ℝ) ^ (-S.ε_sh) ≤
      (n : ℝ) ^ (-S.ε_γ)) :
    ParamsStepOK n (S.mkP n) := by
  have hα_pos : 0 < cliqueAlpha k := cliqueAlpha_pos (by have := S.hk; omega)
  have hn1 : 1 ≤ n := by have := S.hk; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hle1 : ∀ {x : ℝ}, x ≤ 0 → (n : ℝ) ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one
  refine ⟨S.hk, S.hs1, by change k ≤ n; omega, Real.rpow_nonneg hn_pos.le _,
    hle1 (by linarith only [hα_pos]), Real.rpow_nonneg hn_pos.le _,
    hle1 (by linarith only [S.hβ_pos]), Real.rpow_nonneg hn_pos.le _,
    hle1 (by linarith only [S.hεγ_pos]),
    Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [S.hεγ_eq, S.hβ_alpha, S.hβ_pos]),
    Real.rpow_pos_of_pos hn_pos _, Real.rpow_pos_of_pos hn_pos _,
    hle1 (by linarith only [S.hδ_pos]), Real.one_le_rpow hn_one S.hδ_pos.le, S.hβ_pos.le,
    fun ℓ hℓ => (hW_clean ℓ hℓ).trans (hle1 (by linarith only [S.hεγ_pos])),
    fun ℓ hℓ => (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by positivity))
      (one_le_pow₀ (by norm_num))).trans
        ((h2γ₁ ℓ hℓ).trans (hle1 (by linarith only [S.hεsh_pos]))),
    fun ℓ hℓ => ?_⟩
  have lb := S.layerBounds hn1 hℓ
  have hsh := S.sh1_pow_le lb.hrraw_le
  have h2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by have := lb.hrnext_le; omega : 2 * widthAt S.s (ℓ + 1) + 2 ≤ 2 * S.rNext + 2)) (S.s + 1)
  dsimp only [ApproxParams.shrunkStepSpread, ApproxParams.rRawAt, ParamSetup.mkP, mkApproxParams]
    at hsh ⊢
  exact ((by gcongr : _ ≤ (n : ℝ) ^ (-S.ε_sh) * S.C_sh1 *
    ((2 : ℝ) ^ (2 * S.rNext + 2)) ^ (S.s + 1)).trans_eq (by ring)).trans hN_sh2

/-- Asymptotic instantiation of `ParamSetup.AsympCore`. -/
private theorem ParamSetup.eventually_asympCore : ∀ᶠ n : ℕ in atTop, S.AsympCore n := by
  have hexp_W : ((S.rPos ^ 2 : ℕ) : ℝ) * S.δ + (-S.ε_γ) + (S.rPos : ℝ) * (S.δ / 2) <
      -(S.ε_γ / 2) := by
    cast_nlinarith [S.rPos_sq_mul_δ_le_s, S.hδ_γ, S.hεγ_pos, S.hδ_pos]
  filter_upwards [eventually_ge_atTop (2 * k),
    eventually_mul_rpow_le (C := ((2 : ℝ) ^ (2 * S.s * S.rD + 1)) ^ S.s)
      (e := -S.ε_γ) (t := 1) (by linarith only [S.hεγ_pos]) zero_lt_one,
    Cslib.eventually_mul_rpow_le_rpow hexp_W ((1 + S.C_M) * (2 : ℝ) ^ (S.rRawMax + S.rPos)),
    Cslib.eventually_mul_rpow_le_rpow (a := -S.ε_sh) (b := -(S.ε_sh / 4))
      (by linarith only [S.hεsh_pos]) ((2 : ℝ) ^ S.rNext * S.C_sh1),
    Cslib.eventually_mul_rpow_le_rpow (a := -S.ε_sh) (b := -S.ε_γ)
      (by rw [S.hεsh_eq, S.hεγ_eq]; linarith only [S.hβ_pos])
      (S.C_sh1 * ((2 : ℝ) ^ (2 * S.rNext + 2)) ^ (S.s + 1))] with
    n h2k hN_D0 hN_W hN_γ₁ hN_sh2
  have hn1 : 1 ≤ n := by have := S.hk; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hW : ∀ ℓ < d, (S.mkP n).cleanStepWeight ℓ ≤ (n : ℝ) ^ (-(S.ε_γ / 2)) := fun ℓ hℓ => by
    have lb := S.layerBounds hn1 hℓ
    have h1M := S.one_add_cleanSpreadBound_le hn1 hℓ
    have hτp := S.τ_inv_pow_le hn1 hℓ
    have hM0 := S.cleanBound_nonneg (ℓ := ℓ) hn1
    have h2p : (2 : ℝ) ^ (S.s * widthAt S.s ℓ + S.s * ((S.mkP n).rPosAt ℓ + widthAt S.s ℓ) +
        (S.mkP n).rPosAt ℓ) ≤ (2 : ℝ) ^ (S.rRawMax + S.rPos) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add lb.hrraw_le lb.hrp_le)
    dsimp only [ApproxParams.cleanStepWeight, ParamSetup.mkP, mkApproxParams] at h1M hτp hM0 h2p ⊢
    exact ((by gcongr : _ ≤ ((1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) *
      (2 : ℝ) ^ (S.rRawMax + S.rPos) * (n : ℝ) ^ (-S.ε_γ) *
      (n : ℝ) ^ ((S.rPos : ℝ) * (S.δ / 2))).trans_eq (by real_log)).trans hN_W
  have hW_clean : ∀ ℓ < d,
      (2 : ℝ) ^ (S.s * widthAt S.s ℓ + S.s * ((S.mkP n).rPosAt ℓ + widthAt S.s ℓ) +
        (S.mkP n).rPosAt ℓ) * (S.mkP n).γ * (S.mkP n).τ⁻¹ ^ (S.mkP n).rPosAt ℓ ≤
        (n : ℝ) ^ (-(S.ε_γ / 2)) := fun ℓ hℓ => by
    have hM0 := S.cleanBound_nonneg (ℓ := ℓ) hn1
    have hw := hW ℓ hℓ
    dsimp only [ApproxParams.cleanStepWeight, ParamSetup.mkP, mkApproxParams] at hM0 hw ⊢
    exact (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hM0)).trans
      (by simpa only [← mul_assoc] using hw)
  have h2γ₁ : ∀ ℓ < d, (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (S.mkP n).shrunkStepSpread ℓ ≤
      (n : ℝ) ^ (-(S.ε_sh / 4)) := fun ℓ hℓ => by
    have lb := S.layerBounds hn1 hℓ
    have hsh := S.sh1_pow_le lb.hrraw_le
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) lb.hrnext_le
    dsimp only [ApproxParams.shrunkStepSpread, ApproxParams.rRawAt, ParamSetup.mkP, mkApproxParams]
      at hsh ⊢
    exact ((by gcongr : _ ≤ (2 : ℝ) ^ S.rNext * ((n : ℝ) ^ (-S.ε_sh) * S.C_sh1)).trans_eq
      (by ring)).trans hN_γ₁
  have hStepOK := S.paramsStepOK_of_layer_bounds h2k hW_clean h2γ₁ hN_sh2
  refine ⟨h2k, hStepOK, fun ℓ hℓ => ?_, hW, fun ℓ hℓ => ?_, h2γ₁⟩
  · have h2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * S.s) (widthAt_mono S.hs1 hℓ.le)) 1)) S.s
    dsimp only [ApproxParams.d0Weight, ParamSetup.mkP, mkApproxParams]
    linarith only [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le (-S.ε_γ)), hN_D0]
  · have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : (S.mkP n).rPosAt ℓ ≤ S.s * widthAt S.s ℓ +
        S.s * ((S.mkP n).rPosAt ℓ + widthAt S.s ℓ) + (S.mkP n).rPosAt ℓ)
    have hτ1 : 1 ≤ (S.mkP n).τ⁻¹ ^ (S.mkP n).rPosAt ℓ :=
      one_le_pow₀ ((one_le_inv₀ hStepOK.hτ0).mpr hStepOK.hτ1)
    exact (le_mul_of_one_le_right (mul_nonneg (by positivity) hStepOK.hγ0) hτ1).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hStepOK.hγ0)
        (pow_nonneg (inv_nonneg.mpr hStepOK.hτ0.le) _)).trans (hW_clean ℓ hℓ))

/-- Core asymptotic bounds: `AsympCore`, vertex-size, batch-parameter, and final DNF bounds. -/
private theorem ParamSetup.eventually_stepOK_core :
    ∀ᶠ n : ℕ in atTop,
      let P := S.mkP n
      S.AsympCore n ∧
      (2 : ℝ) * (4 : ℝ) ^ d ≤ (n : ℝ) ^ S.βStep ∧
      4 * (k : ℝ) ≤ sizeThresh n S.βStep d ∧
      8 / (sizeThresh n S.βStep d * P.q) ≤ δLayer d ε / 12 ∧
      (∀ ℓ < d, (P.rPosAt ℓ : ℝ) ≤ P.τ * P.L ∧
        (2 : ℝ) ^ (P.rRawAt ℓ + P.rPosAt ℓ) * P.γ * P.τ⁻¹ ^ P.rPosAt ℓ ≤ P.τ) ∧
      P.γ ≤ ε / 16 ∧
      (2 : ℝ) ^ S.rD * (2 * (k : ℝ)) ^ k *
        (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * S.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
  have h1s : 1 + S.rPos ≤ S.s * S.rPos ^ 2 + S.rPos :=
    Nat.add_le_add_right (Nat.mul_pos S.hs1 (Nat.pow_pos (rPosMax_pos S.hs1))) _
  have hδ_exp : -S.ε_γ + (S.rPos : ℝ) * (S.δ / 2) < -(S.δ / 2) := by
    cast_nlinarith [h1s, S.hδ_γ, S.hδ_pos, S.hεγ_pos]
  filter_upwards [S.eventually_asympCore,
    ((tendsto_rpow_atTop S.hβ_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((2 : ℝ) * (4 : ℝ) ^ d),
    ((tendsto_rpow_atTop (show 0 < 1 - (d : ℝ) * S.βStep by
      cast_linarith [S.hβ_pos, S.hβ_quarter])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * (k : ℝ) * (4 : ℝ) ^ d),
    eventually_mul_rpow_le (C := 8 * (4 : ℝ) ^ d)
      (e := -(1 - ((d + 1 : ℕ) : ℝ) * S.βStep)) (t := δLayer d ε / 12)
      (by linarith only [S.hβ_quarter]) (by linarith only [S.hδl_pos]),
    ((tendsto_rpow_atTop (show 0 < S.δ / 2 by linarith only [S.hδ_pos])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (S.rPos : ℝ),
    Cslib.eventually_mul_rpow_le_rpow hδ_exp ((2 : ℝ) ^ (S.rRawMax + S.rPos)),
    eventually_mul_rpow_le (C := 1) (e := -S.ε_γ) (t := ε / 16)
      (by linarith only [S.hεγ_pos]) (by linarith only [S.hε]),
    eventually_mul_rpow_le (C := (2 : ℝ) ^ S.rD * (2 * (k : ℝ)) ^ k)
      (e := (((d + 1 : ℕ) : ℝ) * S.βStep) * (k : ℝ) - 1)
      (t := ε / 16) (by linarith only [S.hβ_eta, S.hη₀_half]) (by linarith only [S.hε])] with
    n hCore hN₁ hN₂ hN₃ hN₆ hN₇ hN₂₂ hN₂₃
  dsimp only [Function.comp_apply] at hN₂ hN₆
  have hn1 := S.hn1 hCore
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  refine ⟨hCore, hN₁, ?_,
    (by dsimp only [sizeThresh, ParamSetup.mkP, mkApproxParams]
        real_log : _ = _).trans_le hN₃,
    fun ℓ hℓ => ?_, by simpa [ParamSetup.mkP, mkApproxParams] using hN₂₂,
    (mul_le_of_le_one_right (by positivity) hCore.hStepOK.hγ1).trans hN₂₃⟩
  · simpa only [sizeThresh, one_div_pow, one_div_mul_eq_div] using
      (le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ d)).mpr hN₂
  · have lb := S.layerBounds hn1 hℓ
    have hτp := S.τ_inv_pow_le hn1 hℓ
    have h2p := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add lb.hrraw_le lb.hrp_le)
    refine ⟨((Nat.cast_le.mpr lb.hrp_le).trans hN₆).trans_eq (by
      dsimp only [ParamSetup.mkP, mkApproxParams]
      real_log), ?_⟩
    dsimp only [ParamSetup.mkP, mkApproxParams] at hτp h2p ⊢
    exact ((by gcongr : _ ≤ (2 : ℝ) ^ (S.rRawMax + S.rPos) * (n : ℝ) ^ (-S.ε_γ) *
      (n : ℝ) ^ ((S.rPos : ℝ) * (S.δ / 2))).trans_eq (by real_log)).trans hN₇

/-- Deterministic spread-parameter bound on `P.rawMaxSpread ℓ` inside `eventually_shrink_err`. -/
private theorem ParamSetup.shrink_M_both_le {n ℓ : ℕ} (hCore : S.AsympCore n) (hℓ : ℓ < d) :
    (S.mkP n).rawMaxSpread ℓ ≤ S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
  have hn1 := S.hn1 hCore
  have lb := S.layerBounds hn1 hℓ
  have hn_pos := lb.hn_pos
  set E : ℝ := (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ)
  have h1C := S.one_add_C_M_le_C_Mboth
  have hCM0 : (0 : ℝ) ≤ S.C_M := by positivity
  have hγ_le : (S.mkP n).γ ≤ S.C_Mboth * E :=
    hCore.hStepOK.hγ1.trans (one_le_mul_of_one_le_of_one_le (by linarith only [h1C, hCM0])
      (Real.one_le_rpow lb.hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)))
  have hM_le : (S.mkP n).cleanBound ℓ ≤ S.C_Mboth * E :=
    (S.cleanSpreadBound_le hn1 hℓ).trans <| mul_le_mul (by linarith only [h1C])
      (Real.rpow_le_rpow_of_exponent_le lb.hn_one S.rPos_sq_mul_δ_le_s) (by positivity)
      (by linarith only [h1C, hCM0])
  have hdom_le : ((2 : ℝ) ^ (2 * (2 * (S.mkP n).rRawAt ℓ) + 2) *
        (1 + (S.mkP n).cleanBound ℓ)) ^ S.s *
        ((2 : ℝ) ^ (S.mkP n).rRawAt ℓ * (S.mkP n).d0Weight ℓ) ≤ S.C_Mboth * E := by
    have hM0 := S.cleanBound_nonneg (ℓ := ℓ) hn1
    have h1M := S.one_add_cleanSpreadBound_le hn1 hℓ
    have hD0 := hCore.hD0W ℓ hℓ
    have h2a := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := lb.hrraw_le; omega : 2 * (2 * (S.mkP n).rRawAt ℓ) + 2 ≤ 2 * (2 * S.rRawMax) + 2)
    have h2b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) lb.hrraw_le
    dsimp only [ApproxParams.d0Weight, ParamSetup.mkP, mkApproxParams] at hM0 h1M hD0 h2a h2b ⊢
    exact (by gcongr : _ ≤ ((2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) *
      ((1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ))) ^ S.s *
      ((2 : ℝ) ^ S.rRawMax * 2)).trans_eq (by real_log [E])
  exact max_le (max_le hγ_le hdom_le) (max_le hγ_le hM_le)

/-- Per-layer shrinkage moment nonnegativity and upper bound given `hN`. -/
private theorem ParamSetup.shrink_inner_le {n ℓ : ℕ} (hCore : S.AsympCore n) (hℓ : ℓ < d)
    (hN : shrinkConst S.m S.rRawMax * (3 * S.C_Mboth) *
      (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ + S.ε_sh) ≤
        (n : ℝ) ^ (-(S.βStep / 4))) :
    0 ≤ (S.mkP n).shrinkTerm ℓ ∧
      (S.mkP n).shrinkTerm ℓ ≤ (n : ℝ) ^ (-((S.m : ℝ) * (S.βStep / 4))) := by
  have hn1 := S.hn1 hCore
  have lb := S.layerBounds hn1 hℓ
  have hn_pos := lb.hn_pos
  set M_both := (S.mkP n).rawMaxSpread ℓ
  have hMb0 : 0 ≤ M_both := hCore.hStepOK.hγ0.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMb_le := S.shrink_M_both_le hCore hℓ
  have h1n : (1 : ℝ) ≤ S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    one_le_mul_of_one_le_of_one_le
      (by linarith only [S.one_add_C_M_le_C_Mboth, show (0 : ℝ) ≤ S.C_M by positivity])
      (Real.one_le_rpow lb.hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le))
  have hp_le_q : (n : ℝ) ^ (-cliqueAlpha k) ≤ (n : ℝ) ^ (-S.βStep) :=
    Real.rpow_le_rpow_of_exponent_le lb.hn_one (by linarith only [S.hβ_alpha, S.hβ_pos])
  have hsum_le : (n : ℝ) ^ (-S.βStep) * M_both + (n : ℝ) ^ (-cliqueAlpha k) * (1 + M_both) ≤
      3 * S.C_Mboth * (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    calc _ ≤ (n : ℝ) ^ (-S.βStep) * M_both + (n : ℝ) ^ (-S.βStep) * (1 + M_both) := by gcongr
      _ = (n : ℝ) ^ (-S.βStep) * (1 + 2 * M_both) := by ring
      _ ≤ (n : ℝ) ^ (-S.βStep) *
            (3 * S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hMb_le, h1n]) (by positivity)
      _ = _ := by real_log
  set base : ℝ := shrinkConst S.m ((S.mkP n).rRawAt ℓ) *
    ((n : ℝ) ^ (-S.βStep) * M_both + (n : ℝ) ^ (-cliqueAlpha k) * (1 + M_both)) /
    (n : ℝ) ^ (-S.ε_sh)
  have hbase_nn : 0 ≤ base :=
    div_nonneg (mul_nonneg (shrinkConst_nonneg _ _) (by positivity)) (by positivity)
  have hbase : base ≤ (n : ℝ) ^ (-(S.βStep / 4)) :=
    calc base ≤ shrinkConst S.m S.rRawMax *
            (3 * S.C_Mboth * (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) /
            (n : ℝ) ^ (-S.ε_sh) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (shrinkConst_mono lb.hrraw_le) hsum_le (by positivity)
              (shrinkConst_nonneg _ _)) (by positivity)
      _ = shrinkConst S.m S.rRawMax * (3 * S.C_Mboth) *
            ((n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) / (n : ℝ) ^ (-S.ε_sh)) := by
          ring
      _ = shrinkConst S.m S.rRawMax * (3 * S.C_Mboth) *
            (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ + S.ε_sh) := by
          congr 1
          real_log
      _ ≤ (n : ℝ) ^ (-(S.βStep / 4)) := hN
  exact ⟨pow_nonneg hbase_nn S.m, (pow_le_pow_left₀ hbase_nn hbase S.m).trans_eq (by real_log)⟩

/-- Convert a raw shrinkage-probability power bound into unplanted and planted layer budgets. -/
private theorem ParamSetup.shrink_planted_of_raw_le {n : ℕ} {shProb : ℝ}
    (h2k : 2 * k ≤ n) (hStepOK : ParamsStepOK n (S.mkP n))
    (hsh_raw : shProb ≤ (2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
      (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) - (S.m : ℝ) * (S.βStep / 4)))
    (hN₁₄ : ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
      (2 * ((2 : ℝ) ^ S.rRawMax) * ((2 : ℝ) ^ S.rRawMax)) * (n : ℝ) ^ (-1 : ℝ) ≤ δLayer d ε / 12) :
    shProb ≤ δLayer d ε / 12 ∧
      (n : ℝ) ^ k * shProb ≤ (δLayer d ε / 12) * (((S.mkP n).q ^ k) ^ d * (n.choose k : ℝ)) := by
  have hn1 : 1 ≤ n := by have := S.hk; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hch_lo : (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ (n.choose k : ℝ) := by
    have hsub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      cast_linarith
    exact ((show _ = ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) by rw [div_pow, div_div]).trans_le
      (by gcongr)).trans (choose_ge_sub_pow_div_factorial (by omega))
  have hexp_sh : ((d : ℝ) * S.βStep * (k : ℝ)) + (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) -
      (S.m : ℝ) * (S.βStep / 4)) ≤ -1 := by
    have hm1 := S.hm_gap.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg S.m))
    have hd1 : (d : ℝ) * S.βStep * (k : ℝ) ≤ S.η₀ / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ d) S.hβ_pos.le) (Nat.cast_nonneg k)).trans S.hβ_eta
    linarith only [hm1, hd1, S.hη₀_pos, S.hβ_pos, S.hη₀_half]
  set C_shFin : ℝ := ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
    (2 * ((2 : ℝ) ^ S.rRawMax) * ((2 : ℝ) ^ S.rRawMax))
  have hq0 := hStepOK.hq0
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hplanted : (n : ℝ) ^ k * shProb ≤
      (δLayer d ε / 12) * (((S.mkP n).q ^ k) ^ d * (n.choose k : ℝ)) :=
    calc _ ≤ (n : ℝ) ^ k * ((2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
            (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) - (S.m : ℝ) * (S.βStep / 4))) :=
          mul_le_mul_of_nonneg_left hsh_raw (by positivity)
      _ ≤ (C_shFin * (n : ℝ) ^ (-1 : ℝ)) * (((S.mkP n).q ^ k) ^ d * ((n : ℝ) ^ k /
            ((2 : ℝ) ^ k * (k.factorial : ℝ)))) := by
          dsimp only [ParamSetup.mkP, mkApproxParams]
          real_log [C_shFin, hexp_sh]
      _ ≤ (δLayer d ε / 12) * (((S.mkP n).q ^ k) ^ d * (n.choose k : ℝ)) :=
          mul_le_mul hN₁₄ (mul_le_mul_of_nonneg_left hch_lo (by positivity))
            (by positivity) (by linarith only [S.hδl_pos])
  have hqle : ((S.mkP n).q ^ k) ^ d * (n.choose k : ℝ) ≤ (n : ℝ) ^ k :=
    (mul_le_mul (pow_le_one₀ (pow_nonneg hq0 _) (pow_le_one₀ hq0 hStepOK.hq1))
      ((Nat.choose_le_pow_div (α := ℝ) k n).trans
        (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)))
      (Nat.cast_nonneg _) zero_le_one).trans (one_mul _).le
  exact ⟨le_of_mul_le_mul_left (hplanted.trans (mul_comm ((n : ℝ) ^ k) _ ▸
    mul_le_mul_of_nonneg_left hqle (by linarith only [S.hδl_pos]))) (pow_pos hn_pos k), hplanted⟩

/-- Asymptotic shrinkage-failure error bound (`hshrink_err`). -/
private theorem ParamSetup.eventually_shrink_err :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (S.mkP n).shrinkProb n g ℓ ≤ δLayer d ε / 12 ∧
          (n : ℝ) ^ k * (S.mkP n).shrinkProb n g ℓ ≤
            (δLayer d ε / 12) * (((S.mkP n).q ^ k) ^ d * (n.choose k : ℝ)) := by
  set C_shFin : ℝ := ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
    (2 * ((2 : ℝ) ^ S.rRawMax) * ((2 : ℝ) ^ S.rRawMax))
  filter_upwards [Cslib.eventually_mul_rpow_le_rpow
      (a := -S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ + S.ε_sh) (b := -(S.βStep / 4))
      (by rw [S.hεsh_eq]; linarith only [S.hδ_β, S.hβ_pos])
      (shrinkConst S.m S.rRawMax * (3 * S.C_Mboth)),
    eventually_mul_rpow_le (C := C_shFin) (e := -1) (t := δLayer d ε / 12)
      (by norm_num) (by linarith only [S.hδl_pos])] with n hN₁₃ hN₁₄ g hg hCore ℓ hℓ
  have hn1 := S.hn1 hCore
  have lb := S.layerBounds hn1 hℓ
  have hn_pos := lb.hn_pos
  have hsq_le := sq_add_one_pow_le hn1 lb.hrraw_le
  have h1r : (1 : ℝ) ≤ (2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow lb.hn_one (by positivity))
  have h1p : 1 + ((n ^ 2 + 1 : ℝ) ^ (S.mkP n).rRawAt ℓ) ≤
      2 * ((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ))) := by linarith only [hsq_le, h1r]
  obtain ⟨hst0, hpow_m⟩ := S.shrink_inner_le hCore hℓ hN₁₃
  have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le lb.hn_one (by linarith only [S.hη₀_pos, S.hη₀_le]))
  exact S.shrink_planted_of_raw_le hCore.h2k hCore.hStepOK (by
    calc (S.mkP n).shrinkProb n g ℓ
        ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) *
            (2 * ((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ)))) *
            ((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ))) *
            (n : ℝ) ^ (-((S.m : ℝ) * (S.βStep / 4))) := by
          dsimp only [ApproxParams.shrinkProb]
          gcongr
      _ = _ := by real_log) hN₁₄

/-- Shared asymptotic budget combinator unifying the four truncation and node-weight budgets. -/
private theorem ParamSetup.eventually_eval_budget {R : ℕ} {a b c target t : ℝ}
    {r : ℕ → ℕ → ℕ} {term : ℕ → ℕ → ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (htarget : target < 0) (hr : ∀ n, ∀ ℓ < d, r n ℓ ≤ R)
    (hterm : ∀ n, S.AsympCore n → ∀ ℓ < d, term n ℓ ≤ c * (n : ℝ) ^ b)
    (hexp : ((k : ℝ) + 1) / 4 - S.η₀ + a + b ≤ target) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (g : ℝ) * (2 : ℝ) ^ r n ℓ * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ a * term n ℓ ≤ t := by
  filter_upwards [eventually_mul_rpow_le (C := (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * c)
      (e := target) (t := t) htarget ht] with n hN g hg hCore ℓ hℓ
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (S.hn1 hCore)
  have hg_η₀ : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - S.η₀) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [S.hη₀_le]))
  have h2r := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hr n ℓ hℓ)
  calc _ ≤ (g : ℝ) * (2 : ℝ) ^ r n ℓ * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ a * (c * (n : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_left (hterm n hCore ℓ hℓ) (by positivity)
    _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - S.η₀) * (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ a * (c * (n : ℝ) ^ b) := by gcongr
    _ = ((2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * c) *
          ((n : ℝ) ^ (((k : ℝ) + 1) / 4 - S.η₀) * (n : ℝ) ^ a * (n : ℝ) ^ b) := by ring
    _ ≤ ((2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * c) * (n : ℝ) ^ target :=
          mul_le_mul_of_nonneg_left (by real_log [hexp]) (by positivity)
    _ ≤ t := hN

/-- Asymptotic raw-gate truncation-weight error bound (first part of `hraw_eval_err`). -/
private theorem ParamSetup.eventually_raw_trW_err :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (g : ℝ) * (2 : ℝ) ^ (S.mkP n).rRawAt ℓ * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) * S.βStep * (k : ℝ)) * (S.mkP n).rawTruncWeight ℓ ≤
          δLayer d ε / 24 :=
  S.eventually_eval_budget (R := S.rRawMax) (b := -((k : ℝ) + 4)) (c := 4) (target := -1)
    (r := fun n ℓ => (S.mkP n).rRawAt ℓ) (term := fun n ℓ => (S.mkP n).rawTruncWeight ℓ)
    (by norm_num) (by linarith only [S.hδl_pos]) (by norm_num)
    (fun _ _ hℓ => rRaw_mono (widthAt_mono S.hs1 hℓ.le))
    (fun n hCore ℓ hℓ => by
      have hγ0 := hCore.hStepOK.hγ0
      have hτ0 := hCore.hStepOK.hτ0
      have hM0 := S.cleanBound_nonneg (ℓ := ℓ) (S.hn1 hCore)
      exact (weighted_three_pow_le hγ0 (by positivity) (by positivity) (by positivity)
        (by positivity) (hCore.h2γ_pos ℓ hℓ) (S.two_pow_sr_mul_γ_le hCore hℓ) (hCore.hW ℓ hℓ)
        hCore.hStepOK.hγ1 le_rfl (hCore.hD0W ℓ hℓ)).trans <|
          mul_le_mul (by norm_num) (S.pow_s_le_neg_k_add_4 (S.hn1 hCore) le_rfl) (by positivity)
            (by norm_num))
    (by linarith only [S.hβ_eta, S.hη₀_pos, S.hη₀_half])

/-- Asymptotic raw-gate batch-failure error bound (second part of `hraw_eval_err`). -/
private theorem ParamSetup.eventually_raw_batch_err :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (g : ℝ) * (S.mkP n).batchCount n ℓ * (S.mkP n).batchErr n ℓ ≤ δLayer d ε / 24 := by
  have hRpos_pos : 1 ≤ S.rPos := rPosMax_pos S.hs1
  set C_bCnt : ℝ := (2 : ℝ) ^ (S.rRawMax + S.rPos)
  set c_exp : ℝ := 1 / (8 * (S.rPos : ℝ) * (1 + (2 : ℝ) ^ S.rPos))
  set C_bMom : ℝ := C_bCnt * ((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)) ^ S.m
  set b_cnt : ℝ := ((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)
  filter_upwards [eventually_rpow_exp_neg_le (C := 2 * C_bCnt) (b := b_cnt) (c₁ := c_exp)
      (a := S.δ) (t := δLayer d ε / 72) (by positivity) S.hδ_pos (by linarith only [S.hδl_pos]),
    eventually_rpow_exp_neg_le (C := C_bCnt * (2 : ℝ) ^ S.rD) (b := b_cnt + 2 * (S.rD : ℝ))
      (c₁ := c_exp) (a := S.δ / 2) (t := δLayer d ε / 72) (by positivity)
      (by linarith only [S.hδ_pos]) (by linarith only [S.hδl_pos]),
    eventually_mul_rpow_le (C := C_bMom) (e := -1) (t := δLayer d ε / 72)
      (by norm_num) (by linarith only [S.hδl_pos])] with n hN₁₆ hN₁₇ hN₁₈ g hg hCore ℓ hℓ
  have hn1 := S.hn1 hCore
  have lb := S.layerBounds hn1 hℓ
  have hn_pos := lb.hn_pos
  have hn_one := lb.hn_one
  have hgbCnt : (g : ℝ) * (S.mkP n).batchCount n ℓ ≤ C_bCnt * (n : ℝ) ^ b_cnt := by
    have hg1 := hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one
      (by linarith only [S.hη₀_pos, S.hη₀_le] : ((k : ℝ) + 1) / 4 - η ≤ ((k : ℝ) + 1) / 4))
    have := sq_add_one_pow_le hn1 lb.hrraw_le
    have := sq_add_one_pow_le hn1 lb.hrp_le
    dsimp only [ApproxParams.batchCount]
    exact (by gcongr : _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) *
      (((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ))) *
       ((2 : ℝ) ^ S.rPos * (n : ℝ) ^ (2 * (S.rPos : ℝ))))).trans_eq (by real_log [C_bCnt, b_cnt])
  have hexp_mono : ∀ x : ℝ, 0 ≤ x →
      Real.exp (-x / (8 * ((S.mkP n).rPosAt ℓ : ℝ) * (1 + (2 : ℝ) ^ (S.mkP n).rPosAt ℓ))) ≤
        Real.exp (-c_exp * x) := fun x hx => by
    have hrp_pos : 0 < ((S.mkP n).rPosAt ℓ : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos S.s) (widthAt_pos S.hs1 ℓ))
    have : ((S.mkP n).rPosAt ℓ : ℝ) ≤ S.rPos := by exact_mod_cast lb.hrp_le
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) lb.hrp_le
    rw [neg_div, show -c_exp * x = -(x / (8 * (S.rPos : ℝ) * (1 + (2 : ℝ) ^ S.rPos))) by
      dsimp only [c_exp]
      ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hx (by positivity)
      (by gcongr)))
  have hsum : δLayer d ε / 72 + δLayer d ε / 72 + δLayer d ε / 72 ≤ δLayer d ε / 24 := by
    linarith only
  dsimp only [ApproxParams.batchErr]
  rw [show (S.mkP n).s = S.s from rfl, show (S.mkP n).k = k from rfl,
    show (S.mkP n).m = S.m from rfl, mul_add, mul_add]
  refine (add_le_add (add_le_add ?_ ?_) ?_).trans hsum
  · exact ((mul_le_mul hgbCnt (mul_le_mul_of_nonneg_left
      (hexp_mono ((n : ℝ) ^ S.δ) (Real.rpow_nonneg hn_pos.le _)) zero_le_two)
      (by positivity) (by positivity)).trans_eq (by ring)).trans hN₁₆
  · have h2m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
      have := Nat.mul_le_mul_left S.m (Nat.add_le_add lb.hrp_le lb.hr_le)
      omega : 2 * (S.m * ((S.mkP n).rPosAt ℓ + widthAt S.s ℓ) + k.choose 2) + 4 ≤
        2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)
    have hexp_mom : b_cnt + (-((S.m : ℝ) * (S.δ / 2))) ≤ -1 := by
      have hm1 := S.hm_gap.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg S.m))
      dsimp only [b_cnt]
      linarith only [hm1]
    calc _ ≤ (C_bCnt * (n : ℝ) ^ b_cnt) *
            ((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4) *
              (n : ℝ) ^ (-(S.δ / 2))) ^ S.m :=
          mul_le_mul hgbCnt (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right h2m (Real.rpow_nonneg hn_pos.le _)) S.m)
            (by positivity) (by positivity)
      _ ≤ C_bMom * (n : ℝ) ^ (-1 : ℝ) := by real_log [C_bMom, C_bCnt, b_cnt, hexp_mom]
      _ ≤ δLayer d ε / 72 := hN₁₈
  · have hτL : (S.mkP n).τ * (S.mkP n).L = (n : ℝ) ^ (S.δ / 2) := by
      dsimp only [ParamSetup.mkP, mkApproxParams]
      real_log
    have hexp := (hexp_mono ((S.mkP n).τ * (S.mkP n).L)
      (mul_nonneg hCore.hStepOK.hτ0.le (Real.rpow_nonneg hn_pos.le _))).trans_eq (by rw [hτL])
    exact ((mul_le_mul hgbCnt (mul_le_mul (sq_add_one_pow_le hn1 lb.hr_le) hexp
      (Real.exp_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
      (by real_log [C_bCnt, b_cnt])).trans hN₁₇

/-- Asymptotic restriction-eval error bound (`hrestr_eval_err`). -/
private theorem ParamSetup.eventually_restr_eval_err :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (g : ℝ) * (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) * S.βStep * (k : ℝ)) * (S.mkP n).restrTruncWeight ℓ ≤
          δLayer d ε / 12 :=
  S.eventually_eval_budget (R := S.rNext) (b := -((k : ℝ) + 4)) (c := 3) (target := -1)
    (r := fun _ ℓ => widthAt S.s (ℓ + 1)) (term := fun n ℓ => (S.mkP n).restrTruncWeight ℓ)
    (by norm_num) (by linarith only [S.hδl_pos]) (by norm_num)
    (fun _ _ hℓ => widthAt_mono S.hs1 (Nat.succ_le_succ hℓ.le))
    (fun n hCore ℓ hℓ => by
      have hγsh0 := hCore.hStepOK.hγsh0
      have hγsh1 : (S.mkP n).γShrunk ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (S.hn1 hCore))
          (by linarith only [S.hεsh_pos])
      have h2γsh := (S.two_pow_mul_γShrunk_le hγsh0).trans (hCore.h2γ₁ ℓ hℓ)
      exact (weighted_three_pow_le hγsh0.le (by positivity) (by positivity) (by positivity)
        (by positivity) h2γsh h2γsh (hCore.h2γ₁ ℓ hℓ) hγsh1 le_rfl
        (hCore.hStepOK.hγ_sh_sm ℓ hℓ)).trans <|
          mul_le_mul (by norm_num) (S.pow_s_le_neg_k_add_4 (e := S.ε_sh / 4) (S.hn1 hCore)
            (by rw [S.hεγ_eq, S.hεsh_eq]; linarith only [S.hβ_pos])) (by positivity) (by norm_num))
    (by linarith only [S.hβ_eta, S.hη₀_pos, S.hη₀_half])

/-- Asymptotic raw smallness error bound (`hraw_small_err`). -/
private theorem ParamSetup.eventually_raw_small_err :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (g : ℝ) * (2 : ℝ) ^ (S.mkP n).rRawAt ℓ * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) * S.βStep * (k : ℝ) - ((k : ℝ) + 1) / 4) *
          (S.mkP n).rawNodesWeight ℓ ≤ δLayer d ε / 12 :=
  S.eventually_eval_budget (R := S.rRawMax) (b := ((S.rPos ^ 2 : ℕ) : ℝ) * S.δ)
    (c := (2 + 2 * (1 + S.C_M)) * (2 : ℝ) ^ S.s) (target := -(S.η₀ / 2))
    (r := fun n ℓ => (S.mkP n).rRawAt ℓ) (term := fun n ℓ => (S.mkP n).rawNodesWeight ℓ)
    (by positivity) (by linarith only [S.hδl_pos]) (by linarith only [S.hη₀_pos])
    (fun _ _ hℓ => rRaw_mono (widthAt_mono S.hs1 hℓ.le))
    (fun n hCore ℓ hℓ => by
      have hn1 := S.hn1 hCore
      have hγ0 := hCore.hStepOK.hγ0
      have hτ0 := hCore.hStepOK.hτ0
      have hM0 := S.cleanBound_nonneg (ℓ := ℓ) hn1
      have hε1 : (n : ℝ) ^ (-(S.ε_γ / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1)
          (by linarith only [S.hεγ_pos])
      have h1n := S.one_le_rpow_rPos_sq hn1
      have hD1M := mul_le_mul (hCore.hD0W ℓ hℓ) (S.one_add_cleanSpreadBound_le hn1 hℓ)
        (by linarith only [hM0]) (by norm_num)
      dsimp only [ApproxParams.rawNodesWeight]
      rw [← mul_assoc ((S.mkP n).d0Weight ℓ), show (S.mkP n).s = S.s from rfl]
      exact (weighted_three_pow_le (b := 2) hγ0 (by positivity) (by positivity)
        (by positivity) (by positivity) (by linarith only [hCore.h2γ_pos ℓ hℓ, hε1])
        (by linarith only [S.two_pow_sr_mul_γ_le hCore hℓ, hε1])
        (by linarith only [hCore.hW ℓ hℓ, hε1]) (hCore.hStepOK.hγ1.trans h1n) h1n hD1M).trans_eq
          (by ring))
    (by linarith only [S.rPos_sq_mul_δ_le_s, S.hδ_η, S.hβ_eta, S.hη₀_pos])

/-- Asymptotic restricted smallness error bound (`hrestr_small_err`). -/
private theorem ParamSetup.eventually_restr_small_err :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      S.AsympCore n → ∀ ℓ < d,
        (g : ℝ) * (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) * S.βStep * (k : ℝ) - ((k : ℝ) + 1) / 4) *
          (S.mkP n).restrNodesWeight ℓ ≤ δLayer d ε / 12 :=
  S.eventually_eval_budget (R := S.rNext) (b := 0) (c := 3 * (2 : ℝ) ^ S.s)
    (target := -(S.η₀ / 2)) (r := fun _ ℓ => widthAt S.s (ℓ + 1))
    (term := fun n ℓ => (S.mkP n).restrNodesWeight ℓ)
    (by positivity) (by linarith only [S.hδl_pos]) (by linarith only [S.hη₀_pos])
    (fun _ _ hℓ => widthAt_mono S.hs1 (Nat.succ_le_succ hℓ.le))
    (fun n hCore ℓ hℓ => by
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (S.hn1 hCore)
      have hγsh0 := hCore.hStepOK.hγsh0
      have hγsh1 : (S.mkP n).γShrunk ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith only [S.hεsh_pos])
      have h2γ₁ : (2 : ℝ) ^ widthAt S.s (ℓ + 1) * (S.mkP n).shrunkStepSpread ℓ ≤ 1 :=
        (hCore.h2γ₁ ℓ hℓ).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith only [S.hεsh_pos]))
      have h2γsh := (S.two_pow_mul_γShrunk_le hγsh0).trans h2γ₁
      dsimp only [ApproxParams.restrNodesWeight]
      rw [Real.rpow_zero, mul_one, show (S.mkP n).s = S.s from rfl]
      exact (weighted_three_pow_le (b := 2) hγsh0.le (by positivity) (by positivity) (by positivity)
        (by positivity) (by linarith only [h2γsh]) (by linarith only [h2γsh])
        (by linarith only [h2γ₁]) hγsh1 le_rfl (hCore.hStepOK.hγ_sh_sm ℓ hℓ)).trans_eq (by ring))
    (by linarith only [S.hβ_eta, S.hη₀_pos])

end ParamSetupLemmas

/-- Asymptotic instantiation of `ParamsLayerBudget` together with the final output-DNF error
bounds for all sufficiently large `n` and all gate counts `g ≤ n ^ ((k + 1) / 4 - η)`. -/
private theorem exists_paramsLayerBudget {k d : ℕ} {η ε : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (s m : ℕ) (βStep ε_γ ε_sh δ : ℝ) (N : ℕ),
      0 < βStep ∧ ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 4 ∧
      ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        let P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
        ParamsLayerBudget n g P (ε / (8 * ((d + 1 : ℕ) : ℝ))) ∧
        P.γ ≤ ε / 16 ∧
        (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
  have hα_pos : 0 < cliqueAlpha k := cliqueAlpha_pos (by omega)
  set η₀ : ℝ := min η (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min hη (by norm_num)
  set βStep : ℝ := min (η₀ / (16 * (((d + 1 : ℕ) : ℝ) * (k : ℝ))))
    (min (cliqueAlpha k / 16) (1 / (8 * ((d + 1 : ℕ) : ℝ))))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hβ_pos : 0 < βStep := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβ_quarter : ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 8 :=
    mul_le_div_of_le_div_mul le_rfl (by positivity) (by norm_num) hβ_pos.le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hβ_eta : ((d + 1 : ℕ) : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16 := by
    rw [mul_right_comm]
    exact mul_le_div_of_le_div_mul le_rfl (by positivity) (by norm_num) hβ_pos.le (min_le_left _ _)
  set ε_γ : ℝ := βStep / 8
  set ε_sh : ℝ := βStep / 2
  set s : ℕ := Nat.ceil (((k : ℝ) + 4) / (ε_γ / 2)) + 1
  set R_pos : ℕ := rPosMax s d
  set denom1 : ℝ := ((s * R_pos ^ 2 + R_pos + 1 : ℕ) : ℝ)
  set δ : ℝ := min (min (ε_γ / (4 * denom1)) (βStep / (16 * denom1))) (η₀ / (16 * denom1))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hle_den : ((s * R_pos ^ 2 : ℕ) : ℝ) ≤ denom1 :=
    Nat.cast_le.mpr (by omega : s * R_pos ^ 2 ≤ s * R_pos ^ 2 + R_pos + 1)
  set m : ℕ := Nat.ceil ((3 * (k : ℝ) + 4 * (rRaw s (widthAt s d) : ℝ) + 4 * (R_pos : ℝ) + 10) /
    min (δ / 2) (βStep / 4)) + 1
  let S : ParamSetup k d η ε :=
    ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, min_le_left _ _, min_le_right _ _,
     Nat.succ_le_succ (Nat.zero_le _), hβ_pos, hβ_eta, (min_le_right _ _).trans (min_le_left _ _),
     hβ_quarter, rfl, rfl, le_ceil_add_one_mul (by positivity), hδ_pos,
     mul_le_div_of_le_div_mul (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity) (by norm_num)
       hδ_pos.le ((min_le_left _ _).trans (min_le_left _ _)),
     mul_le_div_of_le_div_mul hle_den (by positivity) (by norm_num) hδ_pos.le
       ((min_le_left _ _).trans (min_le_right _ _)),
     mul_le_div_of_le_div_mul hle_den (by positivity) (by norm_num) hδ_pos.le (min_le_right _ _),
     le_ceil_add_one_mul (lt_min (by positivity) (by positivity))⟩
  refine (eventually_atTop.mp ?_).elim fun N hN =>
    ⟨s, m, βStep, ε_γ, ε_sh, δ, N, hβ_pos, by linarith only [hβ_quarter], hN⟩
  filter_upwards [S.eventually_stepOK_core, S.eventually_shrink_err, S.eventually_raw_trW_err,
    S.eventually_raw_batch_err, S.eventually_restr_eval_err, S.eventually_raw_small_err,
    S.eventually_restr_small_err] with n ⟨hCore, hsz, hk_sm, htail, hbat, hγ_eps, hfin⟩
      hB hC1 hC2 hD hE1 hE2 g hg
  exact ⟨⟨hCore.hStepOK, rfl, rfl, by positivity, hsz, hk_sm, htail, hbat, hB g hg hCore,
    fun ℓ hℓ => (add_le_add (hC1 g hg hCore ℓ hℓ) (hC2 g hg hCore ℓ hℓ)).trans (by linarith only),
    hD g hg hCore, hE1 g hg hCore, hE2 g hg hCore⟩, hγ_eps, hfin⟩

/-! ### Section 3: Vertex-subsample weight concentration (`weight_concentrates`) -/

/-- On `|m - n * Q| < δ * (n * Q)`, the ratio `m.choose k / (n.choose k * Q ^ k)` is within `ε / 8`
of `1`. -/
private theorem abs_one_sub_choose_ratio_le {n m k : ℕ} {Q δ ε : ℝ}
    (hn1 : 1 ≤ n) (hkn : k ≤ n) (hQ0 : 0 < Q) (hδ0 : 0 < δ)
    (hδ_8k : 8 * (k : ℝ) * δ ≤ 1) (hδ_eps : 128 * (k : ℝ) * δ ≤ ε) (hδ_half : δ ≤ 1 / 8)
    (hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q)) (hk_le_n : (k : ℝ) ≤ δ * (n : ℝ))
    (habs_lt : |(m : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)) :
    |1 - (m.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)| ≤ ε / 8 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnQ_pos : 0 < (n : ℝ) * Q := mul_pos hn_pos hQ0
  have habs := abs_lt.mp habs_lt
  have hlo : (1 - δ) * ((n : ℝ) * Q) ≤ (m : ℝ) := by linarith only [habs.1]
  have hkm : k ≤ m := by
    exact_mod_cast (hk_le_half.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ_half])
      hnQ_pos.le)).trans hlo
  have hmch_pos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have h1d_pos : 0 < 1 - δ := by linarith only [hδ_half]
  have h12d_pos : 0 < 1 - 2 * δ := by linarith only [hδ_half]
  have hmsub : (1 - 2 * δ) * ((n : ℝ) * Q) ≤ ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm]
    linarith only [hlo, hk_le_half, mul_pos hδ0 hnQ_pos]
  have hnsub : (1 - δ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn]
    linarith only [hk_le_n]
  set w : ℝ := (m.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
  have hw_lo : (1 - 2 * δ) ^ k ≤ w := by
    have hnum := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmsub k)
      hfac_pos.le).trans (choose_ge_sub_pow_div_factorial hkm)
    real_log [w, hnum, Nat.choose_le_pow_div (α := ℝ) k n]
  have hw_hi : w ≤ ((1 + δ) / (1 - δ)) ^ k := by
    have hnum := (Nat.choose_le_pow_div (α := ℝ) k m).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by linarith only [habs.2] : (m : ℝ) ≤ (1 + δ) * ((n : ℝ) * Q)) k) hfac_pos.le)
    have hden := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnsub k)
      hfac_pos.le).trans (choose_ge_sub_pow_div_factorial hkn)
    real_log [w, hnum, hden]
  have hbern : ∀ t : ℝ, t ≤ 1 → 1 - (k : ℝ) * t ≤ (1 - t) ^ k := fun t ht => by
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -t) (by linarith only [ht]) k
  have hkδ0 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ0.le
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hrat : (1 + δ) / (1 - δ) ≤ (1 - 3 * δ)⁻¹ := by
      rw [div_le_iff₀ h1d_pos, le_inv_mul_iff₀ (by linarith only [hδ_half])]
      nlinarith only [hδ0, sq_nonneg δ]
    have hpow_hi : ((1 + δ) / (1 - δ)) ^ k ≤ ((1 - 3 * δ) ^ k)⁻¹ :=
      inv_pow (1 - 3 * δ) k ▸ pow_le_pow_left₀ (by positivity) hrat k
    have hb := hbern (3 * δ) (by linarith only [hδ_half])
    have hinv_le : ((1 - 3 * δ) ^ k)⁻¹ ≤ 1 + 6 * (k : ℝ) * δ := by
      rw [inv_le_iff_one_le_mul₀ (by nlinarith only [hb, hδ_8k]), mul_comm]
      nlinarith only [hb, hkδ0, hδ_8k]
    linarith only [hw_hi, hpow_hi, hinv_le, hδ_eps, hkδ0]
  · linarith only [hw_lo, hbern (2 * δ) (by linarith only [hδ_half]), hδ_eps, hkδ0,
      show (k : ℝ) * (2 * δ) = 2 * (k : ℝ) * δ by ring]

/-- Chebyshev bound on `E[w(U') * 1_{¬Good(U')}]` inside `weight_concentrates`. -/
private theorem bernExpect_weight_bad_le {n k : ℕ} {Q δ : ℝ}
    (hkn : k ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ)) (hQ0 : 0 < Q) (hQ1 : Q ≤ 1)
    (hδ_pos : 0 < δ) (hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q)) :
    let Good : Finset (Fin n) → Prop := fun U' => |(U'.card : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)
    let w : Finset (Fin n) → ℝ := fun U' => (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
    bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then w U' else 0) ≤
      4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
  classical
  intro Good w
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [bernExpect_congr (g := fun U' => ((n.choose k : ℝ) * Q ^ k)⁻¹ *
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
        if X ⊆ U' then (if ¬Good U' then (1 : ℝ) else 0) else 0) fun U' _ => by
      rw [← sum_filter, powersetCard_filter_subset_eq_powersetCard (subset_univ U'), sum_const,
        card_powersetCard, nsmul_eq_mul]
      dsimp only [w]
      split_ifs <;> ring,
    bernExpect_mul_const, bernExpect_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ =>
      Q ^ k * (4 / (δ ^ 2 * ((n : ℝ) * Q)))) fun X hX => ?_) (by positivity)).trans_eq ?_
  · have hXk : X.card = k := (mem_powersetCard.mp hX).2
    rw [bernExpect_mul_ind_subset (subset_univ X), hXk, bernExpect_ite_eq_bernProb]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard_c : (((univ : Finset (Fin n)) \ X).card : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin, hXk, Nat.cast_sub hkn]
    refine (bernProb_mono hQ0.le hQ1 fun V' hV' hng => ?_).trans
      ((bernProb_card_dev_ge (t := (δ / 2) * ((n : ℝ) * Q)) _ hQ0.le hQ1
        (by positivity)).trans ?_)
    · have huc : ((X ∪ V').card : ℝ) = (k : ℝ) + (V'.card : ℝ) := by
        rw [card_union_of_disjoint (disjoint_of_subset_right hV' disjoint_sdiff_self_right),
          hXk, Nat.cast_add]
      simp only [Good, not_lt, huc] at hng
      have hkQ : |(k : ℝ) * (1 - Q)| ≤ (δ / 2) * ((n : ℝ) * Q) := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith only [hQ1]))]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg k) (by linarith only [hQ0])).trans hk_le_half
      have htri := abs_add_le ((V'.card : ℝ) - ((n : ℝ) - (k : ℝ)) * Q) ((k : ℝ) * (1 - Q))
      rw [show ((V'.card : ℝ) - ((n : ℝ) - (k : ℝ)) * Q) + (k : ℝ) * (1 - Q) =
        (k : ℝ) + (V'.card : ℝ) - (n : ℝ) * Q by ring] at htri
      rw [hcard_c]
      linarith only [hng, hkQ, htri]
    · rw [hcard_c]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [Nat.cast_nonneg (α := ℝ) k] : (n : ℝ) - (k : ℝ) ≤ (n : ℝ)) hQ0.le)
        (by positivity)).trans_eq (by field_simp [(mul_pos hn_pos hQ0).ne', hδ_pos.ne']; ring)
  · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(mul_pos hch_pos (pow_pos hQ0 k)).ne']

/-- `L¹` concentration of the normalized `k`-subset weight
`w(U') = (#U').choose k / (n.choose k * Q ^ k)` around `1` under `U' ~ Bernoulli(Q)`. -/
private theorem weight_concentrates {k : ℕ} {β_tot ε : ℝ} (hk : 2 ≤ k) (hβ0 : 0 ≤ β_tot)
    (hβ1 : β_tot < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let Q : ℝ := (n : ℝ) ^ (-β_tot)
      bernExpect (univ : Finset (Fin n)) Q (fun U' =>
        |1 - (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)|) ≤ ε / 4 := by
  classical
  set δ : ℝ := min (1 / (8 * (k : ℝ))) (ε / (128 * (k : ℝ)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_8k : 8 * (k : ℝ) * δ ≤ 1 :=
    mul_comm δ _ ▸ (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδ_eps : 128 * (k : ℝ) * δ ≤ ε :=
    mul_comm δ _ ▸ (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ_half : δ ≤ 1 / 8 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by exact_mod_cast (by omega : 8 ≤ 8 * k)))
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (2 * k),
    ((tendsto_rpow_atTop (show 0 < 1 - β_tot by linarith only [hβ1])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * (k : ℝ) / δ),
    eventually_mul_rpow_le (C := 5 / δ ^ 2) (e := -(1 - β_tot)) (t := ε / 8)
      (by linarith only [hβ1]) (by positivity)] with n h2k hN₁ hN₂
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set Q : ℝ := (n : ℝ) ^ (-β_tot)
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hn_pos _
  have hQ1 : Q ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith only [hβ0])
  have hnQ_eq : (n : ℝ) * Q = (n : ℝ) ^ (1 - β_tot) := by real_log [Q]
  have hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q) := by
    linarith only [(div_le_iff₀ hδ_pos).mp (hnQ_eq ▸ hN₁ : 2 * (k : ℝ) / δ ≤ (n : ℝ) * Q)]
  have hk_le_n : (k : ℝ) ≤ δ * (n : ℝ) := by
    nlinarith only [hk_le_half, mul_le_of_le_one_right hn_pos.le hQ1, hn_pos, hδ_pos]
  let Good : Finset (Fin n) → Prop := fun U' => |(U'.card : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)
  let w : Finset (Fin n) → ℝ := fun U' => (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
  have h1 : bernExpect (univ : Finset (Fin n)) Q (fun U' => |1 - w U'|) ≤
      ε / 8 + bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') +
        bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then w U' else 0) := by
    refine (bernExpect_le_bernExpect (g := fun U' => (ε / 8) + (if ¬Good U' then (1 : ℝ) else 0) +
      (if ¬Good U' then w U' else 0)) hQ0.le hQ1 fun U' _ => ?_).trans_eq (by
      rw [bernExpect_add, bernExpect_add, bernExpect_const, bernExpect_ite_eq_bernProb])
    by_cases hG : Good U'
    · simp only [hG, not_true_eq_false, ↓reduceIte, add_zero]
      exact abs_one_sub_choose_ratio_le hn1 (by omega) hQ0 hδ_pos hδ_8k hδ_eps hδ_half
        hk_le_half hk_le_n hG
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      have hw0 : 0 ≤ w U' := div_nonneg (Nat.cast_nonneg _) (by positivity)
      linarith only [abs_le.mpr (⟨by linarith only [hw0], by linarith only [hw0]⟩ :
        -(1 + w U') ≤ 1 - w U' ∧ 1 - w U' ≤ 1 + w U'), hε]
  have hBad1 : bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') ≤
      1 / (δ ^ 2 * ((n : ℝ) * Q)) :=
    (bernProb_mono hQ0.le hQ1 fun _ _ hng => by simpa [Good, not_lt] using hng).trans
      ((bernProb_card_dev_ge univ hQ0.le hQ1 (by positivity)).trans_eq (by
        simp only [card_univ, Fintype.card_fin]
        field_simp [(mul_pos hn_pos hQ0).ne']))
  have htail : 1 / (δ ^ 2 * ((n : ℝ) * Q)) + 4 / (δ ^ 2 * ((n : ℝ) * Q)) ≤ ε / 8 :=
    (show _ = (5 / δ ^ 2) * (n : ℝ) ^ (-(1 - β_tot)) by
      rw [hnQ_eq, Real.rpow_neg hn_pos.le]
      ring).trans_le hN₂
  linarith only [h1, hBad1, bernExpect_weight_bad_le (by omega) hn_pos hQ0 hQ1 hδ_pos hk_le_half,
    htail]

/-! ### Section 4: Main theorems (`rossman_avg_distinguish_le`, `clique_size_lower_bound`) -/

/-- Monotonicity of `layerExpect` restricted to states maintaining `StateValid`. -/
private theorem layerExpect_le_of_stateValid {n g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) {P : ApproxParams}
    (hOK : ParamsStepOK n P) :
    ∀ (m : ℕ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (st : ApproxState n g)
      (f h : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ),
      StateValid prog P U G_ext st → st.level + m ≤ P.d →
      (∀ U_f G_f st_f, StateValid prog P U_f G_f st_f → st_f.level = st.level + m →
        f U_f G_f st_f ≤ h U_f G_f st_f) →
      layerExpect (stepApproxState prog P) m P.p P.q U G_ext st f ≤
        layerExpect (stepApproxState prog P) m P.p P.q U G_ext st h
  | 0, U, G_ext, st, _, _, hval, _, hfh => hfh U G_ext st hval (by simp)
  | m' + 1, U, G_ext, st, f, h, hval, hm', hfh =>
    bernExpect_le_bernExpect hOK.hq0 hOK.hq1 fun U' hU' =>
      bernExpect_le_bernExpect hOK.hp0 hOK.hp1 fun G_step hGstep =>
        layerExpect_le_of_stateValid prog hOK m' U' (G_ext ∪ G_step)
          (stepApproxState prog P U U' G_ext G_step st) f h
          (stepApproxState_valid prog hOK hU' hGstep hval (by omega))
          (by grind) (fun U_f G_f st_f hv hl => hfh U_f G_f st_f hv (by grind))

/-- Elementary layer-budget sum bound: `d * (ε / (8 * (d + 1)) / c) ≤ ε / 8` for `c ≥ 1`. -/
private theorem mul_layerBudget_div_le {d : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : 1 ≤ c) :
    (d : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / c) ≤ ε / 8 := by
  have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
  exact (by gcongr : _ ≤ ((d + 1 : ℕ) : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / 1)).trans_eq
    (by field_simp)

/-- Under `AllAgree`, disagreement between circuit evaluation and the output polarity forces
the output approximator body to evaluate to true. -/
private theorem output_body_eval_of_allAgree_ne_pol {n : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1)
    {G_ext G_in E_X : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ st_d.level)
    (ha : AllAgree C.program G_ext G_in E_X st_d)
    (hne : C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ E_X)) 0 ≠
      (st_d.wireApprox (C.outputs 0)).pol) :
    (st_d.wireApprox (C.outputs 0)).body.eval (G_in ∪ E_X) := by
  by_contra hnb
  exact hne ((ha (C.outputs 0) hout_dep).symm.trans (by simp [SignedPairDNF.eval, hnb]))

/-- Rewriting the unplanted acceptance probability via `layerExpect`. -/
private theorem rossman_unplanted_eq {n : ℕ} (C : Circuit Unbounded.signature (edgeCount n) 1)
    (P : ApproxParams) (d : ℕ) :
    bernProb (univ : Finset (Edge n)) P.p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) =
      layerExpect (stepApproxState C.program P) d P.p P.q univ ∅ (baseApproxState C.program)
        (fun U_d G_ext _ => bernProb (cliqueEdges U_d) P.p (fun G_in =>
          C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true)) := by
  classical
  have h1 := layerExpect_unplanted (stepApproxState C.program P) d P.p P.q univ ∅
    (baseApproxState C.program)
    (fun G => if C.eval Unbounded.interpretation (toBitString G) 0 = true then (1 : ℝ) else 0)
  simp only [empty_union, cliqueEdges_univ] at h1
  rw [← bernExpect_ite_eq_bernProb, ← h1]
  exact congrArg _ (funext fun _ => funext fun _ => funext fun _ => bernExpect_ite_eq_bernProb _)

/-- Rewriting the planted acceptance expectation via `layerExpect`. -/
private theorem rossman_planted_eq {n k d : ℕ} (C : Circuit Unbounded.signature (edgeCount n) 1)
    (P : ApproxParams) (hkn : k ≤ n) (hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ)) :
    bernExpect (univ : Finset (Edge n)) P.p (fun G =>
      sliceProb (univ : Finset (Fin n)) k
        (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) =
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
        layerExpect (stepApproxState C.program P) d P.p P.q univ ∅ (baseApproxState C.program)
          (fun U_d G_ext _ => bernExpect (cliqueEdges U_d) P.p (fun G_in =>
            ∑ X ∈ U_d.powersetCard k,
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 =
                true then (1 : ℝ) else 0)) := by
  classical
  have h1 := layerExpect_planted (stepApproxState C.program P) d k P.p P.q univ ∅
    (baseApproxState C.program)
    (fun G X => if C.eval Unbounded.interpretation
      (toBitString (G ∪ cliqueEdges X)) 0 = true then (1 : ℝ) else 0)
  simp only [empty_union, cliqueEdges_univ] at h1
  rw [bernExpect_congr (g := fun G => (n.choose k : ℝ)⁻¹ *
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G ∪ cliqueEdges X)) 0 = true
        then (1 : ℝ) else 0) fun G _ => by
      unfold sliceProb plantClique
      rw [card_univ, Fintype.card_fin, div_eq_inv_mul, card_filter, Nat.cast_sum]
      exact congrArg _ (sum_congr rfl fun _ _ => by split_ifs <;> simp),
    bernExpect_mul_const, h1, eq_comm, inv_mul_eq_iff_eq_mul₀ hden_pos.ne']
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne']

/-- Pointwise triangle inequality comparing the expected count of `b x = true` against `pol`. -/
private theorem abs_bernExpect_sum_sub_pol_le {α β : Type*}
    (E : Finset α) (I : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Finset α → β → Bool) (pol : Bool) :
    |bernExpect E p (fun G => ∑ x ∈ I, if b G x = true then (1 : ℝ) else 0) -
        (I.card : ℝ) * (if pol then 1 else 0)| ≤
      bernExpect E p (fun G => ∑ x ∈ I, if b G x ≠ pol then (1 : ℝ) else 0) := by
  rw [show (I.card : ℝ) * (if pol then 1 else 0) =
      bernExpect E p (fun _ => ∑ _x ∈ I, if pol then (1 : ℝ) else 0) by
      rw [bernExpect_const, sum_const, nsmul_eq_mul], abs_le]
  have harm : ∀ (f g : Finset α → β → ℝ),
      (∀ G x, f G x ≤ g G x + if b G x ≠ pol then (1 : ℝ) else 0) →
      bernExpect E p (fun G => ∑ x ∈ I, f G x) ≤
        bernExpect E p (fun G => ∑ x ∈ I, g G x) +
        bernExpect E p (fun G => ∑ x ∈ I, if b G x ≠ pol then (1 : ℝ) else 0) := fun f g hle => by
    rw [← bernExpect_add]
    exact bernExpect_le_bernExpect hp0 hp1 fun G _ =>
      (sum_le_sum fun x _ => hle G x).trans_eq (sum_add_distrib ..)
  have hlo := harm (fun _ _ => if pol then (1 : ℝ) else 0)
    (fun G x => if b G x = true then (1 : ℝ) else 0)
    (fun G x => by cases b G x <;> cases pol <;> simp)
  have hhi := harm (fun G x => if b G x = true then (1 : ℝ) else 0)
    (fun _ _ => if pol then (1 : ℝ) else 0)
    (fun G x => by cases b G x <;> cases pol <;> simp)
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Leaf-level unplanted comparison between circuit evaluation and the polarity bit `pol st_d`. -/
private theorem rossman_unplanted_pt_le {n : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams} {ε : ℝ}
    (hOK : ParamsStepOK n P) (hγ_eps : P.γ ≤ ε / 16) (hε : 0 < ε)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ P.d)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hval : StateValid C.program P U_d G_ext st_d) (hlev : st_d.level = P.d) :
    let pol := (st_d.wireApprox (C.outputs 0)).pol
    |bernProb (cliqueEdges U_d) P.p (fun G_in =>
        C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true) -
      (if pol then 1 else 0)| ≤
      bernProb (cliqueEdges U_d) P.p (fun G_in => BadUnplanted C.program G_ext G_in st_d) +
        ε / 16 := by
  classical
  intro pol
  have htri := abs_bernExpect_sum_sub_pol_le (cliqueEdges U_d) ({()} : Finset Unit)
    hOK.hp0 hOK.hp1
    (fun G_in _ => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0) pol
  simp only [sum_singleton, card_singleton, Nat.cast_one, one_mul,
    bernExpect_ite_eq_bernProb] at htri
  refine htri.trans ?_
  by_cases hgood : st_d.allGood = true
  · set F := st_d.wireApprox (C.outputs 0)
    have hwf := hval.wellFormed hgood (C.outputs 0) (hlev.symm ▸ hout_dep)
    refine ((bernProb_mono hOK.hp0 hOK.hp1 fun G_in _ hne => by
      by_cases ha : AllAgree C.program G_ext G_in ∅ st_d
      · have hbody := output_body_eval_of_allAgree_ne_pol C (hlev.symm ▸ hout_dep) ha
          (by simpa only [union_empty] using hne)
        simp only [union_empty] at hbody
        exact Or.inr (let ⟨A, hA, hAG, _⟩ := hbody; ⟨A, hA, hAG⟩)
      · exact Or.inl (Or.inr ha)).trans
      (bernProb_or_le (cliqueEdges U_d) hOK.hp0 hOK.hp1 _ _)).trans <| add_le_add le_rfl <|
        (bernProb_posDNF_eval_le hOK.hp0 hOK.hp1 fun A hA => (hwf.1 A hA).2.2).trans
          ((weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1).trans hγ_eps)
  · have h1 : bernProb (cliqueEdges U_d) P.p
        (fun G_in => BadUnplanted C.program G_ext G_in st_d) = 1 :=
      (bernProb_congr fun _ _ => by simp [BadUnplanted, Bool.eq_false_iff.mpr hgood]).trans
        (bernProb_true _ _)
    rw [h1]
    linarith only [hε, bernProb_le_one (cliqueEdges U_d) hOK.hp0 hOK.hp1
      (fun G_in => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol)]

/-- Unplanted vs. polarity-midpoint bound: `|Unplanted - Mid₁| ≤ ε / 4`. -/
private theorem rossman_unplanted_diff_le {n d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hPd : P.d = d) (hε : 0 < ε)
    (hB : ParamsLayerBudget n (C.program.cost Unbounded.andOrCost) P (ε / (8 * ((d + 1 : ℕ) : ℝ))))
    (hγ_eps : P.γ ≤ ε / 16)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d) :
    let step := stepApproxState C.program P
    let a₀ := baseApproxState C.program
    let pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
    |bernProb (univ : Finset (Edge n)) P.p
        (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) -
      layerExpect step d P.p P.q univ ∅ a₀ (fun _ _ st_d => if pol st_d then 1 else 0)| ≤
        ε / 4 := by
  classical
  intro step a₀ pol
  have hbase_val := baseApproxState_valid C.program hB.toParamsStepOK
  rw [rossman_unplanted_eq C P d]
  refine (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _).trans ?_
  have hle := layerExpect_le_of_stateValid C.program hB.toParamsStepOK d univ ∅ a₀ _ _
    hbase_val (by simp [a₀, hPd]) (fun U_d G_ext st_d hv hl =>
      rossman_unplanted_pt_le C hB.toParamsStepOK hγ_eps hε (hPd ▸ hout_dep) hv
        (by simpa [a₀, hPd] using hl))
  rw [layerExpect_add, layerExpect_const] at hle
  have hms := multiStep_unplanted_le C.program hB d hbase_val (by simp [hPd])
  rw [(bernProb_congr fun G_in _ => iff_false_intro fun h =>
      h.elim (by simp) (fun ha => ha (baseApproxState_allAgree C.program G_in ∅))).trans
      (bernProb_false _ _), zero_add] at hms
  linarith [mul_layerBudget_div_le (d := d) hε (show (1 : ℝ) ≤ 3 by norm_num)]

open scoped Classical in
/-- Pointwise covering inequality for `rossman_final_F_planted_le`. -/
private theorem rossman_final_F_cov {n k : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hkUd : k ≤ U_d.card)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ st_d.level)
    (G_in : Finset (Edge n)) :
    let F := st_d.wireApprox (C.outputs 0)
    let cond : Finset (Edge n) → Finset (Edge n) → Prop := fun A B =>
      B.Nonempty ∧ (RossmanClique.Small k B ∨ ∃ e : Edge n, A = {e})
    ∑ X ∈ U_d.powersetCard k,
      (if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
        then (1 : ℝ) else 0) ≤
      (U_d.card.choose k : ℝ) * (if F.body.dom.eval G_in then (1 : ℝ) else 0) +
      (U_d.card.choose k : ℝ) * ∑ A ∈ F.body.dom,
        sliceProb U_d k (fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) := by
  intro F cond
  have hch_ne : (U_d.card.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkUd).ne'
  have hsp : ∀ (Q : Finset (Fin n) → Prop) [DecidablePred Q],
      (U_d.card.choose k : ℝ) * sliceProb U_d k Q =
        ∑ X ∈ U_d.powersetCard k, if Q X then (1 : ℝ) else 0 := fun Q _ => by
    unfold sliceProb
    rw [mul_div_cancel₀ _ hch_ne, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [mul_sum, show (U_d.card.choose k : ℝ) * (if F.body.dom.eval G_in then (1 : ℝ) else 0) =
      ∑ _X ∈ U_d.powersetCard k, if F.body.dom.eval G_in then (1 : ℝ) else 0 by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]]
  simp_rw [hsp]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have hnn : 0 ≤ ∑ A ∈ F.body.dom,
      if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases h2 : F.body.dom.eval G_in
  · simp only [h2, ↓reduceIte]
    split_ifs <;> linarith only [hnn]
  · simp only [h2, ↓reduceIte, zero_add]
    by_cases h1 : ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
      obtain ⟨A, hA, hAG, _⟩ := h1.2
      have hne : (A ∩ cliqueEdges X).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact h2 ⟨A, hA, fun e he => (mem_union.mp (hAG he)).resolve_right fun hE =>
          notMem_empty e (hemp ▸ mem_inter.mpr ⟨he, hE⟩)⟩
      have hcondA : cond A (A ∩ cliqueEdges X) :=
        ⟨hne, ((by_contra fun hc => h1.1 (Or.inr (Or.inr hc)) :
          AllSmall C.program k G_in (cliqueEdges X) st_d).childSmallOrLit (C.outputs 0)
            hout_dep).imp (fun h => h.1 A hA hAG) (fun h => (h A hA).1)⟩
      simpa [hAG, hcondA] using single_le_sum (f := fun A =>
        if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hA
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      exact hnn

section RossmanPlanted

variable {n k d : ℕ} {ε : ℝ} (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
  (hn1 : 1 ≤ n) (hk : 3 ≤ k) (hPk : P.k = k) (hPd : P.d = d)
  (hPp : P.p = (n : ℝ) ^ (-cliqueAlpha k))
  (hB : ParamsLayerBudget n (C.program.cost Unbounded.andOrCost) P (ε / (8 * ((d + 1 : ℕ) : ℝ))))
  (hγ_eps : P.γ ≤ ε / 16)
  (hfin_plant : (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
    (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16)
  (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d)

include hn1 hk hPk hPd hPp hB hγ_eps hfin_plant hout_dep

open scoped Classical in
/-- Expected planted-clique count where `F.body` evaluates to true on a good pair `(G_in, X)`. -/
private theorem rossman_final_F_planted_le
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hval : StateValid C.program P U_d G_ext st_d) (hlev : st_d.level = d)
    (hgood : st_d.allGood = true) :
    let F := st_d.wireApprox (C.outputs 0)
    bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
      if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
      then (1 : ℝ) else 0) ≤ (ε / 8) * (U_d.card.choose k : ℝ) := by
  intro F
  have hwf := hval.wellFormed hgood (C.outputs 0) (hlev.symm ▸ hout_dep)
  have hkUd : k ≤ U_d.card := hPk ▸ hval.k_le_card hgood
  have hUd_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * P.βStep) ≤ (U_d.card : ℝ) :=
    (half_rpow_le_sizeThresh hn1 hB.hβ0 le_rfl (hPd ▸ hB.hsize_beta)).trans
      (hlev ▸ hval.size_ge hgood)
  let cond : Finset (Edge n) → Finset (Edge n) → Prop :=
    fun A B => B.Nonempty ∧ (RossmanClique.Small k B ∨ ∃ e : Edge n, A = {e})
  have hpot1 : ∀ A ∈ F.body.dom, ∀ B ⊆ A, (verts B).card ≤ k → cond A B →
      (1 : ℝ) ≤ potential k B := fun A _ B hBA _ ⟨hBne, hsm⟩ => by
    rcases hsm with hsmB | ⟨e, rfl⟩
    · exact potential_ge_one_of_nonempty_small hk hBne hsmB
    · rw [eq_of_subset_of_card_le hBA (by rw [card_singleton]; exact card_pos.mpr hBne)]
      by_cases hse : RossmanClique.Small k ({e} : Finset (Edge n))
      · exact potential_ge_one_of_nonempty_small hk (singleton_nonempty e) hse
      · cast_linarith [potential_singleton_ge_of_not_small hk e hse]
  refine (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in _ =>
    rossman_final_F_cov C hkUd (hlev.symm ▸ hout_dep) G_in).trans ?_
  rw [bernExpect_add, bernExpect_mul_const, bernExpect_mul_const, bernExpect_sum,
    bernExpect_ite_eq_bernProb]
  have hT1 : bernProb (cliqueEdges U_d) P.p (fun G_in => F.body.dom.eval G_in) ≤ ε / 16 :=
    (bernProb_posDNF_eval_le hB.hp0 hB.hp1 fun A hA => (hwf.1 A hA).2.2).trans
      ((weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1).trans hγ_eps)
  have hT2 : ∑ A ∈ F.body.dom, bernExpect (cliqueEdges U_d) P.p (fun G_in =>
      sliceProb U_d k fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) ≤ ε / 16 := by
    calc _ ≤ ∑ A ∈ F.body.dom, (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.p ^ A.card := by
          refine sum_le_sum fun A hA => ?_
          have h1 := prob_subset_plant_le_of_potential (V := U_d) (U := U_d) (k := k)
            (β := ((d + 1 : ℕ) : ℝ) * P.βStep) (Φ₀ := 1) hn1 (by omega)
            (mul_nonneg (Nat.cast_nonneg _) hB.hβ0) hkUd hUd_ge (hwf.1 A hA).2.2
            (cond A) (hpot1 A hA)
          rw [← hPp] at h1
          have h2p := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hlev ▸ (hwf.1 A hA).2.1)
          have hp0 := hB.hp0
          exact h1.trans (by gcongr)
      _ = _ * weightSum P.p F.body.dom := by rw [← mul_sum, weightSum]
      _ ≤ _ * P.γ := mul_le_mul_of_nonneg_left
          (weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1) (by positivity)
      _ ≤ ε / 16 := hfin_plant
  nlinarith [Nat.cast_nonneg (α := ℝ) (U_d.card.choose k)]

open scoped Classical in
/-- Leaf-level planted comparison between circuit evaluation and the polarity bit `pol st_d`. -/
private theorem rossman_planted_pt_le (hε : 0 < ε)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hval : StateValid C.program P U_d G_ext st_d) (hlev : st_d.level = d) :
    let pol := (st_d.wireApprox (C.outputs 0)).pol
    |bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
        then (1 : ℝ) else 0) -
      (U_d.card.choose k : ℝ) * (if pol then 1 else 0)| ≤
      bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) +
      (ε / 8) * (U_d.card.choose k : ℝ) := by
  intro pol
  have htri := abs_bernExpect_sum_sub_pol_le (cliqueEdges U_d) (U_d.powersetCard k)
    hB.hp0 hB.hp1
    (fun G_in X => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0)
    pol
  rw [card_powersetCard] at htri
  refine htri.trans ?_
  by_cases hgood : st_d.allGood = true
  · set F := st_d.wireApprox (C.outputs 0)
    calc _ ≤ bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) +
          bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
            then (1 : ℝ) else 0) := by
          rw [← bernExpect_add]
          refine bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in _ => ?_
          rw [← sum_add_distrib]
          refine sum_le_sum fun X _ => ?_
          by_cases h2 : BadPlanted C.program k G_ext G_in X st_d
          · simp only [h2, not_true_eq_false, false_and, ↓reduceIte, add_zero]
            split_ifs <;> norm_num
          · by_cases h1 : C.eval Unbounded.interpretation
                (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠ pol
            · have hbody : F.body.eval (G_in ∪ cliqueEdges X) :=
                output_body_eval_of_allAgree_ne_pol C (hlev.symm ▸ hout_dep)
                  (by_contra fun hc => h2 (Or.inr (Or.inl hc))) h1
              simp only [h2, not_false_eq_true, hbody, and_self, ↓reduceIte, zero_add]
              exact (ite_eq_left_iff.mpr fun h => absurd h1 h).le
            · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
              split_ifs <;> norm_num
      _ ≤ _ := add_le_add le_rfl (rossman_final_F_planted_le C hn1 hk hPk hPd hPp hB hγ_eps
          hfin_plant hout_dep hval hlev hgood)
  · have h1 : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) =
        (U_d.card.choose k : ℝ) :=
      (bernExpect_congr (g := fun _ => (U_d.card.choose k : ℝ)) fun _ _ => by
        simp [BadPlanted, Bool.eq_false_iff.mpr hgood]).trans (bernExpect_const _ _ _)
    have h2 : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
          pol then (1 : ℝ) else 0) ≤ (U_d.card.choose k : ℝ) :=
      (bernExpect_le_bernExpect (g := fun _ => (U_d.card.choose k : ℝ)) hB.hp0 hB.hp1 fun _ _ =>
        (sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans_eq
          (by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one])).trans_eq
        (bernExpect_const _ _ _)
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) (U_d.card.choose k)]

open scoped Classical in
/-- Planted vs. weighted polarity-midpoint bound: `|Planted - Mid₂| ≤ ε / 4`. -/
private theorem rossman_planted_diff_le (hkn : k ≤ n) (hε : 0 < ε)
    (hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ)) :
    let step := stepApproxState C.program P
    let a₀ := baseApproxState C.program
    let pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
    |bernExpect (univ : Finset (Edge n)) P.p (fun G => sliceProb (univ : Finset (Fin n)) k
        (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) -
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
        layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
          (U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)| ≤ ε / 4 := by
  intro step a₀ pol
  set D : ℝ := (P.q ^ k) ^ d * (n.choose k : ℝ)
  have hbase_val := baseApproxState_valid C.program hB.toParamsStepOK
  rw [rossman_planted_eq C P hkn hden_pos, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  refine (mul_le_mul_of_nonneg_left
    (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _)
    (inv_pos.mpr hden_pos).le).trans ?_
  have hle := layerExpect_le_of_stateValid C.program hB.toParamsStepOK d univ ∅ a₀ _ _
    hbase_val (by simp [a₀, hPd]) (fun U_d G_ext st_d hv hl =>
      rossman_planted_pt_le C hn1 hk hPk hPd hPp hB hγ_eps hfin_plant hout_dep hε hv
        (by simpa [a₀] using hl))
  rw [layerExpect_add, layerExpect_mul_const, layerExpect_vertexOnly,
    show bernExpect (univ : Finset (Fin n)) (P.q ^ d) (fun U_d => (U_d.card.choose k : ℝ)) = D by
      dsimp only [D]
      rw [bernExpect_choose, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm d k]]
    at hle
  have hms := multiStep_planted_le C.program hB d hbase_val (by simp [hPd])
  rw [hPk, bernExpect_congr (g := fun _ => 0) fun G_in _ => sum_eq_zero fun X _ =>
      ite_eq_right_iff.mpr fun h => by
        rcases h with h | h | h
        · simp at h
        · exact absurd (baseApproxState_allAgree C.program G_in (cliqueEdges X)) h
        · exact absurd (baseApproxState_allSmall C.program k G_in (cliqueEdges X)) h,
      bernExpect_const, mul_zero, zero_add, card_univ, Fintype.card_fin, hPd] at hms
  have hcomb : (d : ℝ) * ((5 / 12 * δLayer d ε) * D + (δLayer d ε / 12) * D) ≤ (ε / 8) * D :=
    (show _ = ((d : ℝ) * (δLayer d ε / 2)) * D by ring).trans_le (mul_le_mul_of_nonneg_right
      (mul_layerBudget_div_le (d := d) hε (show (1 : ℝ) ≤ 2 by norm_num)) hden_pos.le)
  refine (mul_le_mul_of_nonneg_left (c := (ε / 4) * D) ?_ (inv_pos.mpr hden_pos).le).trans_eq
    (by field_simp [hden_pos.ne'])
  dsimp only [step, a₀, pol]
  linarith

end RossmanPlanted

/-- Midpoint comparison `|Mid₁ - Mid₂| ≤ ε / 4` via `layerExpect_vertexOnly` and
`weight_concentrates`. -/
private theorem rossman_mid_diff_le {n k d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hOK : ParamsStepOK n P)
    (hWeight : bernExpect (univ : Finset (Fin n)) (P.q ^ d) (fun U_d =>
      |1 - (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k)|) ≤ ε / 4) :
    let step := stepApproxState C.program P
    let a₀ := baseApproxState C.program
    let pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
    |layerExpect step d P.p P.q univ ∅ a₀ (fun _ _ st_d => if pol st_d then 1 else 0) -
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
        layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
          (U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)| ≤ ε / 4 := by
  intro step a₀ pol
  rw [← layerExpect_mul_const]
  refine (layerExpect_abs_sub_le step d hOK.hp0 hOK.hp1 hOK.hq0 hOK.hq1 univ ∅ a₀ _ _).trans ?_
  refine (layerExpect_le step d hOK.hp0 hOK.hp1 hOK.hq0 hOK.hq1 fun U_d _ st_d => ?_).trans
    (by rwa [layerExpect_vertexOnly])
  cases pol st_d
  · simp
  · simp only [↓reduceIte, mul_one]
    rw [← pow_mul, mul_comm k d, pow_mul, show ((P.q ^ d) ^ k * (n.choose k : ℝ))⁻¹ *
      (U_d.card.choose k : ℝ) = (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k) by
        ring]

public section

/-- A fixed-density marginal bound for the clique lower bound, after
[Rossman2008, Theorem 1.1, p. 722]. For fixed clique size `k ≥ 3`, depth `d`, exponent slack
`η > 0`, and accuracy `ε > 0`, at every sufficiently large `n`, an `Unbounded.signature` circuit
of AND/OR depth at most `d` and AND/OR gate count (`C.program.cost Unbounded.andOrCost`, with
`.not` gates free) at most `n ^ ((k + 1) / 4 - η)` has acceptance probabilities within `ε` under
`G(n, n ^ (-2 / (k - 1)))` and its uniformly planted `k`-clique distribution.
The source varies the edge-density exponent and bounds disagreement under a common draw of the
graph and planted vertices. -/
theorem rossman_avg_distinguish_le {k d : ℕ} {η ε : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.depthWith Unbounded.andOrCost ≤ d →
        (C.program.cost Unbounded.andOrCost : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        |bernProb (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
            (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) -
          bernExpect (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
            (fun G => sliceProb (univ : Finset (Fin n)) k
              (fun X => C.eval Unbounded.interpretation
                (toBitString (plantClique G X)) 0 = true))| ≤ ε := by
  classical
  obtain ⟨s, m, βStep, ε_γ, ε_sh, δ, N₁, hβ_pos, hβ_le, hParams⟩ :=
    exists_paramsLayerBudget (d := d) hk hη hε
  obtain ⟨N₂, hWeight⟩ := weight_concentrates (k := k) (β_tot := (d : ℝ) * βStep) (ε := ε)
    (by omega) (mul_nonneg (Nat.cast_nonneg d) hβ_pos.le)
    (by cast_nlinarith [Nat.le_succ d, hβ_pos, hβ_le]) hε
  refine Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) (max k 1), fun n hn C hCd hCs => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  obtain ⟨hB, hγ_eps, hfin_plant⟩ :=
    hParams n (by omega) (C.program.cost Unbounded.andOrCost) hCs
  have hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d :=
    (Circuit.depthWith_le_iff ..).mp hCd 0
  have hQ_eq : P.q ^ d = (n : ℝ) ^ (-((d : ℝ) * βStep)) := by
    dsimp only [P, mkApproxParams]
    real_log
  have hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ) :=
    mul_pos (pow_pos (pow_pos (Real.rpow_pos_of_pos hn_pos _) k) d)
      (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  have h1 := abs_le.mp (rossman_unplanted_diff_le (P := P) (d := d) C rfl hε hB hγ_eps hout_dep)
  have h2 := abs_le.mp (rossman_planted_diff_le (P := P) (k := k) (d := d) C hn1 hk rfl rfl rfl
    hB hγ_eps hfin_plant hout_dep hkn hε hden_pos)
  have h3 := abs_le.mp (rossman_mid_diff_le (P := P) (k := k) (d := d) C hB.toParamsStepOK
    (hQ_eq.symm ▸ hWeight n (by omega)))
  change |bernProb (univ : Finset (Edge n)) P.p _ - bernExpect (univ : Finset (Edge n)) P.p _| ≤ ε
  exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3.1, hε],
    by linarith only [h1.2, h2.1, h3.2, hε]⟩

/-- Strengthening of [Rossman2008, Theorem 1.2, p. 722] for fixed `k ≥ 3`. For each depth bound `d`
and `η > 0`, at every sufficiently large `n`, an `Unbounded.signature` circuit computing
`Cslib.Circuits.clique n k` at AND/OR depth at most `d` has AND/OR gate count
(`C.program.cost Unbounded.andOrCost`, with `.not` gates free) above `n ^ ((k + 1) / 4 - η)`.
Taking `η < 1 / 4` gives the source's `ω(n ^ (k / 4))` lower bound at bounded depth, strictly
strengthening the all-gate size bound since `C.program.cost Unbounded.andOrCost ≤ C.size`.
The `k = 2` case has the one-gate counterexample `clique_two_depth_one_size_one` in this model. -/
theorem clique_size_lower_bound {k d : ℕ} {η : ℝ} (hk : 3 ≤ k) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.Computes Unbounded.interpretation (single (clique n k)) →
        C.depthWith Unbounded.andOrCost ≤ d →
        (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) < (C.program.cost Unbounded.andOrCost : ℝ) := by
  filter_upwards [rossman_avg_distinguish_le (k := k) (d := d) (η := η) (ε := 1 / 2) hk hη
      (by norm_num), eventually_ge_atTop (max k 1)] with n hN hn C hComp hCd
  by_contra! hle
  have hdist := hN C hCd hle
  set p : ℝ := (n : ℝ) ^ (-cliqueAlpha k)
  have hUnp : bernProb (univ : Finset (Edge n)) p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) ≤ 1 / 6 := by
    rw [bernProb_congr fun G _ => by rw [congrFun (hComp (toBitString G)) 0, single_apply]]
    exact (fullBernProb_clique_le (by omega) (by omega)).trans
      (one_div_le_one_div_of_le (by norm_num) (show (6 : ℝ) ≤ k.factorial from
        by exact_mod_cast Nat.factorial_le hk))
  have hPl : bernExpect (univ : Finset (Edge n)) p (fun G => sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) = 1 := by
    rw [bernExpect_congr fun G _ => ?_, bernExpect_const]
    unfold sliceProb
    rw [filter_eq_self.mpr fun X hX => by
        rw [congrFun (hComp (toBitString (plantClique G X))) 0, single_apply]
        exact clique_toBitString_plantClique G (mem_powersetCard.mp hX).2,
      card_powersetCard, card_univ, Fintype.card_fin]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [hPl, abs_sub_comm, abs_of_nonneg (by linarith only [hUnp])] at hdist
  linarith only [hUnp, hdist]

/-! ### Section 5: Sharp `k = 2` boundary witness (1-gate depth-1 circuit) -/

/-- Concrete 1-gate, AND/OR-depth-1 `Unbounded.signature` circuit computing `2`-clique on `n`
vertices (a single unbounded disjunction over all `edgeCount n` input edges). -/
@[expose] def cliqueTwoCircuit (n : ℕ) : Circuit Unbounded.signature (edgeCount n) 1 where
  size := 1
  program := Program.empty.gate ⟨.or (edgeCount n), fun j => .input j⟩
  outputs := fun _ => .gate 0

/-- `cliqueTwoCircuit n` has size `1`, AND/OR depth `1`, and computes `clique n 2` for every `n`,
witnessing that the `k ≥ 3` hypothesis of `clique_size_lower_bound` is sharp. -/
theorem clique_two_depth_one_size_one (n : ℕ) :
    (cliqueTwoCircuit n).size = 1 ∧
      (cliqueTwoCircuit n).depthWith Unbounded.andOrCost = 1 ∧
      (cliqueTwoCircuit n).Computes Unbounded.interpretation (single (clique n 2)) := by
  refine ⟨rfl, ?_, fun x => funext fun i => ?_⟩
  · rw [Circuit.depthWith_eq_sup, Finset.univ_unique, Finset.sup_singleton]
    change ((Program.empty (σ := Unbounded.signature)).gate
      ⟨.or (edgeCount n), fun j => .input j⟩).depthsWith Unbounded.andOrCost (Fin.last 0) = 1
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_cost _ _ fun _ => rfl]
    rfl
  · rw [Fin.eq_zero i, single_apply]
    change ((Program.empty (σ := Unbounded.signature)).gate
      ⟨.or (edgeCount n), fun j => .input j⟩).eval Unbounded.interpretation x (Fin.last 0) =
        clique n 2 x
    rw [Program.eval_gate_last]
    change decide (∃ j : Fin (edgeCount n), x j = true) = clique n 2 x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, clique, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      set e := (edgeEquiv n).symm j
      refine ⟨e.val.toFinset, card_toFinset_edge e, fun e' he' => ?_⟩
      rw [toFinset_edge_injective (eq_of_subset_of_card_le he' (by simp))]
      simpa [e] using hj
    · rintro ⟨s, hs, hcont⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hs
      exact ⟨edgeEquiv n (edge huv), hcont (edge huv) (by simp)⟩

-- Non-vacuous `d = 1` instantiation of `ParamsLayerBudget` via `exists_paramsLayerBudget`,
-- exercising `multiStep_unplanted_le` and `multiStep_planted_le` on `(cliqueTwoCircuit n).program`
-- with `δ_layer = 1 / 16`.
open scoped Classical in
example :
    ∃ (N : ℕ) (δ_layer : ℝ), 1 ≤ N ∧ 0 < δ_layer ∧ δ_layer < 1 ∧
      ∀ n : ℕ, N ≤ n → ∃ P : ApproxParams, P.k = 3 ∧ P.d = 1 ∧
        ParamsLayerBudget n 1 P δ_layer ∧
          let prog := (cliqueTwoCircuit n).program
          let st₀ := baseApproxState prog
          layerExpect (stepApproxState prog P) 1 P.p P.q univ ∅ st₀
              (fun U_f G_f st_f => bernProb (cliqueEdges U_f) P.p
                (fun G_in => BadUnplanted prog G_f G_in st_f)) ≤
            bernProb (cliqueEdges (univ : Finset (Fin n))) P.p
              (fun G_in => BadUnplanted prog ∅ G_in st₀) + δ_layer / 3 ∧
          layerExpect (stepApproxState prog P) 1 P.p P.q univ ∅ st₀
              (fun U_f G_f st_f => bernExpect (cliqueEdges U_f) P.p (fun G_in =>
                ∑ X ∈ U_f.powersetCard P.k,
                  if BadPlanted prog P.k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
            P.q ^ P.k * bernExpect (cliqueEdges (univ : Finset (Fin n))) P.p (fun G_in =>
                ∑ X ∈ (univ : Finset (Fin n)).powersetCard P.k,
                  if BadPlanted prog P.k ∅ G_in X st₀ then (1 : ℝ) else 0) +
              ((5 / 12 * δ_layer) * (P.q ^ P.k * (n.choose P.k : ℝ)) +
                (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) := by
  obtain ⟨s, m, βStep, ε_γ, ε_sh, δ, N, _, _, hP⟩ :=
    exists_paramsLayerBudget (k := 3) (d := 1) (η := 1 / 4) (ε := 1)
      (by decide) (by norm_num) (by norm_num)
  refine ⟨max N 1, 1 / 16, le_max_right _ _, by norm_num, by norm_num, fun n hn => ?_⟩
  obtain ⟨hB, _, _⟩ := hP n (le_trans (le_max_left _ _) hn) 1 (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast le_trans (le_max_right _ _) hn) (by norm_num))
  norm_num at hB
  let P := mkApproxParams 3 1 s m βStep ε_γ ε_sh δ n
  have hval := baseApproxState_valid (cliqueTwoCircuit n).program hB.toParamsStepOK
  have hB' : ParamsLayerBudget n ((cliqueTwoCircuit n).program.cost Unbounded.andOrCost) P
      (1 / 16) := by
    simpa [cliqueTwoCircuit, Program.cost_gate, Program.cost_empty] using hB
  refine ⟨P, rfl, rfl, hB, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_mul] using
      multiStep_unplanted_le (cliqueTwoCircuit n).program hB' 1 hval (by simp [P, mkApproxParams])
  · simpa only [Nat.cast_one, one_mul, pow_one, card_univ, Fintype.card_fin] using
      multiStep_planted_le (cliqueTwoCircuit n).program hB' 1 hval (by simp [P, mkApproxParams])

end

end Cslib.Circuits.Boolean.RossmanClique
