/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.SubcubeAdvice
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.KWiseIndependent.VarianceTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

/-!
# Sampling the layers with a limited-independence hash

The layers of the list approximation are sampled from a hash `H ω : F → F` and nested selector sets
`sel 0 ⊇ sel 1 ⊇ ⋯` with `#(sel k) = |F| / 2^k`: coordinate `i` lies in layer `k` when
`H ω (ι i) ∈ sel k`. For a `2r`-wise independent hash family the count of a fixed set `T` in layer
`k` deviates from `#T / 2^k` by at least `a` only on a small fraction of seeds
(from the variance-aware tail bound
`Cslib.Probability.IsKWiseIndependentHash.dens_filter_le_abs_sum_sub_expect_of_Icc`). A union
bound over the layers gives the failure probability of the list approximation on a subcube
(`dens_layerPoly_ne_le`): this is item 2 of [Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026] for an
arbitrary limited-independence sampler, with an explicit error. The clause that the advice
`a(X, r)` is computable in polynomial time is omitted.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.sampledLayer`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.dens_layerCondition_fail_le`
* `Cslib.Circuits.Boolean.ChenTalWang.dens_layerPoly_ne_le`

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString Cslib.BitString.PartialAssignment Cslib.Probability
open scoped BigOperators

variable {Ω F : Type*} [Fintype Ω] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Layer `k` sampled by the seed `ω`: the coordinates `i` with `H ω (ι i) ∈ sel k`. -/
def sampledLayer (ι : Fin m ↪ F) (sel : ℕ → Finset F) (H : Ω → F → F) (ω : Ω) (k : ℕ) :
    Finset (Fin m) :=
  {i | H ω (ι i) ∈ sel k}

omit [Fintype Ω] [Fintype F] in
/-- Membership characterization for `sampledLayer`. -/
@[simp, scoped grind =]
theorem mem_sampledLayer (ι : Fin m ↪ F) (sel : ℕ → Finset F) (H : Ω → F → F) (ω : Ω) (k : ℕ)
    (i : Fin m) : i ∈ sampledLayer ι sel H ω k ↔ H ω (ι i) ∈ sel k := by
  simp [sampledLayer]

/-- The free coordinates of `ρ` on which `x` is `1`. -/
private def onesFree (ρ : PartialAssignment (Fin m)) (x : BitString m) : Finset (Fin m) :=
  {i ∈ ρ.free | x i = true}

private theorem weightOn_inter_free (L : Finset (Fin m)) (ρ : PartialAssignment (Fin m))
    (x : BitString m) : weightOn (L ∩ ρ.free) x = #(onesFree ρ x ∩ L) := by
  unfold weightOn onesFree
  congr 1
  ext i
  simp only [mem_filter, mem_inter]
  tauto

open Classical in
/-- **Layer-condition failure density bound.** Under a `2r`-wise independent hash family with
`#(sel k) / |F| = 1 / 2^k` for `k ≤ K` and `|free ρ| / 2^K ≤ 2w/3`, the fraction of seeds `ω` on
which the free-coordinate layer conditions fail for `x` is at most
`(K + 1) · r (r² max(|free ρ|, 1) / (w/3)²)^r`. -/
theorem dens_layerCondition_fail_le {H : Ω → F → F} {r K : ℕ} (hr : 1 ≤ r)
    (hH : IsKWiseIndependentHash (2 * r) H) (ι : Fin m ↪ F) (sel : ℕ → Finset F)
    (hsel : ∀ k ≤ K, (#(sel k) : ℝ) / Fintype.card F = 1 / 2 ^ k)
    (ρ : PartialAssignment (Fin m)) (x : BitString m) (w : ℕ) (hw : 0 < w)
    (hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (dens {ω | ¬ (weightOn (sampledLayer ι sel H ω K ∩ ρ.free) x ≤ w ∧
        ∀ k < K, |(weightOn (sampledLayer ι sel H ω k ∩ ρ.free) x : ℤ) -
          2 * weightOn (sampledLayer ι sel H ω (k + 1) ∩ ρ.free) x| ≤ w)} : ℝ) ≤
      (K + 1) * (r * (r ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2) ^ r) := by
  classical
  set T := onesFree ρ x
  set a : ℝ := (w : ℝ) / 3 with ha_def
  have ha : 0 < a := div_pos (by exact_mod_cast hw) (by norm_num)
  set dev : Ω → ℕ → ℝ := fun ω k =>
    (#(T ∩ sampledLayer ι sel H ω k) : ℝ) - #T * ((#(sel k) : ℝ) / Fintype.card F)
  have hTJ : (#T : ℝ) ≤ #ρ.free := by exact_mod_cast card_filter_le _ _
  have hsub : ({ω | ¬ (weightOn (sampledLayer ι sel H ω K ∩ ρ.free) x ≤ w ∧
        ∀ k < K, |(weightOn (sampledLayer ι sel H ω k ∩ ρ.free) x : ℤ) -
          2 * weightOn (sampledLayer ι sel H ω (k + 1) ∩ ρ.free) x| ≤ w)} : Finset Ω) ⊆
      (range (K + 1)).biUnion (fun k => ({ω | a ≤ |dev ω k|} : Finset Ω)) := by
    intro ω hω
    by_contra hnot
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, not_exists, not_and,
      not_le] at hnot
    have hdev : ∀ k ≤ K, |dev ω k| < a := fun k hk => hnot k (by omega)
    have hcnt : ∀ k ≤ K, (weightOn (sampledLayer ι sel H ω k ∩ ρ.free) x : ℝ) =
        dev ω k + #T / 2 ^ k := by
      intro k hk
      rw [weightOn_inter_free]
      simp only [dev, hsel k hk]
      ring
    apply (mem_filter.1 hω).2
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 := hcnt K le_rfl
      have h2 := (abs_lt.1 (hdev K le_rfl)).2
      have h3 : (#T : ℝ) / 2 ^ K ≤ 2 * w / 3 :=
        le_trans (div_le_div_of_nonneg_right hTJ (by positivity)) hμ
      exact_mod_cast (show (weightOn (sampledLayer ι sel H ω K ∩ ρ.free) x : ℝ) ≤ w by linarith)
    · have h1 := hcnt k (by omega)
      have h2 := hcnt (k + 1) (by omega)
      have e1 := abs_lt.1 (hdev k (by omega))
      have e2 := abs_lt.1 (hdev (k + 1) (by omega))
      have key : ((weightOn (sampledLayer ι sel H ω k ∩ ρ.free) x : ℤ) : ℝ) -
          2 * (weightOn (sampledLayer ι sel H ω (k + 1) ∩ ρ.free) x : ℤ) =
            dev ω k - 2 * dev ω (k + 1) := by
        push_cast
        rw [h1, h2]
        ring
      have : |((weightOn (sampledLayer ι sel H ω k ∩ ρ.free) x : ℤ) : ℝ) -
          2 * (weightOn (sampledLayer ι sel H ω (k + 1) ∩ ρ.free) x : ℤ)| ≤ (w : ℝ) := by
        rw [key, abs_le]
        constructor <;> linarith
      exact_mod_cast this
  have hbound : ∀ k ∈ range (K + 1), ((({ω | a ≤ |dev ω k|} : Finset Ω)).dens : ℝ) ≤
      r * (r ^ 2 * max (#ρ.free : ℝ) 1 / a ^ 2) ^ r := by
    intro k hk
    set p : ℝ := (#(sel k) : ℝ) / Fintype.card F with hp
    have hE : 𝔼 y, (if y ∈ sel k then (1 : ℝ) else 0) = p := by
      rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, card_univ]
      simp only [p, filter_mem_eq_inter, univ_inter]
    have hsum : ∀ ω, ∑ x ∈ T.map ι, ((if H ω x ∈ sel k then (1 : ℝ) else 0) -
        𝔼 y, (if y ∈ sel k then (1 : ℝ) else 0)) =
          (#(T ∩ sampledLayer ι sel H ω k) : ℝ) - #T * p := by
      intro ω
      rw [hE, Finset.sum_sub_distrib, Finset.sum_map, Finset.sum_boole, sum_const, card_map,
        nsmul_eq_mul]
      congr 3
      ext i
      simp [sampledLayer]
    have hmean : ∑ x ∈ T.map ι, 𝔼 y, (if y ∈ sel k then (1 : ℝ) else 0) = #T * p := by
      rw [hE, sum_const, card_map, nsmul_eq_mul]
    have h := hH.dens_filter_le_abs_sum_sub_expect_of_Icc hr (T.map ι)
      (fun _ y => if y ∈ sel k then (1 : ℝ) else 0)
      (fun _ _ y => by split_ifs <;> simp) ha
    simp only [hsum, hmean] at h
    refine h.trans ?_
    gcongr
    rw [hp, hsel k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    calc (#T : ℝ) * (1 / 2 ^ k) ≤ #T * 1 := by
          gcongr
          exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      _ ≤ #ρ.free := by simpa using hTJ
  calc _ ≤ ((((range (K + 1)).biUnion (fun k => ({ω | a ≤ |dev ω k|} : Finset Ω))).dens : ℝ)) := by
        exact_mod_cast dens_le_dens hsub
    _ ≤ ∑ k ∈ range (K + 1), ((({ω | a ≤ |dev ω k|} : Finset Ω)).dens : ℝ) := by
        rw [← NNRat.cast_sum]
        exact_mod_cast (dens_biUnion_le (s := range (K + 1))
          (t := fun k => ({ω | a ≤ |dev ω k|} : Finset Ω)))
    _ ≤ ∑ _k ∈ range (K + 1), (r * (r ^ 2 * max (#ρ.free : ℝ) 1 / a ^ 2) ^ r : ℝ) :=
        sum_le_sum hbound
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

open Classical in
/-- **List approximation on a subcube, explicit error.** Let the layers be sampled from a
`2r`-wise independent hash family with `sel 0 = univ` and `#(sel k) = |F| / 2^k` for `k ≤ K`.
For `x` in the subcube `ρ` with free coordinates `J`, if `|J| / 2^K ≤ 2w/3`, then the fraction of
seeds on which some output of the layer polynomial with advice `subcubeAdvice` differs from
`1hotSUM(x)` is at most `(K + 1) · r (r² max(|J|, 1) / (w/3)²)^r`. -/
theorem dens_layerPoly_ne_le {H : Ω → F → F} {r K : ℕ} (hr : 1 ≤ r)
    (hH : IsKWiseIndependentHash (2 * r) H) (ι : Fin m ↪ F) (sel : ℕ → Finset F)
    (hsel : ∀ k ≤ K, (#(sel k) : ℝ) / Fintype.card F = 1 / 2 ^ k)
    (ρ : PartialAssignment (Fin m)) (x : BitString m) (hx : ρ.Agrees x) (w : ℕ) (hw : 0 < w)
    (hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (dens {ω | ∃ s, eval (fun i => bitVal (ZMod 2) (x i))
        (layerPoly (sampledLayer ι sel H ω) (subcubeAdvice (sampledLayer ι sel H ω) ρ K) w K K s)
          ≠ if weight x = s then 1 else 0} : ℝ) ≤
      (K + 1) * (r * (r ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2) ^ r) := by
  classical
  have hsel0 : sel 0 = univ := by
    have h := hsel 0 (Nat.zero_le K)
    have hF : (Fintype.card F : ℝ) ≠ 0 := fun h0 => by simp [h0] at h
    rw [pow_zero, div_one, div_eq_one_iff_eq hF] at h
    exact eq_univ_of_card _ (by exact_mod_cast h)
  refine (NNRat.cast_le.mpr (dens_le_dens fun ω hω => ?_)).trans
    (dens_layerCondition_fail_le hr hH ι sel hsel ρ x w hw hμ)
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  rintro ⟨hK, hB⟩
  obtain ⟨s, hs⟩ := hω
  have hlay0 : sampledLayer ι sel H ω 0 = univ := by ext i; simp [sampledLayer, hsel0]
  apply hs
  change _ = if weightOn univ x = s then 1 else 0
  rw [← hlay0]
  exact eval_layerPoly_subcubeAdvice _ ρ w K x hx hK hB s

end Cslib.Circuits.Boolean.ChenTalWang
