/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawGood
public import CslibFrontier.Foundations.Geometry.CAT0.GridLawBlocks
import CslibFrontier.Foundations.Geometry.CAT0.GridLawIter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The graph obstruction on power-realizable tables

**[OpenAI2026HamiltonianPermanent, end of the proof of Lemma 6.3].** Suppose a comparison
`V(d) ≤ C₀ E(d)` between the pair variance and a weighted energy holds for every power-realizable
table and every Euclidean table on a finite set. A family of grids with mean energy at most
`E₀`, uniformly bounded `q`-moments for `q > 2`, and `l`-block pair variance at least `l h`
must satisfy `h ≤ 4 C₀ E₀`. The moment bound controls the one-coordinate variance. A strict
gap lets us choose a positive margin and a truncation radius inside the proof.

Grid extraction then gives a profile violating the comparison that decomposes as
`d² = ρ² + ‖v_b - v_a‖²` with `ρ` power-realizable. Variance and energy are additive
over this decomposition, which forces the comparison and gives a contradiction.

## Main results

* `Cslib.CAT0.GridLaw.false_of_comparison`, `Cslib.CAT0.GridLaw.false_of_placements`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Topology Filter

universe u
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {A : Type*} [Fintype A] [Nonempty A]

/-- The existing bad-profile estimate at unit radius and zero comparison cost
bounds the second moment by one plus the higher moment. -/
private theorem V_one_le_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : GridLaw M ι A) {q : ℝ} (hq : 2 ≤ q) (ha : ∀ ω, (L.act ω).Nonempty) :
    L.V 1 ≤ 1 + L.profE (profMoment q) := by
  classical
  let w : A → A → ℝ := fun _ _ => 0
  have hb : L.profE (fun d => if BadProf w 0 0 1 d then 1 else 0) ≤ 1 := by
    calc
      _ ≤ ∑ ω, L.p ω * 1 := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (L.p_nonneg ω)
        exact expect_le (ha ω) fun _ _ => expect_le univ_nonempty fun _ _ => by
          dsimp only
          split <;> simp
      _ = 1 := by simp [L.p_sum]
  have h := L.profE_badProf_ge w (fun _ _ => le_rfl) le_rfl le_rfl zero_lt_one hq
  rw [L.V_one_eq_profE]
  change L.profE profVar ≤ _
  simpa only [zero_mul, sub_zero, Real.one_rpow, div_one, one_pow, one_mul,
    sub_le_iff_le_add] using h.trans (by simpa using hb)

/-- **The graph obstruction** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]: a comparison
`V ≤ C₀ E` on all power-realizable and all Euclidean tables is incompatible with random grids of
large block variance, bounded energy and bounded `q`-moments. -/
theorem false_of_comparison (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ q h E₀ Mq : ℝ}
    (hC₀ : 0 ≤ C₀) (hq : 2 < q)
    (hp : C₀ * E₀ < h / 4)
    (init : ∀ l n : ℕ, 0 < l → ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι)
      (L : GridLaw M ι A),
      (∀ ω, l + n ≤ (L.act ω).card) ∧ l * h ≤ L.V l ∧
        L.profE (profEnergy w) ≤ E₀ ∧ L.profE (profMoment q) ≤ Mq)
    (hpow : ∀ ρ : A → A → ℝ, M.PowerRealizable ρ → profVar ρ ≤ C₀ * profEnergy w ρ)
    (heuc : ∀ v : A → EuclideanSpace ℝ (A × A),
      profVar (fun a b => ‖v b - v a‖) ≤ C₀ * profEnergy w fun a b => ‖v b - v a‖) :
    False := by
  let κ := (h / 4 - C₀ * E₀) / 3
  have hκ : 0 < κ := div_pos (sub_pos.mpr hp) (by norm_num)
  have lim : Tendsto (fun R : ℝ => Mq / R ^ (q - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hq))
  obtain ⟨R, hR, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (lim.eventually (gt_mem_nhds hκ))).exists
  have gap : C₀ * E₀ + κ + Mq / R ^ (q - 2) < h / 4 := by
    unfold κ at htail ⊢
    linarith
  have compact : IsCompact {d : A → A → ℝ | (∀ a b, 0 ≤ d a b) ∧ BadProf w C₀ κ R d} := by
    apply (isCompact_Icc (a := 0) (b := fun _ _ => R)).of_isClosed_subset
      (isClosed_badProf w C₀ κ R)
    exact fun d hd => ⟨hd.1, hd.2.2⟩
  obtain ⟨d, ⟨-, hdbad⟩, ρ, v, hρ, hdec⟩ :=
    GridExtract.exists_decomposition compact
      (exists_goodGrid (C := 1 + Mq) w hw hC₀ hκ.le hR hq gap (fun l n => by
        obtain ⟨ι, _, _, L, ha, hv, he, hm⟩ := init (max l 1) n (by omega)
        have h1 := V_one_le_moment L hq.le fun ω =>
          card_pos.mp (lt_of_lt_of_le (by omega) (ha ω))
        refine ⟨ι, inferInstance, inferInstance, L, fun ω => le_trans ?_ (ha ω), ?_,
          h1.trans (add_le_add_right hm _), he, hm⟩
        · omega
        · by_cases hl : l = 0
          · simpa [hl] using L.V_nonneg 0
          · rwa [max_eq_left (by omega : 1 ≤ l)] at hv))
  have hvar : profVar d = profVar ρ + profVar (fun a b => ‖v b - v a‖) := by
    simp only [profVar, hdec, Finset.expect_add_distrib]
  have hen : profEnergy w d = profEnergy w ρ + profEnergy w (fun a b => ‖v b - v a‖) := by
    simp only [profEnergy, hdec, mul_add, Finset.sum_add_distrib]
  have h1 := hpow ρ hρ
  have h2 := heuc v
  have h3 := hdbad.1
  rw [hvar, hen] at h3
  linarith

/-- **The graph obstruction from placements** [OpenAI2026HamiltonianPermanent, proof of
Lemma 6.3]: a comparison `V ≤ C₀ E` on all power-realizable and all Euclidean tables is
incompatible with placements of `A^p`, for every `p`, in members of the class whose pair variance
is at least `p h`, with bounded energy and `q`-moments. -/
theorem false_of_placements (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ q h E₀ Mq : ℝ}
    (hC₀ : 0 ≤ C₀) (hq : 2 < q)
    (hp : C₀ * E₀ < h / 4)
    (place : ∀ p : ℕ, 0 < p → ∃ (Y : Type) (_ : MetricSpace Y) (hY : M.Mem Y)
      (f : (Fin p → A) → Y), (p : ℝ) * h ≤ pv f univ ∧
        (single hY f).profE (profEnergy w) ≤ E₀ ∧ (single hY f).profE (profMoment q) ≤ Mq)
    (hpow : ∀ ρ : A → A → ℝ, M.PowerRealizable ρ → profVar ρ ≤ C₀ * profEnergy w ρ)
    (heuc : ∀ v : A → EuclideanSpace ℝ (A × A),
      profVar (fun a b => ‖v b - v a‖) ≤ C₀ * profEnergy w fun a b => ‖v b - v a‖) :
    False := by
  refine false_of_comparison (Mq := Mq) w hw hC₀ hq hp (fun l n hl => ?_) hpow heuc
  obtain ⟨Y, _, hY, f, hpv, hE, hM⟩ := place ((n + 1) * l) (by positivity)
  refine ⟨Fin ((n + 1) * l), inferInstance, inferInstance, single hY f, fun ω => ?_,
      single_V_ge (r := n + 1) hY f (by omega) (by simp) (by exact_mod_cast hpv), hE, hM⟩
  change l + n ≤ (univ : Finset (Fin ((n + 1) * l))).card
  simp only [Finset.card_univ, Fintype.card_fin]
  nlinarith

end Cslib.CAT0.GridLaw
