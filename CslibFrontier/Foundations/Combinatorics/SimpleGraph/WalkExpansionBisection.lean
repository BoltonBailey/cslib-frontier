/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Foundations.Combinatorics.Expander.WalkExpansion
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided spectral walk-expansion and Ramanujan bisection bounds on simple graphs

For a finite `d`-regular simple graph `G : SimpleGraph V` (`A = G.adjMatrix ℝ`), every simple
rotation map `R : Cslib.RotationMap V (Fin d)` presenting `G`
(`Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq`) satisfies `d • R.walk f = A *ᵥ f` and
`#(G.interedges S T) = #(R.interedges S T)`. Specializing the rotation-map multi-step walk bounds
from `CslibFrontier.Foundations.Combinatorics.Expander.WalkExpansion` yields combinatorial 2-step
and 3-step cut-walk bounds, one-sided 2-step and 3-step SOS spectral edge-expansion bounds, a
direct bridge from `Cslib.Ramanujan.IsRamanujanBipartite`, balanced bisection lower bounds
(`2 * #S = Fintype.card V`), and unconditional connected simple bipartite Ramanujan graph families
for `d = 3, 4, 5` and all `d ≥ 3`.

## Dominance and reversal regimes across degree `d`

All spectral bounds below assume only a **one-sided** Rayleigh upper bound
`z ⬝ᵥ (A *ᵥ z) ≤ lam ‖z‖²` on mean-zero vectors `∑ v, z v = 0`, so bipartite `d`-regular graphs
(whose minimum eigenvalue is `-d`, bridged from `IsRamanujanBipartite` via
`IsRamanujanBipartite.rayleigh_le`) satisfy them without modification, and no `lam < d` or `2 ≤ d`
hypothesis is required:

1. **2-step (`walk2_oneSided_le_card_interedges`) vs. 1-step Alon–Milman:**
   Gives `2 d (d - lam) |S| |Sᶜ| ≤ (3 d - 2 - lam) |V| #(G.interedges S Sᶜ)`. Strictly beats
   1-step `(d - lam) |S| |Sᶜ| ≤ |V| #(G.interedges S Sᶜ)` iff `d - 2 < lam < d`, equals 1-step at
   `lam = d - 2`, and **is strictly weaker than 1-step whenever `lam < d - 2`**. On `d`-regular
   Ramanujan graphs (`lam = 2 √(d - 1)`), 2-step beats 1-step for `2 ≤ d ≤ 6` and loses to 1-step
   for all `d ≥ 7`.
2. **General-`lam` 3-step SOS (`walk3_oneSided_le_card_interedges`) and Ramanujan specialization
   (`ramanujan_walk3_le_card_interedges`):**
   Gives `(d - lam) (d + lam / 2)² |S| |Sᶜ| ≤ (3 d² - 4 d + 2 - (3 / 4) lam²) |V| #E`. As
   `lam → d⁻`, its multiplier `9 d² / (9 d² - 16 d + 8)` relative to 1-step strictly beats both
   1-step (`1`) and 2-step (`d / (d - 1)`) for every `d ≥ 2`. At the Ramanujan bound
   `lam = 2 √(d - 1)`:
   * For `d = 3` and `d = 4`, 3-step strictly beats both 2-step and 1-step, giving balanced
     bisection bounds `((9 - 4 √2) / 44) |V| ≈ 0.07598 |V|`
     (`cubic_ramanujan_bisection_le_card_interedges`) and `((28 - 6 √3) / 100) |V| ≈ 0.17607 |V|`
     (`quartic_ramanujan_bisection_le_card_interedges`), versus 1-step `0.04289 |V|` and
     `0.13397 |V|`.
   * For `d = 5` (`lam = 4`), 2-step gives `(5 / 18) |V| = (50 / 180) |V|`
     (`quintic_ramanujan_bisection_le_card_interedges`), strictly dominating both 3-step
     `(49 / 180) |V|` and 1-step `(1 / 4) |V| = (45 / 180) |V|`.
   * For **every `d ≥ 6`**, `ramanujan_walk3_le_card_interedges` is **strictly weaker than 1-step
     mixing**: setting `s = √(d - 1) ≥ √5`, the cross-multiplied numerator difference against
     1-step is `-2 s (s - 1)² (s³ - s² - 2 s - 1) < 0`, losing a factor of `3` asymptotically as
     `d → ∞` (`d / 12` vs. `d / 4`).

## Main results

* `Cslib.Ramanujan.IsRamanujanBipartite.rayleigh_le`,
  `Cslib.RotationMap.IsSimple.secondEigenvalue_le_of_isRamanujanBipartite`: bridge from
  `IsRamanujanBipartite` to one-sided mean-zero Rayleigh and `secondEigenvalue` bounds.
* `Cslib.ForMathlib.SimpleGraph.walk_two_le_mul_card_interedges`,
  `Cslib.ForMathlib.SimpleGraph.walk_three_sub_mul_le_card_interedges`: combinatorial 2-step and
  shifted 3-step cut-walk upper bounds on `d`-regular simple graphs.
* `Cslib.ForMathlib.SimpleGraph.walk2_oneSided_le_card_interedges`,
  `Cslib.ForMathlib.SimpleGraph.walk3_oneSided_le_card_interedges`,
  `Cslib.ForMathlib.SimpleGraph.ramanujan_walk3_le_card_interedges`: one-sided 2-step,
  general-`lam` 3-step SOS, and Ramanujan 3-step SOS spectral edge-expansion bounds.
* `Cslib.ForMathlib.SimpleGraph.cubic_ramanujan_bisection_le_card_interedges`,
  `Cslib.ForMathlib.SimpleGraph.quartic_ramanujan_bisection_le_card_interedges`,
  `Cslib.ForMathlib.SimpleGraph.quintic_ramanujan_bisection_le_card_interedges`,
  `Cslib.ForMathlib.SimpleGraph.exists_connected_bipartite_cubic_bisection`: sharp balanced
  bisection bounds (`2 * #S = |V|`) for `d ∈ {3, 4, 5}` and unconditional connected simple
  bipartite cubic family.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

public section

open Finset Matrix
open scoped BigOperators

/-! ### 1. Bridge from `Cslib.Ramanujan.IsRamanujanBipartite` to one-sided spectral bounds -/

/-- Every `d`-regular bipartite Ramanujan simple graph (`IsRamanujanBipartite G d`) satisfies the
one-sided Rayleigh bound `z ⬝ᵥ (A *ᵥ z) ≤ 2 √(d - 1) (z ⬝ᵥ z)` on **all** mean-zero vectors
`∑ v, z v = 0`: projecting out the alternating bipartition eigenvector `(-1)^{c(v)}` (which has
eigenvalue `-d ≤ 0`) can only increase `z ⬝ᵥ (A *ᵥ z)` while decreasing `z ⬝ᵥ z`. -/
theorem Cslib.Ramanujan.IsRamanujanBipartite.rayleigh_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hBip : Cslib.Ramanujan.IsRamanujanBipartite G d) {z : V → ℝ}
    (hz : ∑ v : V, z v = 0) :
    z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (z ⬝ᵥ z) := by
  classical
  obtain ⟨hreg, c, hquad⟩ := hBip
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : G.adjMatrix ℝ *ᵥ z = 0 := by
      ext u
      rw [G.adjMatrix_mulVec_apply, Pi.zero_apply]
      have hemp : G.neighborFinset u = ∅ := card_eq_zero.1 (hreg u)
      rw [hemp, sum_empty]
    rw [hzero, dotProduct_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
      simp only [dotProduct, univ_eq_empty, sum_empty, mul_zero, le_refl]
    · set χ : V → ℝ := fun v ↦ if c v then 1 else -1
      have hAχ : G.adjMatrix ℝ *ᵥ χ = (-(d : ℝ)) • χ := by
        ext u
        rw [G.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        have hnb : ∀ w ∈ G.neighborFinset u, χ w = -χ u := fun w hw ↦ by
          have hne : c u ≠ c w := c.valid ((G.mem_neighborFinset u w).1 hw)
          dsimp only [χ]
          cases hcu : c u <;> cases hcw : c w
          · exact False.elim (hne (hcu.trans hcw.symm))
          · norm_num
          · norm_num
          · exact False.elim (hne (hcu.trans hcw.symm))
        rw [sum_congr rfl hnb, sum_const, G.card_neighborFinset_eq_degree, hreg u, nsmul_eq_mul]
        ring
      have hsumχ : ∑ v : V, χ v = 0 := by
        have h1 : Function.const V (1 : ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ χ) = -(d : ℝ) * ∑ v : V, χ v := by
          rw [hAχ, dotProduct_smul, smul_eq_mul]
          simp only [dotProduct, Function.const_apply, one_mul]
        have h2 : Function.const V (1 : ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ χ) = (d : ℝ) * ∑ v : V, χ v := by
          rw [dotProduct_mulVec, ← mulVec_transpose, G.transpose_adjMatrix]
          have hconst : G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) = fun _ ↦ (d : ℝ) := by
            ext u
            simpa only [Function.const_apply, mul_one] using
              (G.adjMatrix_mulVec_const_apply_of_regular hreg (a := (1 : ℝ)) (v := u))
          rw [hconst]
          simp only [dotProduct, ← mul_sum]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
        have hsum2 : (2 * (d : ℝ)) * ∑ v : V, χ v = 0 := by linarith
        exact (mul_eq_zero.1 hsum2).resolve_left (mul_ne_zero two_ne_zero hd_ne)
      set n : ℝ := (Fintype.card V : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.2 hV
      have hχχ : χ ⬝ᵥ χ = n := by
        have hsq : ∀ v : V, χ v * χ v = 1 := fun v ↦ by dsimp only [χ]; split_ifs <;> ring
        simp only [dotProduct, hsq, sum_const, card_univ, nsmul_eq_mul, mul_one, n]
      set α : ℝ := (χ ⬝ᵥ z) / n
      set z₀ : V → ℝ := z - α • χ
      have hz₀_sum : ∑ v : V, z₀ v = 0 := by
        simp only [z₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
          hz, hsumχ, mul_zero, sub_zero]
      have hz₀_orth : χ ⬝ᵥ z₀ = 0 := by
        rw [dotProduct_sub, dotProduct_smul, hχχ, smul_eq_mul, div_mul_cancel₀ _ hn_pos.ne',
          sub_self]
      have hz₀_quad : z₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ z₀) ≤
          2 * Real.sqrt ((d : ℝ) - 1) * (z₀ ⬝ᵥ z₀) :=
        (le_abs_self _).trans (hquad z₀ hz₀_sum hz₀_orth)
      have hz_decomp : z = z₀ + α • χ := by
        ext v; simp only [z₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnorm : z ⬝ᵥ z = z₀ ⬝ᵥ z₀ + α ^ 2 * n := by
        rw [hz_decomp, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm z₀ χ, hz₀_orth, hχχ]
        simp only [smul_eq_mul, mul_zero, add_zero, zero_add]; ring
      have hAz₀_χ : z₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ χ) = 0 := by
        rw [hAχ, dotProduct_smul, dotProduct_comm z₀ χ, hz₀_orth, smul_zero]
      have hχ_Az₀ : χ ⬝ᵥ (G.adjMatrix ℝ *ᵥ z₀) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, G.transpose_adjMatrix, dotProduct_comm]
        exact hAz₀_χ
      have hray : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
          z₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ z₀) - (d : ℝ) * (α ^ 2 * n) := by
        rw [hz_decomp, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hAz₀_χ, hχ_Az₀,
          hAχ, dotProduct_smul, hχχ]
        simp only [smul_eq_mul, mul_zero, add_zero, zero_add]; ring
      have hdn : 0 ≤ (d : ℝ) * (α ^ 2 * n) := by positivity
      have hsn : 0 ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (α ^ 2 * n) := by positivity
      rw [hray, hnorm, mul_add]
      linarith

private theorem isSimple_secondEigenvalue_le_of_rayleigh {V D : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] [Nontrivial V] {R : Cslib.RotationMap V D} (hR : R.IsSimple)
    (hD : 0 < Fintype.card D) {lam : ℝ}
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (R.toSimpleGraph.adjMatrix ℝ *ᵥ z) ≤ lam * (z ⬝ᵥ z)) :
    R.secondEigenvalue ≤ lam / (Fintype.card D : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hd_pos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 hD
  refine R.secondEigenvalue_le_iff.2 fun f hf ↦ ?_
  have hsum : ∑ v : V, f v = 0 := by rw [← Fintype.card_mul_expect, hf, mul_zero]
  have hray := hspec f hsum
  have hexp_walk : (Fintype.card V : ℝ) * (Fintype.card D : ℝ) * (𝔼 v, f v * R.walk f v) =
      f ⬝ᵥ (R.toSimpleGraph.adjMatrix ℝ *ᵥ f) := by
    have h1 : (Fintype.card V : ℝ) * (𝔼 v, f v * R.walk f v) = ∑ v : V, f v * R.walk f v :=
      Fintype.card_mul_expect _
    calc (Fintype.card V : ℝ) * (Fintype.card D : ℝ) * (𝔼 v, f v * R.walk f v)
        = (Fintype.card D : ℝ) * ((Fintype.card V : ℝ) * 𝔼 v, f v * R.walk f v) := by ring
      _ = ∑ v : V, f v * ((Fintype.card D : ℝ) * R.walk f v) := by
            rw [h1, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = f ⬝ᵥ (R.toSimpleGraph.adjMatrix ℝ *ᵥ f) := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [hR.walk_apply_eq_adjMatrix_mulVec_div, mul_div_cancel₀ _ hd_pos.ne']
  have hexp_sq : (Fintype.card V : ℝ) * (𝔼 v, f v ^ 2) = f ⬝ᵥ f := by
    rw [Fintype.card_mul_expect]; exact sum_congr rfl fun _ _ ↦ sq _
  rw [← hexp_walk, ← hexp_sq] at hray
  rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
  exact le_of_mul_le_mul_left (by linarith) hn_pos

/-- For any simple rotation map `R : Cslib.RotationMap V D` of positive degree `|D|` whose
underlying simple graph satisfies `IsRamanujanBipartite R.toSimpleGraph |D|`, the normalized second
eigenvalue satisfies `R.secondEigenvalue ≤ 2 √(|D| - 1) / |D|`. The degree hypothesis `hD` keeps
the normalization `/ |D|` away from the junk value `x / 0 = 0`. -/
theorem Cslib.RotationMap.IsSimple.secondEigenvalue_le_of_isRamanujanBipartite
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] {R : Cslib.RotationMap V D}
    (hR : R.IsSimple) (hD : 0 < Fintype.card D)
    (hBip : Cslib.Ramanujan.IsRamanujanBipartite R.toSimpleGraph (Fintype.card D)) :
    R.secondEigenvalue ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [R.secondEigenvalue_eq_zero_of_subsingleton]; positivity
  · exact isSimple_secondEigenvalue_le_of_rayleigh hR hD fun z hz ↦ hBip.rayleigh_le hz

/-! ### 2. Combinatorial and one-sided spectral bounds on `SimpleGraph` -/

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

section RegularWalkBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem isSimple_adjMatrix_eq {d : ℕ} {R : Cslib.RotationMap V (Fin d)}
    (hRG : R.toSimpleGraph = G) :
    R.toSimpleGraph.adjMatrix ℝ = G.adjMatrix ℝ := by
  subst hRG
  ext u v
  simp only [adjMatrix_apply]
  by_cases h : R.toSimpleGraph.Adj u v <;> simp only [h, ↓reduceIte]

omit [Fintype V] in
private theorem isSimple_card_interedges_eq {d : ℕ} {R : Cslib.RotationMap V (Fin d)}
    (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) (S T : Finset V) :
    #(G.interedges S T) = #(R.interedges S T) := by
  subst hRG
  convert hR.card_interedges S T

omit [DecidableEq V] in
private theorem isSimple_smul_walk_eq {d : ℕ} {R : Cslib.RotationMap V (Fin d)}
    (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) (f : V → ℝ) :
    (d : ℝ) • R.walk f = G.adjMatrix ℝ *ᵥ f := by
  classical
  ext u
  rw [Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [Nat.cast_zero, zero_mul, G.adjMatrix_mulVec_apply]
    have hemp : G.neighborFinset u = ∅ := by
      ext w
      simp only [G.mem_neighborFinset, notMem_empty, iff_false]
      intro hadj
      rw [← hRG, hR.toSimpleGraph_adj_iff] at hadj
      obtain ⟨i, _⟩ := hadj
      exact i.elim0
    rw [hemp, sum_empty]
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
    rw [hR.walk_apply_eq_adjMatrix_mulVec_div, isSimple_adjMatrix_eq G hRG, Fintype.card_fin,
      mul_div_cancel₀ _ hd_ne]

private theorem isSimple_pow_walk_eq {d : ℕ} {R : Cslib.RotationMap V (Fin d)}
    (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) (k : ℕ) (f : V → ℝ) :
    ((d : ℝ) ^ k) • ((R.walk ^ k) f) = ((G.adjMatrix ℝ) ^ k) *ᵥ f := by
  induction k with
  | zero => simp only [pow_zero, one_smul, one_apply_eq_self, one_mulVec]
  | succ k ih =>
    have hstep : (R.walk ^ (k + 1)) f = R.walk ((R.walk ^ k) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ, mul_comm ((d : ℝ) ^ k) (d : ℝ), mul_smul, hstep, ← LinearMap.map_smul, ih,
      isSimple_smul_walk_eq G hR hRG, mulVec_mulVec, ← pow_succ']

omit [Fintype V] [DecidableEq V] in
private theorem interedges_eq_empty_of_isSimple_zero {R : Cslib.RotationMap V (Fin 0)}
    (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) (S T : Finset V) :
    G.interedges S T = ∅ := by
  classical
  rw [← card_eq_zero, isSimple_card_interedges_eq G hR hRG]
  exact card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun p _ ↦ p.2.elim0)

private theorem card_mul_compl_and_interedges_of_subsingleton [Subsingleton V] (S : Finset V) :
    (#S : ℝ) * (#Sᶜ : ℝ) = 0 ∧ G.interedges S Sᶜ = ∅ := by
  refine ⟨?_, ?_⟩
  · have hcardV : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have hadd := card_add_card_compl S
    rcases Nat.eq_zero_or_pos #S with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
    · have hc0 : #Sᶜ = 0 := by omega
      rw [hc0, Nat.cast_zero, mul_zero]
  · ext ⟨u, v⟩
    simp only [G.mem_interedges_iff, notMem_empty, iff_false, not_and]
    intro _ _ hadj
    exact G.ne_of_adj hadj (Subsingleton.elim u v)

private theorem dotProduct_deg_pow_sub_adjMatrix_pow {d : ℕ} {R : Cslib.RotationMap V (Fin d)}
    (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) {k : ℕ} (hk : 1 ≤ k) (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
        ((((d : ℝ) ^ k) • (1 : Matrix V V ℝ) - (G.adjMatrix ℝ) ^ k) *ᵥ
          fun v ↦ if v ∈ S then (1 : ℝ) else 0) =
      (Fintype.card (Fin d) : ℝ) ^ k * (Fintype.card V : ℝ) *
        (𝔼 v, (if v ∈ S then (1 : ℝ) else 0) *
          (R.walk ^ k) (fun w ↦ if w ∈ Sᶜ then 1 else 0) v) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hpow0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
    have hAk : ((G.adjMatrix ℝ) ^ k) *ᵥ (fun v ↦ if v ∈ S then (1 : ℝ) else 0) = 0 := by
      simpa only [Nat.cast_zero, hpow0, zero_smul] using
        (isSimple_pow_walk_eq G hR hRG k (fun v ↦ if v ∈ S then (1 : ℝ) else 0)).symm
    simp only [Nat.cast_zero, Fintype.card_fin, hpow0, zero_smul, zero_sub, neg_mulVec, hAk,
      neg_zero, dotProduct_zero, zero_mul]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd_pos
    set indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    set indSc : V → ℝ := fun w ↦ if w ∈ Sᶜ then 1 else 0
    rw [Fintype.card_fin, mul_assoc, Fintype.card_mul_expect, mul_sum,
      sub_mulVec, smul_mulVec, one_mulVec, ← isSimple_pow_walk_eq G hR hRG k indS]
    refine sum_congr rfl fun v _ ↦ ?_
    have hone : indS + indSc = fun _ ↦ (1 : ℝ) := funext fun w ↦ by
      simp only [Pi.add_apply, indS, indSc]
      by_cases hw : w ∈ S <;>
        simp only [hw, mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          add_zero, zero_add]
    have hwalk1 := congrFun (congrArg (R.walk ^ k) hone) v
    rw [map_add, Cslib.RotationMap.walk_pow_const] at hwalk1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwalk1 ⊢
    dsimp only [indS] at *
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, one_mul]
      linear_combination -((d : ℝ) ^ k) * hwalk1
    · simp only [hv, ↓reduceIte, zero_mul, mul_zero]

private theorem dotProduct_deg_sub_adjMatrix_eq_card_interedges {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
        (((d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ
          fun v ↦ if v ∈ S then (1 : ℝ) else 0) =
      (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  have h1 := dotProduct_deg_pow_sub_adjMatrix_pow G hR hRG (k := 1) le_rfl S
  simp only [pow_one, Fintype.card_fin] at h1
  rw [h1]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [interedges_eq_empty_of_isSimple_zero G hR hRG]
    simp only [Nat.cast_zero, zero_mul, card_empty]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd_pos
    have hcard := isSimple_card_interedges_eq G hR hRG S Sᶜ
    rw [hcard, mul_assoc, Fintype.card_mul_expect, mul_sum, Cslib.RotationMap.interedges,
      card_filter, Nat.cast_sum, sum_product]
    rw [← sum_subset (subset_univ S) (fun v _ hv ↦ by
      simp only [hv, ↓reduceIte, zero_mul, mul_zero])]
    refine sum_congr rfl fun v hv ↦ ?_
    simp only [hv, ↓reduceIte, one_mul, Cslib.RotationMap.walk_apply]
    have hfd : (d : ℝ) = (Fintype.card (Fin d) : ℝ) := by simp only [Fintype.card_fin]
    rw [hfd, Fintype.card_mul_expect]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num

omit [DecidableEq V] in
private theorem secondEigenvalue_le_of_rayleigh {d : ℕ} (hd_pos : 0 < d) [Nontrivial V]
    {R : Cslib.RotationMap V (Fin d)} (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) {lam : ℝ}
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ lam * (z ⬝ᵥ z)) :
    R.secondEigenvalue ≤ lam / (d : ℝ) := by
  classical
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hadj : R.toSimpleGraph.adjMatrix ℝ = G.adjMatrix ℝ := by
    ext u v
    simp only [adjMatrix_apply, hRG]
  simpa only [hcard] using isSimple_secondEigenvalue_le_of_rayleigh hR (hcard.symm ▸ hd_pos)
    fun z hz ↦ by rw [hadj]; exact hspec z hz

/-- **Two-step cut-walk upper bound (`SimpleGraph`):** for any `d`-regular simple graph `G` and
`S : Finset V`, `1_S ⬝ᵥ ((d² I - A²) *ᵥ 1_S) ≤ (2 d - 2) #(G.interedges S Sᶜ)`. -/
theorem walk_two_le_mul_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      ((((d : ℝ) ^ 2) • (1 : Matrix V V ℝ) - (G.adjMatrix ℝ) ^ 2) *ᵥ
        fun v ↦ if v ∈ S then (1 : ℝ) else 0) ≤
      (2 * (d : ℝ) - 2) * (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  rw [dotProduct_deg_pow_sub_adjMatrix_pow G hR hRG (by omega) S,
    isSimple_card_interedges_eq G hR hRG S Sᶜ]
  simpa only [Fintype.card_fin] using R.walk_two_le_mul_card_interedges S

/-- **Shifted 3-step cut-walk upper bound (`SimpleGraph`):** for any `d`-regular simple graph `G`
and `S : Finset V`,
`1_S ⬝ᵥ (((d³ I - A³) - 3(d - 1)(d I - A)) *ᵥ 1_S) ≤ (3 d² - 7 d + 5) #(G.interedges S Sᶜ)`. -/
theorem walk_three_sub_mul_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (((((d : ℝ) ^ 3) • (1 : Matrix V V ℝ) - (G.adjMatrix ℝ) ^ 3) -
        (3 * ((d : ℝ) - 1)) • ((d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)) *ᵥ
        fun v ↦ if v ∈ S then (1 : ℝ) else 0) ≤
      (3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5) * (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_deg_sub_adjMatrix_eq_card_interedges G hreg S,
    dotProduct_deg_pow_sub_adjMatrix_pow G hR hRG (by omega) S]
  have hcard := isSimple_card_interedges_eq G hR hRG S Sᶜ
  have hw3 := R.walk_three_le_mul_card_interedges S
  rw [Fintype.card_fin, ← hcard] at hw3
  rw [Fintype.card_fin]
  linarith

/-- **One-sided 2-step spectral edge expansion (`SimpleGraph`):** for any `d`-regular simple graph
`G` whose mean-zero Rayleigh quotients satisfy `z ⬝ᵥ (A *ᵥ z) ≤ lam (z ⬝ᵥ z)` (including bipartite
graphs with minimum eigenvalue `-d`),
`2 d (d - lam) |S| |Sᶜ| ≤ (3 d - 2 - lam) |V| #(G.interedges S Sᶜ)`.

Strictly improves 1-step Alon–Milman iff `d - 2 < lam < d`, and loses to 1-step whenever
`lam < d - 2` (in particular for `d ≥ 7` on `d`-regular Ramanujan graphs). -/
theorem walk2_oneSided_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {lam : ℝ}
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ lam * (z ⬝ᵥ z))
    (S : Finset V) :
    2 * (d : ℝ) * ((d : ℝ) - lam) * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      (3 * (d : ℝ) - 2 - lam) * (Fintype.card V : ℝ) * (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨hprod0, hinter0⟩ := card_mul_compl_and_interedges_of_subsingleton G S
    rw [mul_assoc (2 * (d : ℝ) * ((d : ℝ) - lam)), hprod0, mul_zero, hinter0, card_empty,
      Nat.cast_zero, mul_zero]
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [interedges_eq_empty_of_isSimple_zero G hR hRG]
      simp only [Nat.cast_zero, mul_zero, zero_mul, card_empty, le_refl]
    · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
      have hμ := secondEigenvalue_le_of_rayleigh G hd_pos hR hRG hspec
      have hw2 := R.walk2_le_card_interedges_compl_of_secondEigenvalue_le hμ S
      have hcard := isSimple_card_interedges_eq G hR hRG S Sᶜ
      rw [Fintype.card_fin, ← hcard] at hw2
      calc 2 * (d : ℝ) * ((d : ℝ) - lam) * (#S : ℝ) * (#Sᶜ : ℝ)
          = 2 * (1 - lam / (d : ℝ)) * (d : ℝ) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) := by
            field_simp [hd_ne]
        _ ≤ ((3 - lam / (d : ℝ)) * (d : ℝ) - 2) * (Fintype.card V : ℝ) *
              (#(G.interedges S Sᶜ) : ℝ) := hw2
        _ = (3 * (d : ℝ) - 2 - lam) * (Fintype.card V : ℝ) *
              (#(G.interedges S Sᶜ) : ℝ) := by
            field_simp [hd_ne]; ring

/-- **General-`lam` one-sided 3-step SOS spectral edge expansion (`SimpleGraph`):** for any
`d`-regular simple graph `G` whose mean-zero Rayleigh quotients satisfy
`z ⬝ᵥ (A *ᵥ z) ≤ lam (z ⬝ᵥ z)` (including bipartite graphs),
`(d - lam) (d + lam / 2)² |S| |Sᶜ| ≤
  (3 d² - 4 d + 2 - (3 / 4) lam²) |V| #(G.interedges S Sᶜ)`.

As `lam → d⁻`, its multiplier `9 d² / (9 d² - 16 d + 8)` relative to 1-step strictly beats both
1-step (`1`) and 2-step (`d / (d - 1)`) for every `d ≥ 2`. -/
theorem walk3_oneSided_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {lam : ℝ}
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ lam * (z ⬝ᵥ z))
    (S : Finset V) :
    ((d : ℝ) - lam) * ((d : ℝ) + lam / 2) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      (3 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2 - (3 / 4 : ℝ) * lam ^ 2) *
        (Fintype.card V : ℝ) * (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨hprod0, hinter0⟩ := card_mul_compl_and_interedges_of_subsingleton G S
    rw [mul_assoc (((d : ℝ) - lam) * ((d : ℝ) + lam / 2) ^ 2), hprod0, mul_zero, hinter0,
      card_empty, Nat.cast_zero, mul_zero]
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · obtain ⟨a, b, hab⟩ := exists_pair_ne V
      let z : V → ℝ := fun v ↦ if v = a then 1 else if v = b then -1 else 0
      have hz_sum : ∑ v : V, z v = 0 := by
        have hab_sub : ({a, b} : Finset V) ⊆ univ := subset_univ _
        rw [← sum_subset hab_sub (fun v _ hv ↦ by
          simp only [mem_insert, mem_singleton, not_or] at hv
          simp only [z, hv.1, hv.2, ↓reduceIte])]
        rw [sum_pair hab]
        simp only [z, hab.symm, ↓reduceIte]; ring
      have hAz : G.adjMatrix ℝ *ᵥ z = 0 := by
        simpa only [Nat.cast_zero, zero_smul] using (isSimple_smul_walk_eq G hR hRG z).symm
      have hzz : z ⬝ᵥ z = 2 := by
        have hab_sub : ({a, b} : Finset V) ⊆ univ := subset_univ _
        change ∑ v : V, z v * z v = 2
        rw [← sum_subset hab_sub (fun v _ hv ↦ by
          simp only [mem_insert, mem_singleton, not_or] at hv
          simp only [z, hv.1, hv.2, ↓reduceIte, mul_zero])]
        rw [sum_pair hab]
        simp only [z, hab.symm, ↓reduceIte]; ring
      have hlam_nn : 0 ≤ lam := by
        have h0 := hspec z hz_sum
        rw [hAz, dotProduct_zero, hzz] at h0
        linarith
      rw [interedges_eq_empty_of_isSimple_zero G hR hRG, card_empty, Nat.cast_zero, mul_zero]
      have hnonpos : -lam * (lam / 2) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) ≤ 0 := by
        have hnn : 0 ≤ lam * (lam / 2) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) := by positivity
        linarith
      simpa only [Nat.cast_zero, zero_sub, zero_add] using hnonpos
    · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
      have hμ := secondEigenvalue_le_of_rayleigh G hd_pos hR hRG hspec
      have hw3 := R.walk3_le_card_interedges_compl_of_secondEigenvalue_le hμ S
      have hcard := isSimple_card_interedges_eq G hR hRG S Sᶜ
      rw [Fintype.card_fin, ← hcard] at hw3
      calc ((d : ℝ) - lam) * ((d : ℝ) + lam / 2) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ)
          = (1 - lam / (d : ℝ)) * (1 + (lam / (d : ℝ)) / 2) ^ 2 * (d : ℝ) ^ 3 *
              (#S : ℝ) * (#Sᶜ : ℝ) := by
            field_simp [hd_ne]
        _ ≤ ((3 - (3 / 4 : ℝ) * (lam / (d : ℝ)) ^ 2) * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) *
              (Fintype.card V : ℝ) * (#(G.interedges S Sᶜ) : ℝ) := hw3
        _ = (3 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2 - (3 / 4 : ℝ) * lam ^ 2) *
              (Fintype.card V : ℝ) * (#(G.interedges S Sᶜ) : ℝ) := by
            field_simp [hd_ne]; ring

/-- **Closed-form 3-step SOS Ramanujan edge-expansion bound (`SimpleGraph`, `1 ≤ d`):** for any
`d`-regular one-sided Ramanujan graph `G` (`z ⬝ᵥ (A *ᵥ z) ≤ 2 √(d - 1) (z ⬝ᵥ z)` on mean-zero
vectors, including bipartite Ramanujan graphs),
`(d (d² - 3 d + 3) - 2 (d - 1) √(d - 1)) |S| |Sᶜ| ≤
  (3 d² - 7 d + 5) |V| #(G.interedges S Sᶜ)`.

**Dominance regime:** Strictly beats both 1-step and 2-step for `d ∈ {3, 4}`, is strictly
dominated by `walk2_oneSided_le_card_interedges` at `d = 5` (`49 / 180 < 5 / 18`), and is
**strictly weaker than 1-step mixing for every `d ≥ 6`** (losing `3×` as `d → ∞`). -/
theorem ramanujan_walk3_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d)
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (z ⬝ᵥ z))
    (S : Finset V) :
    ((d : ℝ) * ((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) -
        2 * ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1)) * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      (3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  set s : ℝ := Real.sqrt ((d : ℝ) - 1)
  have hs_sq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hd_eq : (d : ℝ) = s ^ 2 + 1 := by linarith
  have hw3 := walk3_oneSided_le_card_interedges G hreg (lam := 2 * s) hspec S
  have hlhs : ((d : ℝ) - 2 * s) * ((d : ℝ) + (2 * s) / 2) ^ 2 =
      (d : ℝ) * ((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) - 2 * ((d : ℝ) - 1) * s := by
    rw [hd_eq]; ring
  have hrhs : 3 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2 - (3 / 4 : ℝ) * (2 * s) ^ 2 =
      3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5 := by
    linear_combination -3 * hs_sq
  rwa [hlhs, hrhs] at hw3

private theorem bisection_card_mul_compl {S : Finset V} (hS : 2 * #S = Fintype.card V) :
    (#S : ℝ) * (#Sᶜ : ℝ) = (#S : ℝ) ^ 2 ∧ (Fintype.card V : ℝ) = 2 * (#S : ℝ) := by
  have hadd := card_add_card_compl S
  have hcompl : #Sᶜ = #S := by omega
  refine ⟨by rw [hcompl, sq], ?_⟩
  exact_mod_cast hS.symm

private theorem bisection_div_of_mul_le {V : Type*} [Fintype V] {c : ℝ} {a b : ℝ} (ha : 0 < a)
    {e : ℝ} (he_nn : 0 ≤ e) (h : ∀ (_ : 0 < Fintype.card V), b * ((Fintype.card V : ℝ) / 2) ^ 2 ≤
      a * (Fintype.card V : ℝ) * e) (hc : c = b / (4 * a)) :
    c * (Fintype.card V : ℝ) ≤ e := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · rwa [hV, Nat.cast_zero, mul_zero]
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hV
    have hmain := h hV
    have hscaled : a * (Fintype.card V : ℝ) * (c * (Fintype.card V : ℝ)) ≤
        a * (Fintype.card V : ℝ) * e := by
      have : a * (Fintype.card V : ℝ) * ((b / (4 * a)) * (Fintype.card V : ℝ)) =
          b * ((Fintype.card V : ℝ) / 2) ^ 2 := by field_simp [ha.ne']; ring
      rw [hc, this]; exact hmain
    exact le_of_mul_le_mul_left hscaled (mul_pos ha hn_pos)

/-- **Cubic Ramanujan bisection bound (`d = 3`, 3-step SOS):** every balanced vertex cut
(`2 * #S = |V|`) in a 3-regular one-sided Ramanujan simple graph (including bipartite cubic
Ramanujan graphs) satisfies `((9 - 4 √2) / 44) |V| ≤ #(G.interedges S Sᶜ)` (`> 0.07598 |V|`,
strictly beating 2-step `0.06169 |V|` and 1-step `0.04289 |V|`). -/
theorem cubic_ramanujan_bisection_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt 2 * (z ⬝ᵥ z))
    {S : Finset V} (hS : 2 * #S = Fintype.card V) :
    ((9 - 4 * Real.sqrt 2) / 44) * (Fintype.card V : ℝ) ≤ (#(G.interedges S Sᶜ) : ℝ) := by
  refine bisection_div_of_mul_le (a := 11) (b := 9 - 4 * Real.sqrt 2) (by norm_num)
    (Nat.cast_nonneg _) (fun _ ↦ ?_) (by ring)
  obtain ⟨hprod, hn_eq⟩ := bisection_card_mul_compl hS
  have h3sub : Real.sqrt (((3 : ℕ) : ℝ) - 1) = Real.sqrt 2 := by norm_num
  have hmain := ramanujan_walk3_le_card_interedges G (by decide : 1 ≤ 3) hreg
    (fun z hz ↦ by rw [h3sub]; exact hspec z hz) S
  rw [h3sub, mul_assoc, hprod] at hmain; norm_num at hmain
  rw [hn_eq] at hmain ⊢; linarith

/-- **Quartic Ramanujan bisection bound (`d = 4`, 3-step SOS):** every balanced vertex cut
(`2 * #S = |V|`) in a 4-regular one-sided Ramanujan simple graph (including bipartite 4-regular
Ramanujan graphs) satisfies `((28 - 6 √3) / 100) |V| ≤ #(G.interedges S Sᶜ)` (`> 0.17607 |V|`,
strictly beating 2-step `0.16399 |V|` and 1-step `0.13397 |V|`). -/
theorem quartic_ramanujan_bisection_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt 3 * (z ⬝ᵥ z))
    {S : Finset V} (hS : 2 * #S = Fintype.card V) :
    ((28 - 6 * Real.sqrt 3) / 100) * (Fintype.card V : ℝ) ≤ (#(G.interedges S Sᶜ) : ℝ) := by
  refine bisection_div_of_mul_le (a := 25) (b := 28 - 6 * Real.sqrt 3) (by norm_num)
    (Nat.cast_nonneg _) (fun _ ↦ ?_) (by ring)
  obtain ⟨hprod, hn_eq⟩ := bisection_card_mul_compl hS
  have h4sub : Real.sqrt (((4 : ℕ) : ℝ) - 1) = Real.sqrt 3 := by norm_num
  have hmain := ramanujan_walk3_le_card_interedges G (by decide : 1 ≤ 4) hreg
    (fun z hz ↦ by rw [h4sub]; exact hspec z hz) S
  rw [h4sub, mul_assoc, hprod] at hmain; norm_num at hmain
  rw [hn_eq] at hmain ⊢; linarith

/-- **Quintic Ramanujan bisection bound (`d = 5`, 2-step walk):** every balanced vertex cut
(`2 * #S = |V|`) in a 5-regular one-sided Ramanujan simple graph (`lam = 2 √4 = 4`, including
bipartite 5-regular Ramanujan graphs) satisfies `(5 / 18) |V| ≤ #(G.interedges S Sᶜ)`
(`= (50 / 180) |V|`, derived from `walk2_oneSided_le_card_interedges` and strictly dominating both
3-step `(49 / 180) |V|` and 1-step `(1 / 4) |V| = (45 / 180) |V|`). -/
theorem quintic_ramanujan_bisection_le_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5)
    (hspec : ∀ z : V → ℝ, ∑ v, z v = 0 →
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 4 * (z ⬝ᵥ z))
    {S : Finset V} (hS : 2 * #S = Fintype.card V) :
    (5 / 18 : ℝ) * (Fintype.card V : ℝ) ≤ (#(G.interedges S Sᶜ) : ℝ) := by
  refine bisection_div_of_mul_le (a := 9) (b := 10) (by norm_num)
    (Nat.cast_nonneg _) (fun _ ↦ ?_) (by norm_num)
  obtain ⟨hprod, hn_eq⟩ := bisection_card_mul_compl hS
  have hmain := walk2_oneSided_le_card_interedges G hreg (lam := 4) hspec S
  rw [mul_assoc, hprod] at hmain; norm_num at hmain
  rw [hn_eq] at hmain ⊢; linarith

/-- **Unconditional connected simple bipartite cubic bisection family (`d = 3`):** combining
`Cslib.Ramanujan.exists_bipartite_ramanujan_family`, `IsRamanujanBipartite.rayleigh_le`, and
`cubic_ramanujan_bisection_le_card_interedges`, for every `k : ℕ` there exists a connected
3-regular bipartite Ramanujan **simple** graph on `2 ^ (k + 1) * 3` vertices in which every
balanced vertex cut (`2 * #S = |V|`) crosses at least `((9 - 4 √2) / 44) |V|` edges
(`> 0.07598 |V|`). -/
theorem exists_connected_bipartite_cubic_bisection (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * 3))) (_ : DecidableRel G.Adj),
      G.Connected ∧ Cslib.Ramanujan.IsRamanujanBipartite G 3 ∧
        ∀ S : Finset (Fin (2 ^ (k + 1) * 3)),
          2 * #S = 2 ^ (k + 1) * 3 →
            ((9 - 4 * Real.sqrt 2) / 44) * ((2 ^ (k + 1) * 3 : ℕ) : ℝ) ≤
              (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨G, hdec, hconn, hBip⟩ :=
    Cslib.Ramanujan.exists_bipartite_ramanujan_family (d := 3) (by decide) k
  refine ⟨G, hdec, hconn, hBip, fun S hS ↦ ?_⟩
  have h3sub : Real.sqrt (((3 : ℕ) : ℝ) - 1) = Real.sqrt 2 := by norm_num
  simpa only [Fintype.card_fin] using cubic_ramanujan_bisection_le_card_interedges G hBip.1
    (fun z hz ↦ by simpa only [h3sub] using hBip.rayleigh_le hz)
    (by rwa [Fintype.card_fin])

/-- **Unconditional connected simple bipartite quartic bisection family (`d = 4`):**
for every `k : ℕ`, there exists a connected 4-regular bipartite Ramanujan **simple** graph on
`2 ^ (k + 1) * 4` vertices in which every balanced vertex cut crosses at least
`((28 - 6 √3) / 100) |V|` edges (`> 0.17607 |V|`). -/
theorem exists_connected_bipartite_quartic_bisection (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * 4))) (_ : DecidableRel G.Adj),
      G.Connected ∧ Cslib.Ramanujan.IsRamanujanBipartite G 4 ∧
        ∀ S : Finset (Fin (2 ^ (k + 1) * 4)),
          2 * #S = 2 ^ (k + 1) * 4 →
            ((28 - 6 * Real.sqrt 3) / 100) * ((2 ^ (k + 1) * 4 : ℕ) : ℝ) ≤
              (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨G, hdec, hconn, hBip⟩ :=
    Cslib.Ramanujan.exists_bipartite_ramanujan_family (d := 4) (by decide) k
  refine ⟨G, hdec, hconn, hBip, fun S hS ↦ ?_⟩
  have h4sub : Real.sqrt (((4 : ℕ) : ℝ) - 1) = Real.sqrt 3 := by norm_num
  simpa only [Fintype.card_fin] using quartic_ramanujan_bisection_le_card_interedges G hBip.1
    (fun z hz ↦ by simpa only [h4sub] using hBip.rayleigh_le hz)
    (by rwa [Fintype.card_fin])

/-- **Unconditional connected simple bipartite quintic bisection family (`d = 5`):**
for every `k : ℕ`, there exists a connected 5-regular bipartite Ramanujan **simple** graph on
`2 ^ (k + 1) * 5` vertices in which every balanced vertex cut crosses at least
`(5 / 18) |V|` edges (`≈ 0.27778 |V|`). -/
theorem exists_connected_bipartite_quintic_bisection (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * 5))) (_ : DecidableRel G.Adj),
      G.Connected ∧ Cslib.Ramanujan.IsRamanujanBipartite G 5 ∧
        ∀ S : Finset (Fin (2 ^ (k + 1) * 5)),
          2 * #S = 2 ^ (k + 1) * 5 →
            (5 / 18 : ℝ) * ((2 ^ (k + 1) * 5 : ℕ) : ℝ) ≤ (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨G, hdec, hconn, hBip⟩ :=
    Cslib.Ramanujan.exists_bipartite_ramanujan_family (d := 5) (by decide) k
  refine ⟨G, hdec, hconn, hBip, fun S hS ↦ ?_⟩
  have h5sub : 2 * Real.sqrt (((5 : ℕ) : ℝ) - 1) = 4 := by
    rw [show ((5 : ℕ) : ℝ) - 1 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  simpa only [Fintype.card_fin] using quintic_ramanujan_bisection_le_card_interedges G hBip.1
    (fun z hz ↦ by simpa only [h5sub] using hBip.rayleigh_le hz)
    (by rwa [Fintype.card_fin])

/-- **Unconditional all-degree connected simple bipartite Ramanujan bisection family (`d ≥ 3`):**
preserves the `IsRamanujanBipartite G d` witness on `2 ^ (k + 1) * d` vertices with the 3-step SOS
cut bound `ramanujan_walk3_le_card_interedges` for every `d ≥ 3` and every cut `S`. -/
theorem exists_connected_bipartite_ramanujan_walk3_family {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      G.Connected ∧ Cslib.Ramanujan.IsRamanujanBipartite G d ∧
        ∀ S : Finset (Fin (2 ^ (k + 1) * d)),
          ((d : ℝ) * ((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) -
              2 * ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1)) *
            (#S : ℝ) * (#Sᶜ : ℝ) ≤
          (3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5) *
            ((2 ^ (k + 1) * d : ℕ) : ℝ) * (#(G.interedges S Sᶜ) : ℝ) := by
  obtain ⟨G, hdec, hconn, hBip⟩ :=
    Cslib.Ramanujan.exists_bipartite_ramanujan_family (d := d) hd k
  exact ⟨G, hdec, hconn, hBip, fun S ↦ by
    simpa only [Fintype.card_fin] using
      ramanujan_walk3_le_card_interedges G (by omega) hBip.1 (fun _ hz ↦ hBip.rayleigh_le hz) S⟩

end RegularWalkBounds

end Cslib.ForMathlib.SimpleGraph

end

