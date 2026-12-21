/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Contributors to cslib-frontier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.SumRing

/-!
# Padded-product hypergraph two-coloring and base-optimal branching-program decompositions

This module strengthens the hypergraph two-coloring arguments underlying the balanced-rectangle
decompositions in `CslibFrontier.Computability.BranchingProgram.ReadK` and
`CslibFrontier.Computability.BranchingProgram.TimeSpace`.

In both earlier arguments, averaging `|A_U| · |B_U|` over uniform two-colorings `U ⊆ Fin L` and
then bounding the larger foot trivially by `m` forfeits a square-root factor in the exponential
base (`4^k` instead of `2^k` in `ReadK`; `256^k` instead of `4^k` and `2^k` in `TimeSpace`).
Instead, we equalize every vertex's hyperedge degree to `d_max` by adjoining pairwise-disjoint
dummy epochs `Fin L ⊕ Σ i : V, Fin (d_max - #(E i))`, compute both exact moments
`𝔼[|Â| + |B̂|] = 2 · |V| · 2^{-d_max}` and `𝔼[|Â| · |B̂|] = |DisjPairs(V)| · 4^{-d_max}`, and apply
the pointwise inequality `a * b ≤ min a b * (a + b)`. This eliminates the trivial `|B| ≤ m` step
and extracts the exact base `2^{-d_max}`.

## Main results

* `Cslib.BranchingPrograms.exists_padded_twoColoring_min_ge`: original padded-product hypergraph
  two-coloring lemma for a nonempty vertex set, establishing
  `⌈|DisjPairs(V)| / (2 * |V| * 2 ^ d_max)⌉ ≤ min |A_U| |B_U|` with `Disjoint A_U B_U`.
* `Cslib.BranchingPrograms.exists_balanced_disjoint_sets_of_bounded_freq_two_pow` and
  `Cslib.BranchingPrograms.NBP.exists_balancedRectangle_cover_of_isReadK_two_pow`: original
  base-optimal `4 ^ k → 2 ^ k` upgrade of the syntactic read-`k` balanced-rectangle cover
  ([Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993],
  [Okol'nishnikova][Okolnishnikova1993]), raising rectangle width to `m / (16 * 2 ^ k)` for
  `m ≥ 64 * k ^ 2 * 2 ^ k` at unchanged cover size `(P.wireCount + 1) ^ (4 * k ^ 2)`.
* `Cslib.BranchingPrograms.completeHypergraph_min_le_two_pow`,
  `Cslib.BranchingPrograms.completeHypergraph_min_lt_two_pow`, and
  `Cslib.BranchingPrograms.completeHypergraph_deg_le`: exact base-`2 ^ k` upper barrier on the
  complete `k`-uniform hypergraph `K_L^{(k)}`, proving `2 ^ k * min |A_U| |B_U| ≤ C(L, k)` for
  every coloring `U` (strict for `2 ≤ k ≤ L`).
* `Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime_four_pow` and
  `Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime_two_pow`:
  two-tier (`256 ^ k → 4 ^ k → 2 ^ k`) upgrades of the general non-oblivious epoch-trace
  decomposition ([Beame, Saks, Sun and Vee][BeameSaksSunVee2003], [Ajtai][Ajtai1999]) using exact
  binomial double-counting over disjoint `(s', s')`-pairs without `s → s / 2` halving.
* `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_lower_bound_four_pow`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_space_lower_bound_two_pow`, and
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_sharp_log_lower_bound`: fixed-problem
  `p`-way time–space tradeoffs for explicit Cauchy quadratic forms over `𝔽_p`, sharpening the
  logarithmic slope in `TimeSpace.lean` from `1 / 11` to `1 - o(1)`
  (`m * Nat.log 2 (m / (S + 1)) ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12)`).

## References

* [M. Ajtai, *A Non-linear Time Lower Bound for Boolean Branching Programs*][Ajtai1999]
* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

/-! ### Section 1: Padded-product hypergraph two-coloring lemma -/

/-- Exact count of subsets `S : Finset α` containing `P` and disjoint from `Q` for disjoint
`P, Q : Finset α`. -/
private theorem card_filter_subset_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) :
    #{S : Finset α | P ⊆ S ∧ Disjoint Q S} = 2 ^ (Fintype.card α - (#P + #Q)) := by
  have hbij : #{S : Finset α | P ⊆ S ∧ Disjoint Q S} = #((P ∪ Q)ᶜ.powerset) := by
    refine Finset.card_bij (fun S _ => S \ P) (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ hEq => ?_)
      (fun T hT => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hS
      simp [mem_powerset, subset_compl_iff_disjoint_right, sdiff_disjoint,
        hS.2.symm.mono_left sdiff_subset]
    · rw [← union_sdiff_of_subset (mem_filter.mp hS₁).2.1,
        ← union_sdiff_of_subset (mem_filter.mp hS₂).2.1, hEq]
    · rw [mem_powerset, subset_compl_iff_disjoint_right, disjoint_union_right] at hT
      exact ⟨P ∪ T, mem_filter.mpr ⟨mem_univ _, subset_union_left,
        disjoint_union_right.mpr ⟨hd.symm, hT.2.symm⟩⟩, union_sdiff_cancel_left hT.1.symm⟩
  rw [hbij, card_powerset, card_compl, card_union_of_disjoint hd]

/-- Multiplicative form of the padded-product hypergraph two-coloring lemma: adjoining
pairwise-disjoint dummy epochs `Fin L ⊕ Σ i : V, Fin (d_max - #(E i))` equalizes all vertex
degrees to `d_max`, yielding a subset `U : Finset (Fin L)` with `Disjoint A_U B_U` and
`#(DisjPairs(V)) ≤ 2 * #V * 2 ^ d_max * min #A_U #B_U`. -/
private theorem exists_padded_twoColoring_mul_le {ι : Type*} {L d_max : ℕ}
    (V : Finset ι) (E : ι → Finset (Fin L))
    (hpos : ∀ i ∈ V, 1 ≤ (E i).card) (hle : ∀ i ∈ V, (E i).card ≤ d_max) :
    ∃ U : Finset (Fin L),
      let A := V.filter fun i => E i ⊆ U
      let B := V.filter fun i => Disjoint (E i) U
      let disjPairs := (V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)
      Disjoint A B ∧
      disjPairs.card ≤ 2 * V.card * 2 ^ d_max * min A.card B.card := by
  classical
  let disjPairs : Finset (ι × ι) := (V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)
  have hAB_disj (U : Finset (Fin L)) :
      Disjoint (V.filter fun i => E i ⊆ U) (V.filter fun i => Disjoint (E i) U) :=
    disjoint_left.mpr fun i hiA hiB => by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (hpos i (mem_filter.mp hiA).1)
      exact disjoint_left.mp (mem_filter.mp hiB).2 he ((mem_filter.mp hiA).2 he)
  by_cases hdp0 : disjPairs.card = 0
  · exact ⟨∅, hAB_disj ∅, by simp [disjPairs, hdp0]⟩
  -- Nonempty disjoint-pair regime: adjoin pairwise-disjoint dummy epochs to equalize degrees.
  let Ω := Fin L ⊕ Σ i : V, Fin (d_max - (E i.val).card)
  let N : ℕ := Fintype.card Ω
  let inlEmb : Fin L ↪ Ω := ⟨Sum.inl, Sum.inl_injective⟩
  let dummyEmb (i : V) : Fin (d_max - (E i.val).card) ↪ Ω :=
    ⟨fun r => Sum.inr ⟨i, r⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
  let Ehat (i : V) : Finset Ω := (E i.val).map inlEmb ∪ Finset.univ.map (dummyEmb i)
  have hEhat_disj_parts (i j : V) :
      Disjoint ((E i.val).map inlEmb) (Finset.univ.map (dummyEmb j)) :=
    disjoint_left.mpr fun ω h1 h2 => by
      rcases mem_map.mp h1 with ⟨_, _, rfl⟩
      simp [dummyEmb] at h2
  have hEhat_card (i : V) : (Ehat i).card = d_max := by
    rw [card_union_of_disjoint (hEhat_disj_parts i i), card_map, card_map, card_univ,
      Fintype.card_fin]
    have := hle i.val i.property
    omega
  have hEhat_disj_iff (i j : V) : Disjoint (Ehat i) (Ehat j) ↔ Disjoint (E i.val) (E j.val) := by
    simp only [Ehat, disjoint_union_left, disjoint_union_right, disjoint_map]
    refine ⟨fun h => h.1.1, fun hd => ⟨⟨hd, (hEhat_disj_parts j i).symm⟩, hEhat_disj_parts i j,
      disjoint_left.mpr fun ω h1 h2 => ?_⟩⟩
    rcases mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases mem_map.mp h2 with ⟨_, _, hEq⟩
    obtain rfl : j = i := (Sigma.mk.inj (Sum.inr.inj hEq)).1
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hpos j.val j.property)
    exact disjoint_left.mp hd he he
  -- Since `disjPairs` is nonempty, `2 * d_max ≤ N`.
  have h2d_le_N : 2 * d_max ≤ N := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdp0)
    rw [mem_filter, mem_product] at hp
    have hcard_u : (Ehat ⟨p.1, hp.1.1⟩ ∪ Ehat ⟨p.2, hp.1.2⟩).card ≤ N := card_le_univ _
    rw [card_union_of_disjoint ((hEhat_disj_iff _ _).mpr hp.2), hEhat_card, hEhat_card] at hcard_u
    omega
  let Ahat : Finset Ω → Finset V := fun Uhat => Finset.univ.filter fun i => Ehat i ⊆ Uhat
  let Bhat : Finset Ω → Finset V := fun Uhat => Finset.univ.filter fun i => Disjoint (Ehat i) Uhat
  -- First moment: `∑ Uhat, (#(Ahat Uhat) + #(Bhat Uhat)) = 2 * #V * 2 ^ (N - d_max)`.
  have hsum_add :
      ∑ Uhat : Finset Ω, ((Ahat Uhat).card + (Bhat Uhat).card) =
        2 * V.card * 2 ^ (N - d_max) := by
    have hmom (P : V → Finset Ω → Prop) [∀ i, DecidablePred (P i)]
        (hP : ∀ i, #{Uhat : Finset Ω | P i Uhat} = 2 ^ (N - d_max)) :
        ∑ Uhat : Finset Ω, #{i : V | P i Uhat} = V.card * 2 ^ (N - d_max) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simpa [← Finset.card_filter] using Finset.sum_congr rfl fun i (_ : i ∈ univ) => hP i
    rw [Finset.sum_add_distrib,
      hmom (fun i Uhat => Ehat i ⊆ Uhat) fun i => by
        simpa [hEhat_card] using card_filter_subset_disjoint (Ehat i) ∅ (disjoint_empty_right _),
      hmom (fun i Uhat => Disjoint (Ehat i) Uhat) fun i => by
        simpa [hEhat_card] using card_filter_subset_disjoint ∅ (Ehat i) (disjoint_empty_left _)]
    ring
  -- Second moment: `∑ Uhat, #(Ahat Uhat) * #(Bhat Uhat) = #disjPairs * 2 ^ (N - 2 * d_max)`.
  have hsum_mul :
      ∑ Uhat : Finset Ω, (Ahat Uhat).card * (Bhat Uhat).card =
        disjPairs.card * 2 ^ (N - 2 * d_max) := by
    calc ∑ Uhat : Finset Ω, (Ahat Uhat).card * (Bhat Uhat).card
        = ∑ i : V, ∑ j : V, #{Uhat : Finset Ω | Ehat i ⊆ Uhat ∧ Disjoint (Ehat j) Uhat} := by
            simp only [Ahat, Bhat, Finset.card_filter, Finset.sum_mul_sum]
            sum_ring [ite_mul, one_mul, zero_mul, ite_and]
      _ = ∑ i : V, ∑ j : V,
            if Disjoint (E i.val) (E j.val) then 2 ^ (N - 2 * d_max) else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hd : Disjoint (E i.val) (E j.val)
          · rw [ite_eq_left hd, card_filter_subset_disjoint (Ehat i) (Ehat j)
              ((hEhat_disj_iff i j).mpr hd), hEhat_card i, hEhat_card j, two_mul]
          · rw [ite_eq_right hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun _ _ ⟨hsub, hdisj⟩ =>
              hd ((hEhat_disj_iff i j).mp (disjoint_of_subset_left hsub hdisj.symm))
      _ = (∑ i : V, ∑ j : V, if Disjoint (E i.val) (E j.val) then (1 : ℕ) else 0) *
            2 ^ (N - 2 * d_max) := by
          sum_ring [ite_mul, one_mul, zero_mul]
      _ = disjPairs.card * 2 ^ (N - 2 * d_max) := by
          simp only [disjPairs, Finset.card_filter, Finset.sum_product]
          congr 1
          exact (Finset.sum_congr rfl fun i _ =>
            Finset.sum_coe_sort V fun j => if Disjoint (E i.val) (E j) then 1 else 0).trans
            (Finset.sum_coe_sort V fun i => ∑ j ∈ V, if Disjoint (E i) (E j) then 1 else 0)
  -- Pick `Uhat*` maximizing `min #(Ahat Uhat) #(Bhat Uhat)`.
  obtain ⟨Ustar, _, hmax⟩ := Finset.exists_max_image (univ : Finset (Finset Ω))
    (fun Uhat => min (Ahat Uhat).card (Bhat Uhat).card) univ_nonempty
  set M : ℕ := min (Ahat Ustar).card (Bhat Ustar).card
  have hM_bound : disjPairs.card ≤ 2 * V.card * 2 ^ d_max * M :=
    Nat.le_of_mul_le_mul_right (by
      calc disjPairs.card * 2 ^ (N - 2 * d_max)
          = ∑ Uhat : Finset Ω, (Ahat Uhat).card * (Bhat Uhat).card := hsum_mul.symm
        _ ≤ ∑ Uhat : Finset Ω, M * ((Ahat Uhat).card + (Bhat Uhat).card) :=
            Finset.sum_le_sum fun Uhat _ => by
              have h1 : #(Ahat Uhat) * #(Bhat Uhat) ≤
                  min #(Ahat Uhat) #(Bhat Uhat) * (#(Ahat Uhat) + #(Bhat Uhat)) := by
                rcases min_cases #(Ahat Uhat) #(Bhat Uhat) with ⟨h, _⟩ | ⟨h, _⟩ <;>
                  rw [h] <;> nlinarith
              exact h1.trans (Nat.mul_le_mul_right _ (hmax Uhat (mem_univ Uhat)))
        _ = M * (2 * V.card * 2 ^ (N - d_max)) := by rw [← Finset.mul_sum, hsum_add]
        _ = (2 * V.card * 2 ^ d_max * M) * 2 ^ (N - 2 * d_max) := by
            rw [show 2 ^ (N - d_max) = 2 ^ d_max * 2 ^ (N - 2 * d_max) by
              rw [← pow_add, show d_max + (N - 2 * d_max) = N - d_max by omega]]
            ring) (by positivity)
  -- Project `Ustar` onto real epochs `Fin L`.
  let U : Finset (Fin L) := Finset.univ.filter fun e => Sum.inl e ∈ Ustar
  have hmin_le : M ≤ min (V.filter fun i => E i ⊆ U).card
      (V.filter fun i => Disjoint (E i) U).card :=
    le_min ((min_le_left _ _).trans (Finset.card_le_card_of_injOn Subtype.val
        (fun ⟨j, hjV⟩ hjA => mem_filter.mpr ⟨hjV, fun e he => mem_filter.mpr ⟨mem_univ e,
          (mem_filter.mp hjA).2 (mem_union_left _ (mem_map.mpr ⟨e, he, rfl⟩))⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)))
      ((min_le_right _ _).trans (Finset.card_le_card_of_injOn Subtype.val
        (fun ⟨j, hjV⟩ hjB => mem_filter.mpr ⟨hjV, disjoint_left.mpr fun e he heU =>
          disjoint_left.mp (mem_filter.mp hjB).2
            (mem_union_left _ (mem_map.mpr ⟨e, he, rfl⟩)) (mem_filter.mp heU).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)))
  exact ⟨U, hAB_disj U, hM_bound.trans (by gcongr)⟩

/-- **Padded-product hypergraph two-coloring lemma** (original): given a nonempty finite vertex
set `V` whose epoch sets `E i ⊆ Fin L` satisfy `1 ≤ #(E i) ≤ d_max` for all `i ∈ V`, there exists a
two-coloring `U : Finset (Fin L)` whose monochromatic classes `A = {i ∈ V | E i ⊆ U}` and
`B = {i ∈ V | Disjoint (E i) U}` are disjoint and satisfy
`⌈#(DisjPairs(V)) / (2 * #V * 2 ^ d_max)⌉ ≤ min #A #B`
(written in exact `ℕ` ceiling division `(a + d - 1) / d`). -/
theorem exists_padded_twoColoring_min_ge {ι : Type*} {L d_max : ℕ}
    (V : Finset ι) (E : ι → Finset (Fin L)) (hV : V.Nonempty)
    (hpos : ∀ i ∈ V, 1 ≤ (E i).card) (hle : ∀ i ∈ V, (E i).card ≤ d_max) :
    ∃ U : Finset (Fin L),
      let A := V.filter fun i => E i ⊆ U
      let B := V.filter fun i => Disjoint (E i) U
      let disjPairs := (V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)
      Disjoint A B ∧
      (disjPairs.card + 2 * V.card * 2 ^ d_max - 1) / (2 * V.card * 2 ^ d_max) ≤
        min A.card B.card := by
  obtain ⟨U, hdisj, hmul⟩ := exists_padded_twoColoring_mul_le V E hpos hle
  have hDpos : 0 < 2 * V.card * 2 ^ d_max :=
    Nat.mul_pos (Nat.mul_pos (by decide) hV.card_pos) (by positivity)
  refine ⟨U, hdisj, ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred hDpos, Nat.add_sub_assoc hDpos]
  exact Nat.add_le_add_right hmul _

/-! ### Section 2: Base-optimal `4 ^ k → 2 ^ k` syntactic read-`k` rectangle cover and `K_L^{(k)}`
optimality -/

/-- **Base-optimal hypergraph two-coloring for bounded-frequency segment families** (original
upgrade of `ReadK.lean`'s `4 ^ k` bound to `2 ^ k`): given `U : Fin q → Finset (Fin m)` with
`#(U a) ≤ m / (4 * k)` and every coordinate in at most `k` segments (`1 ≤ k`,
`64 * k ^ 2 * 2 ^ k ≤ m`), plus an excluded set `W` of size `≤ 4 * k ^ 2`, there exist
`S : Finset (Fin q)` and disjoint `A, B ⊆ Fin m \ W` of size at least `m / (16 * 2 ^ k)` each
such that `S`-segments avoid `B` and `Sᶜ`-segments avoid `A`. -/
theorem exists_balanced_disjoint_sets_of_bounded_freq_two_pow {m k q : ℕ}
    (hk : 1 ≤ k) (hm : 64 * k ^ 2 * 2 ^ k ≤ m)
    (U : Fin q → Finset (Fin m))
    (hU_card : ∀ a, (U a).card ≤ m / (4 * k))
    (hU_freq : ∀ i, #{a : Fin q | i ∈ U a} ≤ k)
    (W : Finset (Fin m)) (hW : W.card ≤ 4 * k ^ 2) :
    ∃ (S : Finset (Fin q)) (A B : Finset (Fin m)),
      Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧
      (∀ a ∈ S, Disjoint (U a) B) ∧
      (∀ a ∉ S, Disjoint (U a) A) ∧
      m / (16 * 2 ^ k) ≤ A.card ∧ m / (16 * 2 ^ k) ≤ B.card := by
  classical
  let occ : Fin m → Finset (Fin q) := fun i => Finset.univ.filter fun a => i ∈ U a
  let Z : Finset (Fin m) := Finset.univ.filter fun i => occ i = ∅
  let V : Finset (Fin m) := Zᶜ
  have h2k_ge : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  by_cases hZ : m ≤ 2 * Z.card
  · -- Case 1: at least `m / 2` coordinates never appear in any segment.
    let Z' : Finset (Fin m) := Z \ W
    have hZ'_card : m - 8 * k ^ 2 ≤ 2 * Z'.card := by
      have : Z.card - W.card ≤ Z'.card := le_card_sdiff W Z
      omega
    obtain ⟨A, hAZ', hAcard⟩ := exists_subset_card_eq (Nat.div_le_self Z'.card 2)
    have hBcard : Z'.card / 2 ≤ (Z' \ A).card := by
      have := card_sdiff_add_card_eq_card hAZ'
      omega
    have hhalf_ge : m / (16 * 2 ^ k) ≤ Z'.card / 2 := by
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      have h1 : 16 * k ^ 2 + 4 ≤ m := by nlinarith
      exact (Nat.div_le_div_left (by omega : 8 ≤ 16 * 2 ^ k) (by omega)).trans (by omega)
    refine ⟨∅, A, Z' \ A, disjoint_sdiff, disjoint_of_subset_left hAZ' sdiff_disjoint,
      disjoint_of_subset_left sdiff_subset sdiff_disjoint, fun _ ha => (notMem_empty _ ha).elim,
      fun a _ => disjoint_right.mpr fun i hiA hia => notMem_empty a
        ((mem_filter.mp (mem_sdiff.mp (hAZ' hiA)).1).2 ▸ mem_filter.mpr ⟨mem_univ a, hia⟩),
      hAcard ▸ hhalf_ge, hhalf_ge.trans hBcard⟩
  · -- Case 2: more than `m / 2` coordinates appear in `1 .. k` segments; apply padded 2-coloring.
    have hV : m < 2 * V.card := by
      have : V.card + Z.card = m := by simp [V, Fintype.card_fin]
      omega
    have hpartners : ∀ i ∈ V, m ≤ 4 * #{j ∈ V | Disjoint (occ i) (occ j)} := fun i _ => by
      let bad : Finset (Fin m) := (occ i).biUnion U
      have hbad_card : 4 * bad.card ≤ m :=
        calc 4 * bad.card ≤ 4 * ∑ a ∈ occ i, (U a).card := by gcongr; exact card_biUnion_le
          _ ≤ 4 * (k * (m / (4 * k))) := by
              gcongr
              exact (Finset.sum_le_card_nsmul _ _ _ fun a _ => hU_card a).trans
                (Nat.mul_le_mul_right _ (hU_freq i))
          _ = 4 * k * (m / (4 * k)) := by ring
          _ ≤ m := Nat.mul_div_le m (4 * k)
      have := le_card_sdiff bad V
      have := card_le_card (show V \ bad ⊆ V.filter fun j => Disjoint (occ i) (occ j) from
        fun j hj => by
          rw [mem_sdiff] at hj
          exact mem_filter.mpr ⟨hj.1, disjoint_left.mpr fun a hai haj =>
            hj.2 (mem_biUnion.mpr ⟨a, hai, (mem_filter.mp haj).2⟩)⟩)
      omega
    let disjPairs : Finset (Fin m × Fin m) := (V ×ˢ V).filter fun p => Disjoint (occ p.1) (occ p.2)
    have hdp_ge : V.card * m ≤ 4 * disjPairs.card := by
      simp only [disjPairs, Finset.card_filter, Finset.sum_product]
      rw [Finset.mul_sum]
      exact (by simp : V.card * m = ∑ _i ∈ V, m).trans_le
        (Finset.sum_le_sum fun i hi => by simpa only [Finset.card_filter] using hpartners i hi)
    obtain ⟨S, hAB₀, hmul⟩ := exists_padded_twoColoring_mul_le V occ
      (fun i hi => Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (by simpa [V, Z] using hi)))
      (fun i _ => hU_freq i)
    set A₀ : Finset (Fin m) := V.filter fun i => occ i ⊆ S
    set B₀ : Finset (Fin m) := V.filter fun i => Disjoint (occ i) S
    have hmin_ge : m ≤ 8 * 2 ^ k * min A₀.card B₀.card :=
      Nat.le_of_mul_le_mul_left (calc V.card * m ≤ 4 * disjPairs.card := hdp_ge
        _ ≤ 4 * (2 * V.card * 2 ^ k * min A₀.card B₀.card) := by gcongr
        _ = V.card * (8 * 2 ^ k * min A₀.card B₀.card) := by ring) (by omega)
    have hsdiff_bound (C : Finset (Fin m)) (hC : m ≤ 8 * 2 ^ k * C.card) :
        m / (16 * 2 ^ k) ≤ (C \ W).card := by
      have : C.card ≤ (C \ W).card + W.card := card_le_card_sdiff_add_card
      have : 16 * 2 ^ k * W.card ≤ m :=
        (Nat.mul_le_mul_left _ hW).trans ((by ring : 16 * 2 ^ k * (4 * k ^ 2) = _).trans_le hm)
      exact Nat.div_le_of_le_mul (by nlinarith)
    refine ⟨S, A₀ \ W, B₀ \ W, hAB₀.mono sdiff_subset sdiff_subset, sdiff_disjoint, sdiff_disjoint,
      fun a haS => disjoint_right.mpr fun i hiB hia =>
        disjoint_left.mp (mem_filter.mp (mem_sdiff.mp hiB).1).2
          (mem_filter.mpr ⟨mem_univ a, hia⟩) haS,
      fun a haS => disjoint_right.mpr fun i hiA hia =>
        haS ((mem_filter.mp (mem_sdiff.mp hiA).1).2 (mem_filter.mpr ⟨mem_univ a, hia⟩)),
      hsdiff_bound A₀ (hmin_ge.trans (Nat.mul_le_mul_left _ (min_le_left _ _))),
      hsdiff_bound B₀ (hmin_ge.trans (Nat.mul_le_mul_left _ (min_le_right _ _)))⟩

namespace NBP

/-- Build a single width-`m / (16 * 2 ^ k)` balanced rectangle from a valid syntactic cut sequence
of an NBP using `exists_balanced_disjoint_sets_of_bounded_freq_two_pow`. -/
private theorem exists_balancedRectangle_of_validCut_two_pow
    {m n k : ℕ} {α : Type*} [DecidableEq α] (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hm : 64 * k ^ 2 * 2 ^ k ≤ m) (edges : List (Edge P))
    (hlen : edges.length < 4 * k ^ 2)
    (hcard : ∀ a : Fin (edges.length + 1),
      (P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)).card ≤
        m / (4 * k))
    (hfreq : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k) :
    ∃ R : BalancedRectangle m α (m / (16 * 2 ^ k)),
      R.toSet ⊆ {x | P.Accepts x} ∧
      ∀ x : Fin m → α,
        (∀ e ∈ edges, e.on x = true) →
        (∀ a : Fin (edges.length + 1),
          ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
            σ.Active x) →
        x ∈ R.toSet := by
  classical
  let segVars : Fin (edges.length + 1) → Finset (Fin m) :=
    fun a => P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)
  let cutVars : Finset (Fin m) :=
    (edges.filterMap fun e => e.label.map Prod.fst).toFinset
  have hcutVars : cutVars.card ≤ 4 * k ^ 2 :=
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (le_of_lt hlen))
  obtain ⟨S, A, B, hAB, hAW, hBW, hS_B, hSc_A, hA, hB⟩ :=
    exists_balanced_disjoint_sets_of_bounded_freq_two_pow hk hm segVars hcard hfreq cutVars hcutVars
  let Seg (a : Fin (edges.length + 1)) :=
    Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)
  have hwalk_indep (a) (C : Finset (Fin m)) (hdisj : Disjoint (segVars a) C)
      (σ : Seg a) (x y : Fin m → α) (hxy : ∀ i ∉ C, x i = y i) : σ.Active x ↔ σ.Active y := by
    rw [σ.active_iff_all_tests x, σ.active_iff_all_tests y, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun p hp => by
      rw [hxy p.1 (disjoint_left.1 hdisj ((mem_reachVars P).2 ⟨σ, List.mem_map.2 ⟨p, hp, rfl⟩⟩))]
  refine ⟨{
    left := A, right := B, disjoint := hAB, card_left := hA, card_right := hB
    predLeft := fun x => (∀ e ∈ edges, e.on x = true) ∧ ∀ a ∈ S, ∃ σ : Seg a, σ.Active x
    predRight := fun x => ∀ a ∉ S, ∃ σ : Seg a, σ.Active x
    indepLeft := fun x y hxy =>
      and_congr (forall₂_congr fun e he => by
        change e.wire.on x = true ↔ e.wire.on y = true
        cases hl : e.wire.label with
        | none => simp [Wire.on, hl]
        | some p =>
          simp [Wire.on, hl, hxy p.1 (disjoint_right.mp hBW
            (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, he, by simp [Edge.label, hl]⟩)))])
        (forall₂_congr fun a ha => exists_congr fun σ => hwalk_indep a B (hS_B a ha) σ x y hxy)
    indepRight := fun x y hxy =>
      forall₂_congr fun a ha => exists_congr fun σ => hwalk_indep a A (hSc_A a ha) σ x y hxy
  }, fun x ⟨⟨hedges, hS⟩, hSc⟩ => (accepts_iff_exists_active_walk P x).mpr
      (exists_active_walk_of_segments P x edges P.sourceNode P.targetNode hedges fun a =>
        if ha : a ∈ S then hS a ha else hSc a ha),
    fun x hedges hsegs => ⟨⟨hedges, fun a _ => hsegs a⟩, fun a _ => hsegs a⟩⟩

/-- **Base-optimal `4 ^ k → 2 ^ k` syntactic read-`k` balanced rectangle cover theorem** (original
upgrade of `NBP.exists_balancedRectangle_cover_of_isReadK` after
[Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993] and
[Okol'nishnikova][Okolnishnikova1993]): the accepting set of any syntactic read-`k`-times `NBP`
on `m ≥ 64 * k ^ 2 * 2 ^ k` inputs is covered by at most `(P.wireCount + 1) ^ (4 * k ^ 2)`
balanced `s`-rectangles with `s = m / (16 * 2 ^ k)`. -/
theorem exists_balancedRectangle_cover_of_isReadK_two_pow
    {m n k : ℕ} {α : Type*} [DecidableEq α] (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 2 ^ k ≤ m) :
    ∃ cover : List (BalancedRectangle m α (m / (16 * 2 ^ k))),
      cover.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2) ∧
      (∀ R ∈ cover, R.toSet ⊆ {x | P.Accepts x}) ∧
      (∀ x, P.Accepts x → ∃ R ∈ cover, x ∈ R.toSet) := by
  classical
  let Code := Fin (4 * k ^ 2) → Option (Edge P)
  let enc : List (Edge P) → Code := fun edges i => edges[i.val]?
  let GoodCut (edges : List (Edge P)) : Prop :=
    edges.length < 4 * k ^ 2 ∧
    (∀ a : Fin (edges.length + 1),
      (P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)).card ≤
        m / (4 * k)) ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k)
  let HasCut (c : Code) : Prop := ∃ edges : List (Edge P), GoodCut edges ∧ enc edges = c
  let goodCodes : Finset Code := Finset.univ.filter HasCut
  let rectEx (c : Code) (hc : HasCut c) :=
    exists_balancedRectangle_of_validCut_two_pow P hk hm hc.choose
      hc.choose_spec.1.1 hc.choose_spec.1.2.1 hc.choose_spec.1.2.2
  let cover : List (BalancedRectangle m α (m / (16 * 2 ^ k))) :=
    goodCodes.attach.toList.map fun c => (rectEx c.val (mem_filter.mp c.property).2).choose
  refine ⟨cover,
    (by simp [cover] : cover.length = goodCodes.card).trans_le ((card_le_univ goodCodes).trans_eq
      (by simp only [Code, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, card_edge])),
    fun R hR => by
      rcases List.mem_map.mp hR with ⟨⟨c, hc⟩, _, rfl⟩
      exact (rectEx c (mem_filter.mp hc).2).choose_spec.1,
    fun x hx => ?_⟩
  obtain ⟨π, hπ⟩ := (accepts_iff_exists_active_walk P x).mp hx
  obtain ⟨edges, hcard, hcross, hwalk, hact⟩ :=
    exists_greedyCut P (m / (4 * k)) π.length π le_rfl
  obtain ⟨hlen, hfreq⟩ := greedyCut_length_and_freq P hk hread edges hcross hwalk
  let c : Code := enc edges
  have hvc : HasCut c := ⟨edges, ⟨hlen, hcard, hfreq⟩, rfl⟩
  have hchoose_eq : hvc.choose = edges := List.ext_getElem? fun i => by
    by_cases hi : i < 4 * k ^ 2
    · exact congrFun hvc.choose_spec.2 ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by have := hvc.choose_spec.1.1; omega),
        List.getElem?_eq_none (by omega)]
  refine ⟨(rectEx c hvc).choose,
    List.mem_map.mpr ⟨⟨c, mem_filter.mpr ⟨mem_univ c, hvc⟩⟩,
      Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
  obtain ⟨hedges, hsegs⟩ := hact x hπ
  refine (rectEx c hvc).choose_spec.2 x (hchoose_eq ▸ hedges) fun a => ?_
  have hcast {l₁ l₂ : List (Edge P)} (hl : l₁ = l₂) (idx : Fin (l₁.length + 1)) :
      (∃ σ : Walk P (segStart P.sourceNode l₂ ⟨idx.val, hl ▸ idx.isLt⟩)
        (segEnd P.targetNode l₂ ⟨idx.val, hl ▸ idx.isLt⟩), σ.Active x) →
      (∃ σ : Walk P (segStart P.sourceNode l₁ idx) (segEnd P.targetNode l₁ idx), σ.Active x) := by
    subst hl
    exact id
  exact hcast hchoose_eq a (hsegs ⟨a.val, hchoose_eq ▸ a.isLt⟩)

end NBP

/-! ### Exact base-`2 ^ k` optimality on the complete `k`-uniform hypergraph `K_L^{(k)}` -/

private theorem two_pow_mul_descFactorial_div_two_le (L : ℕ) :
    ∀ k : ℕ, 2 ^ k * (L / 2).descFactorial k ≤ L.descFactorial k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    calc 2 ^ k * 2 * ((L / 2 - k) * (L / 2).descFactorial k)
        = (2 * (L / 2 - k)) * (2 ^ k * (L / 2).descFactorial k) := by ring
      _ ≤ (L - k) * L.descFactorial k :=
          Nat.mul_le_mul (by omega) (two_pow_mul_descFactorial_div_two_le L k)

private theorem two_pow_mul_descFactorial_div_two_lt {L k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L) :
    2 ^ k * (L / 2).descFactorial k < L.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
      have : 2 * (L / 2) ≤ L := by omega
      have : 2 * (L / 2 - 1) < L - 1 := by omega
      rw [show (2 : ℕ) ^ (1 + 1) = 4 from rfl]
      nlinarith
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have hih := ih (by omega) (by omega)
      calc 2 ^ k * 2 * ((L / 2 - k) * (L / 2).descFactorial k)
          = (2 * (L / 2 - k)) * (2 ^ k * (L / 2).descFactorial k) := by ring
        _ ≤ (L - k) * (2 ^ k * (L / 2).descFactorial k) := by gcongr; omega
        _ < (L - k) * L.descFactorial k := Nat.mul_lt_mul_of_pos_left hih (by omega)

private theorem completeHypergraph_card_filter (L k : ℕ) (U : Finset (Fin L)) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    (V.filter fun e => e ⊆ U).card = U.card.choose k ∧
    (V.filter fun e => Disjoint e U).card = (L - U.card).choose k := by
  dsimp only
  rw [show ((univ : Finset (Fin L)).powersetCard k).filter (fun e => e ⊆ U) = U.powersetCard k
      by ext e; simp [mem_powersetCard, and_comm],
    show ((univ : Finset (Fin L)).powersetCard k).filter (fun e => Disjoint e U) = Uᶜ.powersetCard k
      by ext e; simp [mem_powersetCard, subset_compl_iff_disjoint_right, and_comm],
    card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- **Exact base-`2 ^ k` optimality on the complete `k`-uniform hypergraph `K_L^{(k)}`** (original):
for any `L, k : ℕ` and any coloring `U : Finset (Fin L)`, the monochromatic vertex classes
`A_U = {e ∈ K_L^{(k)} | e ⊆ U}` and `B_U = {e ∈ K_L^{(k)} | Disjoint e U}` satisfy
`min #A_U #B_U ≤ (L / 2).choose k` and `2 ^ k * min #A_U #B_U ≤ L.choose k`. -/
theorem completeHypergraph_min_le_two_pow (L k : ℕ) (U : Finset (Fin L)) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    let A := V.filter fun e => e ⊆ U
    let B := V.filter fun e => Disjoint e U
    min A.card B.card ≤ (L / 2).choose k ∧ 2 ^ k * min A.card B.card ≤ L.choose k := by
  dsimp only
  obtain ⟨hA, hB⟩ := completeHypergraph_card_filter L k U
  rw [hA, hB]
  have hmin : min (U.card.choose k) ((L - U.card).choose k) ≤ (L / 2).choose k := by
    have hUle : U.card ≤ L := by simpa [Fintype.card_fin] using card_le_univ U
    by_cases h : U.card ≤ L / 2
    · exact (min_le_left _ _).trans (Nat.choose_le_choose k h)
    · exact (min_le_right _ _).trans (Nat.choose_le_choose k (by omega))
  have hfac := two_pow_mul_descFactorial_div_two_le L k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hfac
  exact ⟨hmin, (Nat.mul_le_mul_left (2 ^ k) hmin).trans
    (Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.factorial_pos k))⟩

/-- **Strict base-`2 ^ k` barrier on `K_L^{(k)}`** (original): for every `2 ≤ k ≤ L` and every
coloring `U : Finset (Fin L)`, `2 ^ k * min #A_U #B_U < L.choose k`, ruling out any exponential
base strictly smaller than `2` in `k`-uniform hypergraph two-coloring. -/
theorem completeHypergraph_min_lt_two_pow {L k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L)
    (U : Finset (Fin L)) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    let A := V.filter fun e => e ⊆ U
    let B := V.filter fun e => Disjoint e U
    2 ^ k * min A.card B.card < L.choose k := by
  dsimp only
  have hfac := two_pow_mul_descFactorial_div_two_lt hk hkL
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hfac
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ k) (completeHypergraph_min_le_two_pow L k U).1)
    (Nat.lt_of_mul_lt_mul_left (a := k.factorial) (by nlinarith))

/-- Every coordinate `a : Fin L` lies in exactly `(L - 1).choose (k - 1)` edges of `K_L^{(k)}`,
which is at most `L.choose k / (4 * k)` whenever `1 ≤ k` and `4 * k ^ 2 ≤ L` — certifying that
`K_L^{(k)}` satisfies the segment-size hypothesis of
`exists_balanced_disjoint_sets_of_bounded_freq_two_pow`. -/
theorem completeHypergraph_deg_le {L k : ℕ} (hk : 1 ≤ k) (hL : 4 * k ^ 2 ≤ L) (a : Fin L) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    #{e ∈ V | a ∈ e} ≤ L.choose k / (4 * k) := by
  classical
  dsimp only
  have hbij : #{e ∈ (Finset.univ : Finset (Fin L)).powersetCard k | a ∈ e} =
      (((Finset.univ : Finset (Fin L)).erase a).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun e _ => e.erase a) (fun e he => ?_)
      (fun e₁ he₁ e₂ he₂ hEq => by
        rw [← insert_erase (mem_filter.mp he₁).2, ← insert_erase (mem_filter.mp he₂).2, hEq])
      (fun s hs => ?_)
    · obtain ⟨heV, hae⟩ := mem_filter.mp he
      rw [mem_powersetCard] at heV ⊢
      exact ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩,
        by rw [card_erase_of_mem hae, heV.2]⟩
    · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      have hna : a ∉ s := fun ha => (mem_erase.mp (hsub ha)).1 rfl
      refine ⟨insert a s, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        mem_insert_self a s⟩, erase_insert hna⟩
      rw [card_insert_of_notMem hna, hcard, Nat.sub_add_cancel hk]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hident : L * (L - 1).choose (k - 1) = k * L.choose k := by
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [mul_comm] using Nat.add_one_mul_choose_eq L' k'
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have := Nat.le_of_mul_le_mul_left (by
      calc L * (4 * k * (L - 1).choose (k - 1)) = 4 * k ^ 2 * L.choose k := by
            linear_combination 4 * k * hident
        _ ≤ L * L.choose k := by gcongr) hL_pos
    nlinarith)

/-! ### Section 3: Two-tier (`256 ^ k → 4 ^ k → 2 ^ k`) general `RunsInTime` decompositions -/

namespace BranchingProgram

variable {m : ℕ} {α : Type*}

/-- Step-count telescoping bound on `queriesAt`: querying during `len` steps adds at most
`evalTime v - evalTime (iterStep len v)` distinct coordinates. -/
private theorem card_queriesAt_add_evalTime_le (P : BranchingProgram (Fin m) α) (x : Fin m → α) :
    ∀ (len : ℕ) (v : Fin P.size),
      (P.queriesAt v len x).card + P.nodes.evalTime x (P.iterStep x len v) ≤
        P.nodes.evalTime x v
  | 0, _ => by simp [queriesAt]
  | len + 1, v => by
    unfold queriesAt
    cases h : P.stepOf v with
    | sink b =>
      have hfix : ∀ t : ℕ, P.iterStep x t v = v := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [iterStep_succ]; simp [oneStep, h, ih]
      rw [hfix (len + 1), card_empty, zero_add]
    | branch i next =>
      dsimp only
      rw [iterStep_succ, show P.oneStep x v = next (x i) by simp [oneStep, h],
        Nodes.evalTime_eq_of_stepOf_branch P.nodes x h]
      have := card_queriesAt_add_evalTime_le P x len (next (x i))
      have := card_insert_le i (P.queriesAt (next (x i)) len x)
      omega

/-- Total epoch query-set sizes across `L` epochs of length `stepLen` are bounded by
`P.evalTime x`. -/
private theorem sum_card_queriesAt_epochs_le (P : BranchingProgram (Fin m) α) (L stepLen : ℕ)
    (x : Fin m → α) :
    ∑ j : Fin L, (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).card ≤
      P.evalTime x := by
  have hpref (r : ℕ) :
      (∑ j : Fin r, (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).card) +
        P.nodes.evalTime x (P.iterStep x (r * stepLen) P.start) ≤ P.evalTime x := by
    induction r with
    | zero => simp [evalTime]
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, Nat.succ_mul, iterStep_add, add_assoc]
      exact (Nat.add_le_add_left
        (card_queriesAt_add_evalTime_le P x stepLen (P.iterStep x (r * stepLen) P.start)) _).trans
        ih
  exact (Nat.le_add_right _ _).trans (hpref L)

/-- Shared epoch-trace binomial-pair extraction: given per-input `2`-colorings and disjoint
untouched feet of size `≥ s'` across `L` epochs (`T ≤ L * stepLen`, `2 * s' ≤ m`), double-counting
over all `C(m, s') * C(m - s', s')` disjoint `(s', s')`-subset pairs produces a canonical
`BalancedRectangle m α s'` without `s → s / 2` halving. -/
private theorem exists_balancedRectangle_of_epochFeet [Finite α] {T L stepLen s' : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T) (hLstep : T ≤ L * stepLen)
    (h2s' : 2 * s' ≤ m) (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true)
    (hfoot : ∀ x : Fin m → α,
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x) B) ∧
        (∀ j : Fin L, j ∉ U →
          Disjoint (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x) A)) :
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *
        (P.size ^ (L + 1) * 2 ^ L) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let traceOf : (Fin m → α) → (Fin (L + 1) → Fin P.size) :=
    fun x j => P.iterStep x (j.val * stepLen) P.start
  choose Uof Aof Bof hABof hAof hBof hUBof hVAof using hfoot
  have hne : (univ : Finset ((Fin (L + 1) → Fin P.size) × Finset (Fin L))).Nonempty :=
    ⟨(fun _ => P.start, ∅), mem_univ _⟩
  obtain ⟨⟨c, U⟩, _, hmax_cU⟩ := Finset.exists_max_image univ
    (fun z => (W.filter fun x => (traceOf x, Uof x) = z).card) hne
  set W' : Finset (Fin m → α) := W.filter fun x => (traceOf x, Uof x) = (c, U)
  have hW_cU : W.card ≤ W'.card * (P.size ^ (L + 1) * 2 ^ L) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := fun x => (traceOf x, Uof x))
      fun _ _ => mem_univ _]
    exact (Finset.sum_le_sum fun z _ => hmax_cU z (mem_univ z)).trans_eq (by
      simp [W', Fintype.card_finset, mul_comm])
  -- Enumerate all disjoint `(s', s')`-subset pairs `(I₀, I₁)` in `Fin m`.
  let pairFinset : Finset (Σ _ : Finset (Fin m), Finset (Fin m)) :=
    ((univ : Finset (Fin m)).powersetCard s').sigma fun I₀ => I₀ᶜ.powersetCard s'
  have hpair_card : pairFinset.card = m.choose s' * (m - s').choose s' := by
    rw [card_sigma, sum_congr rfl fun I₀ hI₀ => show (I₀ᶜ.powersetCard s').card = _ by
      rw [card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.mp hI₀).2]]
    simp
  have hpair_ne : pairFinset.Nonempty := Finset.card_pos.mp
    (hpair_card ▸ Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  obtain ⟨⟨I₀, I₁⟩, hp_mem, hmax⟩ := Finset.exists_max_image pairFinset
    (fun p => (W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x).card) hpair_ne
  obtain ⟨hI₀m, hI₁m⟩ := mem_sigma.mp hp_mem
  have hI₀ : I₀.card = s' := (mem_powersetCard.mp hI₀m).2
  have hI₁ : I₁.card = s' := (mem_powersetCard.mp hI₁m).2
  have hdisj01 : Disjoint I₀ I₁ := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI₁m).1
  have hW'_le :
      W'.card ≤ (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card *
        (m.choose s' * (m - s').choose s') :=
    calc W'.card
        ≤ (pairFinset.biUnion fun p => W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x).card :=
          card_le_card fun x hx => by
            obtain ⟨J₀, hJ₀A, hJ₀⟩ := exists_subset_card_eq (hAof x)
            obtain ⟨J₁, hJ₁B, hJ₁⟩ := exists_subset_card_eq (hBof x)
            exact mem_biUnion.mpr ⟨⟨J₀, J₁⟩,
              mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hJ₀⟩,
                mem_powersetCard.mpr
                  ⟨subset_compl_iff_disjoint_left.mpr ((hABof x).mono hJ₀A hJ₁B), hJ₁⟩⟩,
              mem_filter.mpr ⟨hx, hJ₀A, hJ₁B⟩⟩
      _ ≤ ∑ p ∈ pairFinset, (W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x).card := card_biUnion_le
      _ ≤ ∑ _p ∈ pairFinset, (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card :=
          Finset.sum_le_sum fun p hp => hmax p hp
      _ = (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card *
            (m.choose s' * (m - s').choose s') := by
          rw [Finset.sum_const, smul_eq_mul, hpair_card, mul_comm]
  let R : BalancedRectangle m α s' :=
    P.epochRect L stepLen c U I₀ I₁ hdisj01 hI₀.ge hI₁.ge
  have hsubR : (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card ≤ R.toSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine card_le_card fun x hx => Set.mem_toFinset.mpr ?_
    obtain ⟨hxW', hI₀x, hI₁x⟩ := mem_filter.mp hx
    obtain ⟨hxW, hpair_eq⟩ := mem_filter.mp hxW'
    obtain ⟨htrace, hUeq⟩ := Prod.mk.inj hpair_eq
    have hstep_epoch (j : Fin L) : P.iterStep x stepLen (c j.castSucc) = c j.succ := by
      rw [← htrace]
      simp only [traceOf, Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, iterStep_add]
    exact ⟨⟨by rw [← htrace]; simp [traceOf],
        fun j hj => ⟨hstep_epoch j, htrace ▸ (hUBof x j (hUeq.symm ▸ hj)).mono_right hI₁x⟩⟩,
      ⟨fun j hj => ⟨hstep_epoch j, htrace ▸ (hVAof x j (hUeq.symm ▸ hj)).mono_right hI₀x⟩,
        by rw [← htrace]
           simp only [traceOf, Fin.val_last]
           rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x _ P.start ((hrun x).trans hLstep)]
           exact congrArg Step.sink (hW x hxW)⟩⟩
  refine ⟨R, P.epochRect_subset_eval_true L stepLen c U I₀ I₁ hdisj01 hI₀.ge hI₁.ge,
    hW_cU.trans (by gcongr; exact hW'_le.trans (by gcongr))⟩

/-- Shared double-counting identity for vertex incidences and collision-pair upper bound over
`L` epochs of size `≤ stepLen`. -/
private theorem epochSets_incidence_and_coll {L stepLen : ℕ}
    (Q : Fin L → Finset (Fin m)) (hstep : ∀ j : Fin L, (Q j).card ≤ stepLen)
    (Light : Finset (Fin m)) :
    let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
    (∑ i : Fin m, (E i).card = ∑ j : Fin L, (Q j).card) ∧
    ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.1) (E p.2)).card ≤ L * stepLen ^ 2 := by
  classical
  dsimp only
  let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
  refine ⟨?_, ?_⟩
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  · have hsub :
        (Light ×ˢ Light).filter (fun p => ¬ Disjoint (E p.1) (E p.2)) ⊆
          univ.biUnion fun j : Fin L => Q j ×ˢ Q j := fun p hp => by
      obtain ⟨j, hj1, hj2⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨j, mem_univ j,
        mem_product.mpr ⟨(mem_filter.mp hj1).2, (mem_filter.mp hj2).2⟩⟩
    calc ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.1) (E p.2)).card
        ≤ (univ.biUnion fun j : Fin L => Q j ×ˢ Q j).card := card_le_card hsub
      _ ≤ ∑ j : Fin L, (Q j).card ^ 2 := by
          simpa only [card_product, sq] using card_biUnion_le (s := univ) (t := fun j => Q j ×ˢ Q j)
      _ ≤ ∑ _j : Fin L, stepLen ^ 2 := Finset.sum_le_sum fun j _ => by gcongr; exact hstep j
      _ = L * stepLen ^ 2 := by simp

/-- Shared ceiling-division bounds for partitioning `T` steps into `L > 0` epochs of length
`(T + L - 1) / L`. -/
private theorem ceilDiv_epoch_bounds {T L : ℕ} (hLpos : 0 < L) :
    T ≤ L * ((T + L - 1) / L) ∧ (T + L - 1) / L ≤ T / L + 1 :=
  ⟨by have := Nat.div_add_mod (T + L - 1) L; have := Nat.mod_lt (T + L - 1) hLpos; omega,
   (Nat.div_le_div_right (by omega : T + L - 1 ≤ T + L)).trans_eq (Nat.add_div_right T hLpos)⟩

/-- Shared unqueried-coordinate splitting: when at least `2 * s'` coordinates are never queried
in any epoch `Q j`, taking `U = ∅` yields disjoint untouched feet `A, B` of size `≥ s'`. -/
private theorem exists_coloring_of_unqueried_ge {L s' : ℕ} (Q : Fin L → Finset (Fin m))
    (h2s' : 2 * s' ≤ (univ.filter fun i : Fin m => (univ.filter fun j => i ∈ Q j) = ∅).card) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
      Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
      (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  let Z : Finset (Fin m) := univ.filter fun i => (univ.filter fun j => i ∈ Q j) = ∅
  obtain ⟨A, hAZ, hAcard⟩ := exists_subset_card_eq (le_trans (by omega : s' ≤ 2 * s') h2s')
  obtain ⟨B, hBZ, hBcard⟩ := exists_subset_card_eq
    (by rw [card_sdiff_of_subset hAZ, hAcard]; omega : s' ≤ (Z \ A).card)
  have hZ_no (C : Finset (Fin m)) (hCZ : C ⊆ Z) (j : Fin L) : Disjoint (Q j) C :=
    disjoint_right.mpr fun i hiC hij =>
      notMem_empty j ((mem_filter.mp (hCZ hiC)).2 ▸ mem_filter.mpr ⟨mem_univ j, hij⟩)
  exact ⟨∅, A, B, disjoint_sdiff_self_right.mono_right hBZ, hAcard.ge, hBcard.ge,
    fun j _ => hZ_no B (hBZ.trans sdiff_subset) j, fun j _ => hZ_no A hAZ j⟩

/-- Shared light/unqueried/heavy partition bound for `E : Fin m → Finset (Fin L)` at
threshold `d`. -/
private theorem card_univ_le_light_add_unqueried_add_heavy {L d : ℕ}
    (E : Fin m → Finset (Fin L)) :
    m ≤ (univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d).card +
      (univ.filter fun i => E i = ∅).card + (univ.filter fun i => d < (E i).card).card := by
  classical
  set Light := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d
  set Z := univ.filter fun i => E i = ∅
  set H := univ.filter fun i => d < (E i).card
  have hcov : (univ : Finset (Fin m)) ⊆ Light ∪ (Z ∪ H) := fun i _ => by
    simp only [Light, Z, H, mem_union, mem_filter, mem_univ, true_and]
    by_cases h0 : E i = ∅
    · exact Or.inr (Or.inl h0)
    · have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
      omega
  calc m = (univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
    _ ≤ (Light ∪ (Z ∪ H)).card := card_le_card hcov
    _ ≤ Light.card + (Z ∪ H).card := card_union_le _ _
    _ ≤ Light.card + (Z.card + H.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ = Light.card + Z.card + H.card := (Nat.add_assoc ..).symm

/-- Shared `Q`/`E`/`Z` epoch coloring helper: given `Q : Fin L → Finset (Fin m)` with
`∑ j, #(Q j) ≤ k * m`, `∀ j, #(Q j) ≤ stepLen`, `0 < c`, and `2 * c * s' ≤ m`, derives a
two-coloring `U : Finset (Fin L)` with disjoint untouched feet `A, B` of size `≥ s'` from a
light-vertex moment implication. -/
private theorem exists_coloring_of_epochLight {L stepLen k s' c d : ℕ}
    (Q : Fin L → Finset (Fin m)) (hsumQ : ∑ j : Fin L, (Q j).card ≤ k * m)
    (hstepQ : ∀ j : Fin L, (Q j).card ≤ stepLen) (hc_pos : 0 < c) (hcs' : 2 * c * s' ≤ m)
    (hlight : ∀ (E : Fin m → Finset (Fin L)),
      let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
      let H : Finset (Fin m) := univ.filter fun i => d < (E i).card
      let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d
      c * Z.card < m →
      (d + 1) * H.card ≤ k * m →
      ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card ≤ L * stepLen ^ 2 →
      ∀ (U : Finset (Fin L)),
        let AU := Light.filter fun i => E i ⊆ U
        let BU := Light.filter fun i => Disjoint (E i) U
        ((Light ×ˢ Light).filter fun p => Disjoint (E p.fst) (E p.snd)).card ≤
          2 * Light.card * 2 ^ d * min AU.card BU.card →
        s' ≤ min AU.card BU.card) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
      Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
      (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
  let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  by_cases hZ : m ≤ c * Z.card
  · exact exists_coloring_of_unqueried_ge Q (Nat.le_of_mul_le_mul_left (by nlinarith) hc_pos)
  · let H : Finset (Fin m) := univ.filter fun i => d < (E i).card
    let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d
    obtain ⟨hsumE, hColl_le⟩ := epochSets_incidence_and_coll Q hstepQ Light
    have hHcard : (d + 1) * H.card ≤ k * m := by
      calc (d + 1) * H.card = ∑ _i ∈ H, (d + 1) := by simp [mul_comm]
        _ ≤ ∑ i ∈ H, (E i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).right
        _ ≤ ∑ i : Fin m, (E i).card := Finset.sum_le_sum_of_subset (subset_univ H)
        _ ≤ k * m := hsumE ▸ hsumQ
    obtain ⟨U, hAB, hmul⟩ := exists_padded_twoColoring_mul_le Light E
      (fun i hi => (mem_filter.mp hi).right.left) (fun i hi => (mem_filter.mp hi).right.right)
    have hs'_min := hlight E (Nat.lt_of_not_ge hZ) hHcard hColl_le U hmul
    exact ⟨U, Light.filter fun i => E i ⊆ U, Light.filter fun i => Disjoint (E i) U,
      hAB, hs'_min.trans (min_le_left _ _), hs'_min.trans (min_le_right _ _),
      fun j hj => disjoint_right.mpr fun i hiB hij =>
        disjoint_left.mp (mem_filter.mp hiB).right (mem_filter.mpr ⟨mem_univ j, hij⟩) hj,
      fun j hj => disjoint_right.mpr fun i hiA hij =>
        hj ((mem_filter.mp hiA).right (mem_filter.mpr ⟨mem_univ j, hij⟩))⟩

/-- Quadratic-epoch (`4 ^ k`) epoch-schedule coloring: for `1 ≤ k`, `64 * k ≤ m`, and
`T ≤ k * m`, setting `L = 32 * k ^ 2`, `stepLen = (T + L - 1) / L`, and `s' = m / (10 * 4 ^ k)`,
every `L`-epoch family `Q` of total size `≤ T` and per-epoch size `≤ stepLen` admits a
two-coloring `U` with disjoint untouched coordinate feet `A, B` of size `≥ s'`. -/
theorem exists_epoch_coloring_four_pow {T k : ℕ} (hk : 1 ≤ k) (hm : 64 * k ≤ m)
    (hT : T ≤ k * m) :
    let L := 32 * k ^ 2
    let stepLen := (T + L - 1) / L
    let s' := m / (10 * 4 ^ k)
    T ≤ L * stepLen ∧
    ∀ Q : Fin L → Finset (Fin m),
      (∑ j : Fin L, (Q j).card ≤ T) → (∀ j : Fin L, (Q j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  dsimp only
  set L : ℕ := 32 * k ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  set s' : ℕ := m / (10 * 4 ^ k)
  have h4k_ge : 4 ≤ 4 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
  obtain ⟨hLstep, hstep1⟩ := ceilDiv_epoch_bounds (T := T) (L := L) (by positivity)
  change T ≤ L * stepLen at hLstep
  change stepLen ≤ T / L + 1 at hstep1
  have hstep_le : 64 * k * stepLen ≤ 3 * m := by
    have h32 : 32 * k * (T / L) ≤ m :=
      Nat.le_of_mul_le_mul_left
        ((by simp only [L]; ring : k * (32 * k * (T / L)) = L * (T / L)) ▸
          (Nat.mul_div_le T L).trans hT) (by omega)
    nlinarith
  have hpair : 128 * (L * stepLen ^ 2) ≤ 9 * m ^ 2 := by
    have := Nat.pow_le_pow_left hstep_le 2
    have : (64 * k * stepLen) ^ 2 = 128 * (L * stepLen ^ 2) := by simp only [L]; ring
    nlinarith
  have hcs' : 2 * 16 * s' ≤ m := by
    have : (10 * 4 ^ k) * s' ≤ m := Nat.mul_div_le m (10 * 4 ^ k)
    nlinarith
  refine ⟨hLstep, fun Q hsumQ hstepQ =>
    exists_coloring_of_epochLight (c := 16) (d := 2 * k) Q (hsumQ.trans hT) hstepQ
      (by omega) hcs' fun E hZ hHmarkov hColl_le U hmul => ?_⟩
  set Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  set H : Finset (Fin m) := univ.filter fun i => 2 * k < (E i).card
  set Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ 2 * k
  have hHcard : 2 * H.card ≤ m := Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < k)
  have hLight_card : 7 * m ≤ 16 * Light.card := by
    have : m ≤ Light.card + Z.card + H.card :=
      card_univ_le_light_add_unqueried_add_heavy (d := 2 * k) E
    omega
  have hDisj_ge : Light.card * Light.card ≤ 2 *
      ((Light ×ˢ Light).filter fun p => Disjoint (E p.fst) (E p.snd)).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Light ×ˢ Light)
      (p := fun p => Disjoint (E p.fst) (E p.snd))
    rw [card_product] at hpart
    nlinarith
  rw [show 2 ^ (2 * k) = 4 ^ k from pow_mul 2 2 k] at hmul
  have hmin_ge : Light.card ≤ 4 * 4 ^ k *
      min (Light.filter fun i => E i ⊆ U).card (Light.filter fun i => Disjoint (E i) U).card :=
    Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < Light.card)
  exact Nat.div_le_of_le_mul (by nlinarith)

/-- Quartic-epoch (`2 ^ k`) epoch-schedule coloring: for `1 ≤ k`, `8 * k * (k + 3) ^ 2 ≤ m`, and
`T ≤ k * m`, setting `L = 8 * k ^ 2 * (k + 3) ^ 2`, `stepLen = (T + L - 1) / L`, and
`s' = m / (5 * (k + 3) * 2 ^ k)`, every `L`-epoch family `Q` of total size `≤ T` and per-epoch
size `≤ stepLen` admits a two-coloring `U` with disjoint untouched coordinate feet `A, B` of size
`≥ s'`. -/
theorem exists_epoch_coloring_two_pow {T k : ℕ} (hk : 1 ≤ k)
    (hm : 8 * k * (k + 3) ^ 2 ≤ m) (hT : T ≤ k * m) :
    let L := 8 * k ^ 2 * (k + 3) ^ 2
    let stepLen := (T + L - 1) / L
    let s' := m / (5 * (k + 3) * 2 ^ k)
    T ≤ L * stepLen ∧
    ∀ Q : Fin L → Finset (Fin m),
      (∑ j : Fin L, (Q j).card ≤ T) → (∀ j : Fin L, (Q j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  dsimp only
  set L : ℕ := 8 * k ^ 2 * (k + 3) ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  set s' : ℕ := m / (5 * (k + 3) * 2 ^ k)
  have h2k_ge : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  obtain ⟨hLstep, hstep1⟩ := ceilDiv_epoch_bounds (T := T) (L := L) (by positivity)
  change T ≤ L * stepLen at hLstep
  change stepLen ≤ T / L + 1 at hstep1
  have hstep_le : 4 * k * (k + 3) ^ 2 * stepLen ≤ m := by
    have h8 : 8 * k * (k + 3) ^ 2 * (T / L) ≤ m :=
      Nat.le_of_mul_le_mul_left
        ((by simp only [L]; ring : k * (8 * k * (k + 3) ^ 2 * (T / L)) = L * (T / L)) ▸
          (Nat.mul_div_le T L).trans hT) (by omega)
    have := Nat.mul_le_mul_left (8 * k * (k + 3) ^ 2) hstep1
    nlinarith
  have hpair : 2 * (k + 3) ^ 2 * (L * stepLen ^ 2) ≤ m ^ 2 :=
    (by simp only [L]; ring : 2 * (k + 3) ^ 2 * (L * stepLen ^ 2) =
      (4 * k * (k + 3) ^ 2 * stepLen) ^ 2) ▸ Nat.pow_le_pow_left hstep_le 2
  have hcs' : 2 * (k + 3) * s' ≤ m := by
    have : 5 * (k + 3) * 2 ^ k * s' ≤ m := Nat.mul_div_le m (5 * (k + 3) * 2 ^ k)
    nlinarith
  refine ⟨hLstep, fun Q hsumQ hstepQ =>
    exists_coloring_of_epochLight (c := k + 3) (d := k + 2) Q (hsumQ.trans hT) hstepQ
      (by omega) hcs' fun E hZ hHcard hColl_le U hmul => ?_⟩
  set Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  set H : Finset (Fin m) := univ.filter fun i => k + 2 < (E i).card
  set Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ k + 2
  have hLight_card : 2 * m ≤ (k + 3) * Light.card := by
    have : m ≤ Light.card + Z.card + H.card :=
      card_univ_le_light_add_unqueried_add_heavy (d := k + 2) E
    nlinarith
  have hLight_pos : 0 < Light.card := by
    have : 0 < m := lt_of_lt_of_le (by positivity) hm
    nlinarith
  have hDisj_ge : 7 * (Light.card * Light.card) ≤ 8 *
      ((Light ×ˢ Light).filter fun p => Disjoint (E p.fst) (E p.snd)).card := by
    set Coll := (Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)
    have hpart := Finset.card_filter_add_card_filter_not (s := Light ×ˢ Light)
      (p := fun p => Disjoint (E p.fst) (E p.snd))
    rw [card_product] at hpart
    change _ + Coll.card = _ at hpart
    have hC : 8 * Coll.card ≤ Light.card * Light.card :=
      Nat.le_of_mul_le_mul_left (calc (k + 3) ^ 2 * (8 * Coll.card)
          = 4 * (2 * (k + 3) ^ 2 * Coll.card) := by ring
        _ ≤ 4 * (2 * (k + 3) ^ 2 * (L * stepLen ^ 2)) := by gcongr
        _ ≤ 4 * m ^ 2 := by gcongr
        _ ≤ (k + 3) ^ 2 * (Light.card * Light.card) := by nlinarith) (by positivity)
    omega
  rw [show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring] at hmul
  have hmin_ge : 7 * Light.card ≤ 64 * 2 ^ k *
      min (Light.filter fun i => E i ⊆ U).card (Light.filter fun i => Disjoint (E i) U).card :=
    Nat.le_of_mul_le_mul_left (by nlinarith) hLight_pos
  exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left (by
    have := Nat.mul_le_mul_left (k + 3) hmin_ge
    nlinarith) (by omega : 0 < 14))

/-- **Quadratic-epoch (`256 ^ k → 4 ^ k`) general `RunsInTime` balanced-rectangle decomposition**
(original upgrade of `BranchingProgram.exists_balancedRectangle_of_runsInTime` after
[Beame, Saks, Sun and Vee][BeameSaksSunVee2003]): for any general non-oblivious deterministic
branching program `P : BranchingProgram (Fin m) α` running in time `T ≤ k * m` (`1 ≤ k`,
`64 * k ≤ m`) and any set `W` of accepting inputs, setting `L = 32 * k ^ 2` and
`s' = m / (10 * 4 ^ k)` produces `R : BalancedRectangle m α s'` inside `{x | P.eval x = true}` with
`W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *`
`(P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem exists_balancedRectangle_of_runsInTime_four_pow [Finite α] {T k : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T)
    (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 64 * k ≤ m)
    (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true) :
    let s' := m / (10 * 4 ^ k)
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *
        (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  obtain ⟨hLstep, hcolor⟩ := exists_epoch_coloring_four_pow (m := m) hk hm hT
  have h2s' : 2 * (m / (10 * 4 ^ k)) ≤ m := by
    have : 4 ≤ 4 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
    have : (10 * 4 ^ k) * (m / (10 * 4 ^ k)) ≤ m := Nat.mul_div_le m (10 * 4 ^ k)
    nlinarith
  refine P.exists_balancedRectangle_of_epochFeet hrun hLstep h2s' W hW fun x => ?_
  exact hcolor (fun j => P.queriesAt (P.iterStep x (j.val * ((T + 32 * k ^ 2 - 1) / (32 * k ^ 2)))
    P.start) ((T + 32 * k ^ 2 - 1) / (32 * k ^ 2)) x)
    ((P.sum_card_queriesAt_epochs_le _ _ x).trans (hrun x))
    (fun j => P.card_queriesAt_le _ _ x)

/-- **Quartic-epoch base-optimal (`256 ^ k → 2 ^ k`) general `RunsInTime` balanced-rectangle
decomposition** (original): for any general non-oblivious deterministic branching program
`P : BranchingProgram (Fin m) α` running in time `T ≤ k * m` (`1 ≤ k`,
`8 * k * (k + 3) ^ 2 ≤ m`) and any set `W` of accepting inputs, setting
`L = 8 * k ^ 2 * (k + 3) ^ 2` and `s' = m / (5 * (k + 3) * 2 ^ k)` produces
`R : BalancedRectangle m α s'` inside `{x | P.eval x = true}` with
`W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L)`. -/
theorem exists_balancedRectangle_of_runsInTime_two_pow [Finite α] {T k : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T)
    (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 8 * k * (k + 3) ^ 2 ≤ m)
    (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true) :
    let L := 8 * k ^ 2 * (k + 3) ^ 2
    let s' := m / (5 * (k + 3) * 2 ^ k)
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *
        (P.size ^ (L + 1) * 2 ^ L) := by
  classical
  dsimp only
  obtain ⟨hLstep, hcolor⟩ := exists_epoch_coloring_two_pow (m := m) hk hm hT
  have h2s' : 2 * (m / (5 * (k + 3) * 2 ^ k)) ≤ m := by
    have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    exact (Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ 5 * (k + 3) * 2 ^ k)).trans
      (Nat.mul_div_le m (5 * (k + 3) * 2 ^ k))
  refine P.exists_balancedRectangle_of_epochFeet hrun hLstep h2s' W hW fun x => ?_
  exact hcolor (fun j => P.queriesAt (P.iterStep x
    (j.val * ((T + 8 * k ^ 2 * (k + 3) ^ 2 - 1) / (8 * k ^ 2 * (k + 3) ^ 2))) P.start)
    ((T + 8 * k ^ 2 * (k + 3) ^ 2 - 1) / (8 * k ^ 2 * (k + 3) ^ 2)) x)
    ((P.sum_card_queriesAt_epochs_le _ _ x).trans (hrun x))
    (fun j => P.card_queriesAt_le _ _ x)

end BranchingProgram

/-! ### Section 4: Sharpened Cauchy quadratic-form time–space lower bounds -/

/-- **Quadratic-epoch (`256 ^ k → 4 ^ k`) Cauchy quadratic-form time–space lower bound** (original
upgrade of `cauchyQuadForm_timeSpace_lower_bound`): for any prime `p` with `2 * m ≤ p`,
`64 * k ≤ m`, `10 * 4 ^ k ≤ m`, and `s' = m / (10 * 4 ^ k) ≥ 1`, every unrestricted deterministic
`p`-way branching program computing `quadFormZMod (cauchyMatrix p m)` in time `T ≤ k * m` satisfies
`p ^ (s' - 1) ≤`
`8 * (m.choose s' * (m - s').choose s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem cauchyQuadForm_timeSpace_lower_bound_four_pow {p m T k : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hm_k : 64 * k ≤ m) (hm_s : 10 * 4 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    let s' := m / (10 * 4 ^ k)
    p ^ (s' - 1) ≤
      8 * (m.choose s' * (m - s').choose s') *
        (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  have hm8 : 8 ≤ m := by
    have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    omega
  by_cases hk0 : k = 0
  · subst hk0
    exact absurd (fun x => (hrun x).trans (by omega : T ≤ 0))
      (cauchyQuadForm_not_runsInTime_zero (by omega) P hP)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hs'_pos : 1 ≤ m / (10 * 4 ^ k) :=
    Nat.div_pos hm_s (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  obtain ⟨R, hRsub, hRcard⟩ :=
    P.exists_balancedRectangle_of_runsInTime_four_pow hrun hT hk hm_k
      (univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true)
      (fun x hx => (hP x).trans (mem_filter.mp hx).2)
  have hbd := cauchyQuadForm_pow_le_of_balancedRectangle (a := 1) hmp hm8 hs'_pos R
    (fun x hx => (hP x).symm.trans (hRsub hx))
    (by simpa only [one_mul, mul_assoc] using hRcard)
  simpa only [mul_one, mul_assoc] using hbd

/-- **Per-`k` base-optimal (`256 ^ k → 2 ^ k`) space lower bound for explicit Cauchy quadratic
forms** (original): under the `k`-independent alphabet bound `4 * m ^ 4 ≤ p`,
`8 * k * (k + 3) ^ 2 ≤ m`, and `10 * (k + 3) * 2 ^ k ≤ m`, every unrestricted `p`-way branching
program computing `quadFormZMod (cauchyMatrix p m)` in time `T ≤ k * m` and size `P.size ≤ 2 ^ S`
satisfies
`m / (5 * (k + 3) * 2 ^ k) ≤ (8 * k ^ 2 * (k + 3) ^ 2 + 1) * S + 8 * k ^ 2 * (k + 3) ^ 2 + 3`. -/
theorem cauchyQuadForm_timeSpace_space_lower_bound_two_pow {p m T k S : ℕ} [Fact p.Prime]
    (hmp : 4 * m ^ 4 ≤ p)
    (hm_k : 8 * k * (k + 3) ^ 2 ≤ m) (hm_s : 10 * (k + 3) * 2 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    let L := 8 * k ^ 2 * (k + 3) ^ 2
    m / (5 * (k + 3) * 2 ^ k) ≤ (L + 1) * S + L + 3 := by
  classical
  dsimp only
  have hm8 : 8 ≤ m := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    nlinarith
  by_cases hk0 : k = 0
  · subst hk0
    exact absurd (fun x => (hrun x).trans (by omega : T ≤ 0))
      (cauchyQuadForm_not_runsInTime_zero (by omega) P hP)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set L : ℕ := 8 * k ^ 2 * (k + 3) ^ 2
  set s' : ℕ := m / (5 * (k + 3) * 2 ^ k)
  have h2k_ge : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  have hs'_ge2 : 2 ≤ s' :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have h2s' : 2 * s' ≤ m :=
    (Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ 5 * (k + 3) * 2 ^ k)).trans
      (Nat.mul_div_le m (5 * (k + 3) * 2 ^ k))
  have hmp2 : 2 * m ≤ p := by
    have : m ≤ m ^ 4 := le_self_pow₀ (by omega) (by omega : 4 ≠ 0)
    omega
  obtain ⟨R, hRsub, hRcard⟩ :=
    P.exists_balancedRectangle_of_runsInTime_two_pow hrun hT hk hm_k
      (univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true)
      (fun x hx => (hP x).trans (mem_filter.mp hx).2)
  have hmain : p ^ (s' - 1) ≤
      8 * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L) := by
    have hbd := cauchyQuadForm_pow_le_of_balancedRectangle (a := 1)
      (b := (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L))
      hmp2 hm8 (by omega : 1 ≤ s') R (fun x hx => (hP x).symm.trans (hRsub hx))
      ((Nat.one_mul _).symm ▸ hRcard.trans_eq (Nat.mul_assoc _ _ _))
    exact (Nat.mul_one _ ▸ hbd).trans_eq (Nat.mul_assoc _ _ _).symm
  set B : ℕ := m.choose s' * (m - s').choose s'
  have hB_pos : 0 < B := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hB_le : B ≤ m ^ (2 * s') := by
    have hchoose (a : ℕ) (ha : a ≤ m) : a.choose s' ≤ m ^ s' :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos s')).trans
        ((Nat.descFactorial_eq_factorial_mul_choose a s' ▸ Nat.descFactorial_le_pow a s').trans
          (by gcongr))
    calc B ≤ m ^ s' * m ^ s' := Nat.mul_le_mul (hchoose m le_rfl) (hchoose _ (Nat.sub_le _ _))
      _ = m ^ (2 * s') := by rw [← pow_add, two_mul]
  have h2B_le_p : 2 ^ s' * B ≤ p ^ (s' - 1) :=
    calc 2 ^ s' * B ≤ 2 ^ s' * m ^ (2 * s') := by gcongr
      _ ≤ 2 ^ (2 * (s' - 1)) * m ^ (4 * (s' - 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (4 * m ^ 4) ^ (s' - 1) := by rw [pow_mul, pow_mul, ← mul_pow]; norm_num
      _ ≤ p ^ (s' - 1) := by gcongr
  have hexp : 2 ^ s' ≤ 8 * (P.size ^ (L + 1) * 2 ^ L) :=
    Nat.le_of_mul_le_mul_left (by nlinarith) hB_pos
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
    ((hexp.trans (by gcongr; norm_num : 8 * (P.size ^ (L + 1) * 2 ^ L) ≤
      2 ^ 3 * ((2 ^ S) ^ (L + 1) * 2 ^ L))).trans_eq (by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact congrArg (2 ^ ·) (by ring)))

/-- **Fixed-problem sharp logarithmic time–space tradeoff (`1 / 11 → 1 - o(1)` slope)** (original
upgrade of `cauchyQuadForm_timeSpace_log_lower_bound`): for any prime `p` with `4 * m ^ 4 ≤ p`,
every unrestricted non-oblivious deterministic `p`-way branching program computing the fixed
(`k`-independent) explicit Cauchy quadratic form `quadFormZMod (cauchyMatrix p m)` in time `T` and
size `P.size ≤ 2 ^ S` satisfies
`m * Nat.log 2 (m / (S + 1)) ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12)`. -/
theorem cauchyQuadForm_timeSpace_sharp_log_lower_bound {p m T S : ℕ} [Fact p.Prime]
    (hmp : 4 * m ^ 4 ≤ p)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    m * Nat.log 2 (m / (S + 1)) ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12) := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set k : ℕ := T / m + 1
  have hT : T ≤ k * m := by
    have := Nat.lt_mul_div_succ T hm_pos
    dsimp only [k]
    nlinarith
  have hk3_pow : k + 3 ≤ 2 ^ (Nat.log 2 (k + 3) + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k + 3)).le
  have hpoly_pow : 64 * (k + 3) ^ 5 * 2 ^ k ≤ 2 ^ (k + 5 * Nat.log 2 (k + 3) + 11) :=
    (calc 64 * (k + 3) ^ 5 * 2 ^ k
        ≤ 2 ^ 6 * (2 ^ (Nat.log 2 (k + 3) + 1)) ^ 5 * 2 ^ k := by gcongr; norm_num
      _ = 2 ^ (k + 5 * Nat.log 2 (k + 3) + 11) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          exact congrArg (2 ^ ·) (by ring))
  have hq : m / (S + 1) ≤ 2 ^ (k + 5 * Nat.log 2 (k + 3) + 11) := by
    by_cases hregime : 8 * k * (k + 3) ^ 2 ≤ m ∧ 10 * (k + 3) * 2 ^ k ≤ m
    · set L : ℕ := 8 * k ^ 2 * (k + 3) ^ 2
      have hsp := cauchyQuadForm_timeSpace_space_lower_bound_two_pow hmp
        hregime.1 hregime.2 P hrun hT hS hP
      dsimp only at hsp
      have hdiv_le : m ≤ 5 * (k + 3) * 2 ^ k * ((L + 1) * S + L + 4) := by
        have := Nat.div_add_mod m (5 * (k + 3) * 2 ^ k)
        have := Nat.mod_lt m (by positivity : 0 < 5 * (k + 3) * 2 ^ k)
        have := Nat.mul_le_mul_left (5 * (k + 3) * 2 ^ k) hsp
        dsimp only [L]
        nlinarith
      have hL4 : L + 4 ≤ 8 * (k + 3) ^ 4 := by
        dsimp only [L]
        nlinarith
      have hm_le : m ≤ (S + 1) * (64 * (k + 3) ^ 5 * 2 ^ k) :=
        calc m ≤ 5 * (k + 3) * 2 ^ k * (8 * (k + 3) ^ 4 * (S + 1)) :=
              hdiv_le.trans (Nat.mul_le_mul_left _ (by nlinarith))
          _ = (S + 1) * (40 * (k + 3) ^ 5 * 2 ^ k) := by ring
          _ ≤ (S + 1) * (64 * (k + 3) ^ 5 * 2 ^ k) := by gcongr; norm_num
      exact (Nat.div_le_of_le_mul hm_le).trans hpoly_pow
    · have hk3_pos : 1 ≤ k + 3 := Nat.succ_pos _
      have h1 : 8 * k * (k + 3) ^ 2 ≤ 64 * (k + 3) ^ 5 * 2 ^ k := by
        have hk3 : k ≤ (k + 3) ^ 3 := le_trans (by omega) (le_self_pow₀ hk3_pos (by omega))
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        calc 8 * k * (k + 3) ^ 2 = 8 * k * (k + 3) ^ 2 * 1 := (mul_one _).symm
          _ ≤ 64 * (k + 3) ^ 3 * (k + 3) ^ 2 * 2 ^ k := by gcongr; norm_num
          _ = 64 * (k + 3) ^ 5 * 2 ^ k := by ring
      have h2 : 10 * (k + 3) * 2 ^ k ≤ 64 * (k + 3) ^ 5 * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (le_self_pow₀ hk3_pos (by omega)))
      exact (Nat.div_le_self m _).trans ((by omega : m ≤ 64 * (k + 3) ^ 5 * 2 ^ k).trans hpoly_pow)
  have hlog : Nat.log 2 (m / (S + 1)) ≤ k + 5 * Nat.log 2 (T / m + 4) + 11 :=
    (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])
  have hmul_div : m * (T / m) ≤ T := Nat.mul_div_le T m
  calc m * Nat.log 2 (m / (S + 1))
      ≤ m * (k + 5 * Nat.log 2 (T / m + 4) + 11) := by gcongr
    _ = m * (T / m) + m * (5 * Nat.log 2 (T / m + 4) + 12) := by dsimp only [k]; ring
    _ ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12) := by omega

end Cslib.BranchingPrograms
