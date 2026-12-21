/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Foundations.Data.Finset.FirstMissing

/-!
# Greedy and Kuhn–Wattenhofer One-Round `LOCAL` Color-Reduction Building Blocks

Reusable one-round deterministic `LOCAL` palette-reduction protocols on finite simple graphs
`G : SimpleGraph V` of maximum degree `G.maxDegree ≤ Δ`:

1. **One-round greedy local-maximum color reduction (`greedyColorReduction Δ`):** following
   [Hirvonen and Suomela][HirvonenSuomela2020], §4.5, Lemma 4.1, p. 69, every node whose current
   color strictly exceeds all neighbor colors recolors itself to the smallest color in
   `{0, …, Δ}` absent from its neighborhood (`greedyColorReduction_run`).
2. **Kuhn–Wattenhofer one-round disjoint-block palette compression (`kwCompressProtocol Δ m`):**
   following [Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1, p. 12, one broadcast
   round compresses any proper `m`-coloring on a graph of maximum degree `≤ Δ` into
   `kwBound Δ m = ⌈m (Δ + 1) / (Δ + 2)⌉` colors (`kwCompressProtocol_run`), strictly shrinking
   every palette with `Δ + 2 ≤ m` (`kwBound_lt`).

## Main definitions

* `Cslib.Distributed.LocalGraph.greedyStep`, `greedyColorReduction`: one-round greedy
  local-maximum color reduction (using `Cslib.ForMathlib.Finset.firstMissing`).
* `Cslib.Distributed.LocalGraph.kwBound`, `kwCompress`, `kwCompressProtocol`: Kuhn–Wattenhofer
  palette bound `⌈m (Δ + 1) / (Δ + 2)⌉` and one-round disjoint-block compression protocol.

## Main results

* `Cslib.Distributed.LocalGraph.greedyStep_ne_of_adj`, `greedyStep_lt`,
  `greedyColorReduction_run`: properness and `q - r` palette bound of `greedyColorReduction`.
* `Cslib.Distributed.LocalGraph.kwBound_lt`, `kwCompressProtocol_run`: Kuhn–Wattenhofer one-round
  proper compression step from `m` to `kwBound Δ m` colors (after `[KuhnWattenhofer2006]`,
  Theorem 5.1).
-/

public section

namespace Cslib.Distributed.LocalGraph

open Cslib.ForMathlib.Finset (firstMissing firstMissing_lt firstMissing_notMem)

/-! ### One-round greedy local-maximum reduction -/

/-- One step of greedy local-maximum color reduction ([Hirvonen and Suomela][HirvonenSuomela2020],
§4.5, Lemma 4.1, p. 69): a node whose color strictly exceeds every neighbor's color recolors to
`Cslib.ForMathlib.Finset.firstMissing Δ nbrs`; all other nodes keep their color. -/
@[expose] def greedyStep (Δ own : ℕ) (nbrs : Finset ℕ) : ℕ :=
  if ∀ b ∈ nbrs, b < own then firstMissing Δ nbrs else own

private theorem mem_neighborImage_of_adj {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    {f : V → ℕ} {u v : V} (huv : H.Adj u v) : f v ∈ (H.neighborFinset u).image f :=
  Finset.mem_image.2 ⟨v, (H.mem_neighborFinset u v).2 huv, rfl⟩

/-- On any graph `H` where every vertex has degree at most `Δ`, applying `greedyStep Δ` to a proper
coloring `f : V → ℕ` preserves properness. -/
theorem greedyStep_ne_of_adj {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    {Δ : ℕ} (hdeg : ∀ w, H.degree w ≤ Δ) {f : V → ℕ}
    (hf : ∀ u v, H.Adj u v → f u ≠ f v) {u v : V} (huv : H.Adj u v) :
    greedyStep Δ (f u) ((H.neighborFinset u).image f) ≠
      greedyStep Δ (f v) ((H.neighborFinset v).image f) := by
  have hfu_mem : f u ∈ (H.neighborFinset v).image f := mem_neighborImage_of_adj huv.symm
  have hfv_mem : f v ∈ (H.neighborFinset u).image f := mem_neighborImage_of_adj huv
  have hcard : ∀ w, ((H.neighborFinset w).image f).card ≤ Δ := fun w =>
    Finset.card_image_le.trans ((SimpleGraph.card_neighborFinset_eq_degree _ _).trans_le (hdeg w))
  unfold greedyStep
  split_ifs with hau hav
  · exact absurd (hau (f v) hfv_mem) (not_lt_of_gt (hav (f u) hfu_mem))
  · exact fun heq => firstMissing_notMem (hcard u) (heq ▸ hfv_mem)
  · exact fun heq => firstMissing_notMem (hcard v) (heq.symm ▸ hfu_mem)
  · exact hf u v huv

/-- On any graph `H` where every vertex has degree at most `Δ`, if `f` is proper on `H` and bounded
below `q`, then `greedyStep Δ` produces colors bounded below `max (q - 1) (Δ + 1)`. -/
theorem greedyStep_lt {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    {Δ q : ℕ} {f : V → ℕ} (hf : ∀ u v, H.Adj u v → f u ≠ f v) (hq : ∀ w, f w < q) (u : V) :
    greedyStep Δ (f u) ((H.neighborFinset u).image f) < max (q - 1) (Δ + 1) := by
  unfold greedyStep
  split_ifs with hau
  · exact (firstMissing_lt Δ _).trans_le (le_max_right _ _)
  · push Not at hau
    obtain ⟨b, hb_mem, hb_le⟩ := hau
    obtain ⟨w, hw_mem, rfl⟩ := Finset.mem_image.1 hb_mem
    have := hf u w ((H.mem_neighborFinset u w).1 hw_mem)
    have := hq w
    omega

/-- One-round greedy local-maximum color reduction as a `BroadcastProtocol`. -/
@[expose] def greedyColorReduction (Δ : ℕ) : BroadcastProtocol ℕ ℕ ℕ ℕ :=
  BroadcastProtocol.fullInfo id (fun _ own ms => greedyStep Δ own ms.toFinset) id

private theorem multiset_map_toFinset_eq_image {V α : Type*} [DecidableEq α]
    (s : Finset V) (f : V → α) :
    (s.val.map f).toFinset = s.image f := by
  ext a
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_image]

/-- Step towards `#7505` (not the cited endpoint, after Lemma 4.1 of
[Hirvonen and Suomela][HirvonenSuomela2020], §4.5, p. 69): running `greedyColorReduction Δ` for `r`
rounds on a finite simple graph `G` with `G.maxDegree ≤ Δ` from a proper `q`-coloring preserves
properness and bounds every output color below `max (q - r) (Δ + 1)`. -/
theorem greedyColorReduction_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ q : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hq : ∀ u, x u < q) (r : ℕ) :
    (∀ u v, G.Adj u v → (greedyColorReduction Δ).run G x r u ≠
      (greedyColorReduction Δ).run G x r v) ∧
      ∀ u, (greedyColorReduction Δ).run G x r u < max (q - r) (Δ + 1) := by
  have hdeg : ∀ w, G.degree w ≤ Δ := fun w => (G.degree_le_maxDegree w).trans hΔ
  induction r with
  | zero => exact ⟨hx, fun u => (hq u).trans_le (Nat.le_max_left (q - 0) _)⟩
  | succ r ih =>
    obtain ⟨ih_ne, ih_lt⟩ := ih
    have hst (w) : (greedyColorReduction Δ).run G x (r + 1) w =
        greedyStep Δ ((greedyColorReduction Δ).run G x r w)
          ((G.neighborFinset w).image ((greedyColorReduction Δ).run G x r)) := by
      change greedyStep Δ ((greedyColorReduction Δ).state G x r w)
        (((G.neighborFinset w).val.map ((greedyColorReduction Δ).state G x r)).toFinset) = _
      rw [multiset_map_toFinset_eq_image]
      rfl
    refine ⟨fun u v huv => (hst u).symm ▸ (hst v).symm ▸ greedyStep_ne_of_adj hdeg ih_ne huv,
      fun u => (hst u).symm ▸ (greedyStep_lt (Δ := Δ) ih_ne ih_lt u).trans_le (by omega)⟩

/-! ### Kuhn–Wattenhofer one-round disjoint-block palette compression -/

/-- The Kuhn–Wattenhofer one-round target palette size `⌈m (Δ + 1) / (Δ + 2)⌉`
([Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1, p. 12). -/
@[expose] def kwBound (Δ m : ℕ) : ℕ :=
  (m * (Δ + 1) + (Δ + 1)) / (Δ + 2)

/-- Helper step towards `#7505` (not the cited endpoint, after Theorem 5.1 of
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, p. 12): `q + ⌊q / (Δ + 1)⌋ ≥ m` for
`q = kwBound Δ m`. -/
private theorem le_kwBound_add_div (Δ m : ℕ) :
    m ≤ kwBound Δ m + kwBound Δ m / (Δ + 1) := by
  set q := kwBound Δ m
  have hdiv : (Δ + 2) * q + _ = _ := Nat.div_add_mod (m * (Δ + 1) + (Δ + 1)) (Δ + 2)
  have hmod := Nat.mod_lt (m * (Δ + 1) + (Δ + 1)) (by omega : 0 < Δ + 2)
  have hq_div := Nat.div_add_mod q (Δ + 1)
  have hq_mod : q % (Δ + 1) < Δ + 1 := Nat.mod_lt q (by omega)
  have hsplit : (Δ + 2) * q = (Δ + 1) * q + q := Nat.succ_mul _ _
  have h4 : m < q + (q / (Δ + 1) + 1) := Nat.lt_of_mul_lt_mul_left (a := Δ + 1) <| by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (Δ + 1) m]
    omega
  omega

/-- Whenever `Δ + 2 ≤ m`, `kwBound Δ m` strictly shrinks the palette (`kwBound Δ m < m`) while
remaining at least `Δ + 1`. -/
theorem kwBound_lt {Δ m : ℕ} (hm : Δ + 2 ≤ m) : Δ + 1 ≤ kwBound Δ m ∧ kwBound Δ m < m := by
  unfold kwBound
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 ?_, ?_⟩
  · exact Nat.mul_comm (Δ + 1) (Δ + 2) ▸
      le_trans (Nat.mul_le_mul_right (Δ + 1) hm) (Nat.le_add_right _ _)
  · rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc m * (Δ + 1) + (Δ + 1) < m * (Δ + 1) + m := by omega
      _ = m * (Δ + 2) := by rw [← Nat.mul_succ]

/-- Kuhn–Wattenhofer local compression rule: colors below `q = kwBound Δ m` stay fixed; a high
color `own ≥ q` with `i = own - q` picks the first color in block
`{i (Δ + 1), …, (i + 1)(Δ + 1) - 1}` unused by its neighbors' initial colors. -/
@[expose] def kwCompress (Δ m own : ℕ) (nbrs : Finset ℕ) : ℕ :=
  let q := kwBound Δ m
  if own < q then own
  else
    let i := own - q
    let base := i * (Δ + 1)
    let localUsed := (nbrs.filter fun b => base ≤ b).image fun b => b - base
    base + firstMissing Δ localUsed

/-- Kuhn–Wattenhofer one-round palette compression as a `BroadcastProtocol`. -/
@[expose] def kwCompressProtocol (Δ m : ℕ) : BroadcastProtocol ℕ ℕ ℕ ℕ :=
  BroadcastProtocol.fullInfo id (fun _ own ms => kwCompress Δ m own ms.toFinset) id

/-- Step towards `#7505` (not the cited endpoint, after Theorem 5.1 of
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, p. 12): in a single broadcast round on any finite
simple graph `G` with `G.maxDegree ≤ Δ`, `kwCompressProtocol Δ m` turns any proper `m`-coloring
into a proper coloring with colors below `kwBound Δ m = ⌈m (Δ + 1) / (Δ + 2)⌉`. -/
theorem kwCompressProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ m : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hm : ∀ u, x u < m) :
    (∀ u v, G.Adj u v → (kwCompressProtocol Δ m).run G x 1 u ≠
      (kwCompressProtocol Δ m).run G x 1 v) ∧
      ∀ u, (kwCompressProtocol Δ m).run G x 1 u < kwBound Δ m := by
  have hrun (w) : (kwCompressProtocol Δ m).run G x 1 w =
      kwCompress Δ m (x w) ((G.neighborFinset w).image x) := by
    change kwCompress Δ m (x w) (((G.neighborFinset w).val.map x).toFinset) = _
    rw [multiset_map_toFinset_eq_image]
  have hcard_used : ∀ w base,
      ((((G.neighborFinset w).image x).filter fun b => base ≤ b).image fun b => b - base).card ≤
        Δ := fun w _ =>
    Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans
        (Finset.card_image_le.trans ((G.degree_le_maxDegree w).trans hΔ)))
  have hnot_nbr (w base) (hmem : base + firstMissing Δ
      ((((G.neighborFinset w).image x).filter fun b => base ≤ b).image fun b => b - base) ∈
      (G.neighborFinset w).image x) : False :=
    firstMissing_notMem (hcard_used w base) <| Finset.mem_image.2
      ⟨_, Finset.mem_filter.2 ⟨hmem, Nat.le_add_right _ _⟩, Nat.add_sub_cancel_left _ _⟩
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · rw [hrun u, hrun v]
    have hne : x u ≠ x v := hx u v huv
    have hxu_in_v : x u ∈ (G.neighborFinset v).image x := mem_neighborImage_of_adj huv.symm
    have hxv_in_u : x v ∈ (G.neighborFinset u).image x := mem_neighborImage_of_adj huv
    dsimp only [kwCompress]
    split_ifs with hu hv
    · exact hne
    · exact fun heq => hnot_nbr v ((x v - kwBound Δ m) * (Δ + 1)) (heq ▸ hxu_in_v)
    · exact fun heq => hnot_nbr u ((x u - kwBound Δ m) * (Δ + 1)) (heq.symm ▸ hxv_in_u)
    · intro heq
      have h := congrArg (· / (Δ + 1)) heq
      simp [Nat.mul_comm _ (Δ + 1), Nat.mul_add_div,
        Nat.div_eq_of_lt (firstMissing_lt _ _)] at h
      omega
  · rw [hrun u]
    dsimp only [kwCompress]
    split_ifs with hu
    · exact hu
    · have hlt_sum : x u < kwBound Δ m + kwBound Δ m / (Δ + 1) :=
        Nat.lt_of_lt_of_le (hm u) (le_kwBound_add_div Δ m)
      have hi_lt : x u - kwBound Δ m < kwBound Δ m / (Δ + 1) := by omega
      refine (Nat.add_lt_add_left (firstMissing_lt _ _) _).trans_le ?_
      rw [← Nat.add_one_mul]
      exact (Nat.mul_le_mul_right (Δ + 1) hi_lt).trans (Nat.div_mul_le_self _ _)

end Cslib.Distributed.LocalGraph
