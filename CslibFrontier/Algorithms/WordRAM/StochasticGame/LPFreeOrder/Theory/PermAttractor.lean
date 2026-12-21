/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Nested MAX-Attractors and Attractor Witnesses

Given a permutation `π` of the `G.r` random vertices of a Simple Stochastic Game `G`, this module
builds the nested random-cut MAX-attractors `permAttr G π k`, the layer rank `permRank G π`,
induced positional strategies `permMaxStrategy G π` and `permMinStrategy G π`, and attractor
witnesses `IsAttrWitness G π σ ord`.

## Main definitions and results

* `SimpleStochasticGame.maxAttrStep`, `SimpleStochasticGame.maxAttr`,
  `SimpleStochasticGame.maxAttrDist`.
* `SimpleStochasticGame.permTarget`, `SimpleStochasticGame.permAttr`,
  `SimpleStochasticGame.permRank`, `SimpleStochasticGame.lt_permRank_iff_mem_permAttr`.
* `SimpleStochasticGame.permMaxStrategy`, `SimpleStochasticGame.permMinStrategy`,
  `SimpleStochasticGame.IsAttrWitness`, `SimpleStochasticGame.permMaxStrategy_isAttrWitness`.

## Implementation notes

* `IsAttrWitness` and the internal `MaxAttrDistSpec` are `Prop`-valued structures with named
  fields (`isMax`, `max_step`, `min_step`), eliminating nested positional projections.
* This module depends only on `Theory.Basic` and `Mathlib.GroupTheory.Perm.Basic`, keeping
  `Theory.BareissMMatrix`, `BareissElimination`, and `Multiword` out of the import cone of
  nested-attractor BFS (`LPFreeOrder.Phase2Attractor`).

## References

* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset

namespace SimpleStochasticGame

/-! ## Random-cut MAX-attractors and attractor distance -/

/-- One step of the MAX-attractor operator in the random-cut graph (random and sink vertices are
cut and never added by the step). -/
@[expose] def maxAttrStep (G : SimpleStochasticGame) (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (u ∈ S) ||
    match G.vtype u with
    | .sink0 | .sink1 | .avg => false
    | .max => (G.adj u).any fun w => decide (w ∈ S)
    | .min => (G.adj u).all fun w => decide (w ∈ S)

/-- Membership characterization of one MAX-attractor step `maxAttrStep G S`. -/
theorem mem_maxAttrStep_iff (G : SimpleStochasticGame) (S : Finset (Fin G.n)) (u : Fin G.n) :
    u ∈ G.maxAttrStep S ↔
      u ∈ S ∨
      match G.vtype u with
      | .sink0 | .sink1 | .avg => False
      | .max => ∃ w ∈ G.adj u, w ∈ S
      | .min => ∀ w ∈ G.adj u, w ∈ S := by
  simp only [maxAttrStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases G.vtype u <;> simp

/-- Least fixed point of `maxAttrStep` starting from target set `T` (the MAX-attractor in the
random-cut graph). -/
@[expose] def maxAttr (G : SimpleStochasticGame) (T : Finset (Fin G.n)) : Finset (Fin G.n) :=
  (G.maxAttrStep)^[G.n] T

private theorem maxAttrStep_inc (G : SimpleStochasticGame) (S : Finset (Fin G.n)) :
    S ⊆ G.maxAttrStep S :=
  fun u hu => (G.mem_maxAttrStep_iff S u).mpr (Or.inl hu)

private theorem maxAttrStep_mono (G : SimpleStochasticGame) : Monotone G.maxAttrStep :=
  fun _ _ hST u hu => by
    rw [mem_maxAttrStep_iff] at hu ⊢
    exact hu.imp (hST ·) fun h => by
      cases ht : G.vtype u <;> simp only [ht] at h ⊢
      · exact match h with | ⟨w, hw, hwS⟩ => ⟨w, hw, hST hwS⟩
      · exact fun w hw => hST (h w hw)

/-- `maxAttr G T` is a fixed point of `maxAttrStep`. -/
theorem maxAttr_fixed (G : SimpleStochasticGame) (T : Finset (Fin G.n)) :
    G.maxAttrStep (G.maxAttr T) = G.maxAttr T := by
  simpa [maxAttr, Fintype.card_fin] using iterate_fixed_of_card G.maxAttrStep_inc T

/-- Every target set `T` is contained in its MAX-attractor `maxAttr G T`. -/
theorem subset_maxAttr (G : SimpleStochasticGame) (T : Finset (Fin G.n)) : T ⊆ G.maxAttr T :=
  iterate_mono_subset G.maxAttrStep_inc T G.n

private theorem maxAttr_mem_cut_iff (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    {u : Fin G.n} (hcut : G.vtype u = .sink0 ∨ G.vtype u = .sink1 ∨ G.vtype u = .avg) :
    u ∈ G.maxAttr T ↔ u ∈ T :=
  ⟨Nat.rec (motive := fun k => u ∈ (G.maxAttrStep)^[k] T → u ∈ T) id
    (fun _ ih => by
      rw [Function.iterate_succ_apply', mem_maxAttrStep_iff]
      rcases hcut with ht | ht | ht <;> simp only [ht, or_false] <;> exact ih) G.n,
    fun hu => G.subset_maxAttr T hu⟩

/-- Computable attractor distance: smallest `t ≤ G.n` such that `u ∈ maxAttrStep^[t] T` (or
`G.n + 1` if `u ∉ maxAttr T`). -/
@[expose] def maxAttrDist (G : SimpleStochasticGame) (T : Finset (Fin G.n)) (u : Fin G.n) : ℕ :=
  ((List.range (G.n + 1)).find? fun t => decide (u ∈ (G.maxAttrStep)^[t] T)).getD (G.n + 1)

private structure MaxAttrDistSpec (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    (u : Fin G.n) : Prop where
  le_n : G.maxAttrDist T u ≤ G.n
  mem_dist : u ∈ (G.maxAttrStep)^[G.maxAttrDist T u] T
  notMem_lt : ∀ t < G.maxAttrDist T u, u ∉ (G.maxAttrStep)^[t] T

private theorem maxAttrDist_spec (G : SimpleStochasticGame) (T : Finset (Fin G.n)) {u : Fin G.n}
    (hu : u ∈ G.maxAttr T) : G.MaxAttrDistSpec T u := by
  obtain ⟨t, hfind⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun t => decide (u ∈ (G.maxAttrStep)^[t] T))).mpr
      ⟨G.n, List.mem_range.mpr (Nat.lt_succ_self G.n), decide_eq_true hu⟩)
  obtain ⟨hsat, i, hi, hit, hlt⟩ := List.find?_eq_some_iff_getElem.mp hfind
  simp only [List.length_range, List.getElem_range] at hi hit hlt
  subst hit
  have hdist : G.maxAttrDist T u = i := by simp [maxAttrDist, hfind]
  exact ⟨hdist ▸ Nat.lt_succ_iff.mp hi, hdist ▸ of_decide_eq_true hsat,
    fun s hs => by simpa using hlt s (hdist ▸ hs)⟩

private theorem maxAttrDist_le_of_mem (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    {u : Fin G.n} {t : ℕ} (ht : t ≤ G.n) (hu : u ∈ (G.maxAttrStep)^[t] T) :
    G.maxAttrDist T u ≤ t :=
  Nat.le_of_not_lt fun hlt =>
    (G.maxAttrDist_spec T (iterate_le_subset G.maxAttrStep_inc T ht hu)).notMem_lt t hlt hu

/-! ## Nested permutation targets, ranks, and induced strategies -/

/-- Nested target set `T_k = {sink1} ∪ {a_j | k ≤ j}` for permutation `π` of `Fin G.r`. -/
@[expose] def permTarget (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (k : ℕ) :
    Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (G.vtype u = .sink1) ||
      (List.finRange G.r).any fun j => decide (k ≤ j.val ∧ G.randomVertex (π j) = u)

/-- The `k`-th nested MAX-attractor `A_k = maxAttr (T_k)` (`0 ≤ k ≤ G.r`). -/
@[expose] def permAttr (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (k : ℕ) :
    Finset (Fin G.n) :=
  G.maxAttr (G.permTarget π k)

/-- Nested attractor rank of `u` under `π`:
`0` outside `A_0`, `k + 1` in `A_k \ A_{k+1}` (`0 ≤ k < G.r`), and `G.r + 1` in `A_r`. -/
@[expose] def permRank (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (u : Fin G.n) : ℕ :=
  ((List.range (G.r + 1)).filter fun k => decide (u ∈ G.permAttr π k)).length

/-- Induced MAX strategy `σ_π`: at every `max` vertex with `permRank u = k + 1`, step to a
neighbor of strictly smaller attractor distance in `A_k`. -/
@[expose] def permMaxStrategy (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : Fin G.n :=
  match G.permRank π u with
  | 0 => (G.adj u).head (G.adj_ne_nil u)
  | k + 1 =>
    ((G.adj u).find? fun w =>
      decide (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u)).getD
      ((G.adj u).head (G.adj_ne_nil u))

/-- Induced MIN strategy `ρ_π`: at every `min` vertex with `permRank u = k ≤ G.r`, step to a
neighbor outside `A_k` (preserving rank `k`). -/
@[expose] def permMinStrategy (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : Fin G.n :=
  let k := G.permRank π u
  if k ≤ G.r then
    ((G.adj u).find? fun w => decide (w ∉ G.permAttr π k)).getD ((G.adj u).head (G.adj_ne_nil u))
  else
    (G.adj u).head (G.adj_ne_nil u)

section PermRanks

variable (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))

/-- Membership characterization of the `k`-th nested target set `permTarget G π k`. -/
theorem mem_permTarget_iff (k : ℕ) (u : Fin G.n) :
    u ∈ G.permTarget π k ↔
      G.vtype u = .sink1 ∨ ∃ j : Fin G.r, k ≤ j.val ∧ G.randomVertex (π j) = u := by
  simp [permTarget]

private theorem permAttr_antitone {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.permAttr π k₂ ⊆ G.permAttr π k₁ :=
  G.maxAttrStep_mono.iterate G.n fun u hu => by
    simp only [mem_permTarget_iff] at hu ⊢
    exact hu.imp id fun ⟨j, hj, hju⟩ => ⟨j, le_trans h hj, hju⟩

/-- Every vertex's nested attractor rank is at most `G.r + 1`. -/
theorem permRank_le (u : Fin G.n) : G.permRank π u ≤ G.r + 1 :=
  (List.length_filter_le _ _).trans_eq List.length_range

/-- For `k ≤ G.r`, `k < permRank G π u` holds iff `u` belongs to the `k`-th nested attractor. -/
theorem lt_permRank_iff_mem_permAttr (u : Fin G.n) {k : ℕ} (hk : k ≤ G.r) :
    k < G.permRank π u ↔ u ∈ G.permAttr π k := by
  let L := (List.range (G.r + 1)).filter fun j => decide (u ∈ G.permAttr π j)
  rw [show G.permRank π u = L.toFinset.card from
    (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm]
  refine ⟨fun hlt => by_contra fun hu => Nat.not_lt.mpr
      ((Finset.card_le_card fun j hj => ?_).trans_eq (Finset.card_range k)) hlt,
    fun hu => (Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card fun j hj => ?_)⟩
  · simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun hkj => hu (G.permAttr_antitone π hkj hj.2))
  · have := Finset.mem_range.mp hj
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, G.permAttr_antitone π (by omega) hu⟩

/-- Every `sink0` vertex has nested attractor rank `0`. -/
theorem permRank_sink0 {u : Fin G.n} (hu : G.vtype u = .sink0) : G.permRank π u = 0 :=
  Nat.eq_zero_of_not_pos fun hpos => by
    have hmem := (G.lt_permRank_iff_mem_permAttr π u (Nat.zero_le G.r)).mp hpos
    rw [permAttr, G.maxAttr_mem_cut_iff _ (Or.inl hu), mem_permTarget_iff] at hmem
    rcases hmem with h1 | ⟨j, _, rfl⟩ <;> simp_all [G.vtype_randomVertex]

/-- Every `sink1` vertex has nested attractor rank `G.r + 1`. -/
theorem permRank_sink1 {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.permRank π u = G.r + 1 :=
  le_antisymm (G.permRank_le π u)
    ((G.lt_permRank_iff_mem_permAttr π u le_rfl).mpr
      (G.subset_maxAttr _ ((G.mem_permTarget_iff π G.r u).mpr (Or.inl hu))))

/-- The `i`-th random vertex in `π`-order has nested attractor rank `i.val + 1`. -/
theorem permRank_randomVertex (i : Fin G.r) :
    G.permRank π (G.randomVertex (π i)) = i.val + 1 := by
  refine le_antisymm (Nat.le_of_not_lt fun hlt => ?_)
    ((G.lt_permRank_iff_mem_permAttr π _ i.isLt.le).mpr
      (G.subset_maxAttr _ ((G.mem_permTarget_iff π i.val _).mpr (Or.inr ⟨i, le_rfl, rfl⟩))))
  have hmem := (G.lt_permRank_iff_mem_permAttr π _ i.isLt).mp hlt
  rw [permAttr, G.maxAttr_mem_cut_iff _ (Or.inr (Or.inr (G.vtype_randomVertex (π i)))),
    mem_permTarget_iff] at hmem
  rcases hmem with h1 | ⟨j, hj, heq⟩
  · simp [G.vtype_randomVertex] at h1
  · exact absurd (congrArg Fin.val (π.injective (G.randomVertex_injective heq))) (by omega)

/-- `permMaxStrategy G π` is a valid positional MAX strategy. -/
theorem permMaxStrategy_isMax : G.IsMaxStrategy (G.permMaxStrategy π) := fun u _ => by
  dsimp only [permMaxStrategy]
  cases G.permRank π u <;> dsimp only
  · exact List.head_mem (G.adj_ne_nil u)
  · cases hf : (G.adj u).find? _ <;>
      first | exact List.head_mem (G.adj_ne_nil u) | exact List.mem_of_find?_eq_some hf

/-- `permMinStrategy G π` is a valid positional MIN strategy. -/
theorem permMinStrategy_isMin : G.IsMinStrategy (G.permMinStrategy π) := fun u _ => by
  dsimp only [permMinStrategy]
  split_ifs
  · cases hf : (G.adj u).find? _ <;>
      first | exact List.head_mem (G.adj_ne_nil u) | exact List.mem_of_find?_eq_some hf
  · exact List.head_mem (G.adj_ne_nil u)

/-- Every neighbor of a `max` vertex has nested attractor rank at most the vertex's own rank. -/
theorem permRank_adj_le_of_max {u w : Fin G.n} (hu : G.vtype u = .max) (hw : w ∈ G.adj u) :
    G.permRank π w ≤ G.permRank π u := by
  refine Nat.le_of_not_lt fun hlt => Nat.lt_irrefl (G.permRank π u) ?_
  have hle : G.permRank π u ≤ G.r := Nat.le_of_lt_succ (lt_of_lt_of_le hlt (G.permRank_le π w))
  refine (G.lt_permRank_iff_mem_permAttr π u hle).mpr ?_
  rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff, hu]
  exact Or.inr ⟨w, hw, (G.lt_permRank_iff_mem_permAttr π w hle).mp hlt⟩

private theorem permAttr_step_pred {u : Fin G.n} {k : ℕ} (hrk : G.permRank π u = k + 1)
    (hnot1 : G.vtype u ≠ .sink1) (hnotAvg : G.vtype u ≠ .avg) :
    k ≤ G.r ∧ G.maxAttrDist (G.permTarget π k) u ≤ G.n ∧
      0 < G.maxAttrDist (G.permTarget π k) u ∧
      match G.vtype u with
      | .sink0 | .sink1 | .avg => False
      | .max =>
        ∃ w ∈ G.adj u,
          w ∈ (G.maxAttrStep)^[G.maxAttrDist (G.permTarget π k) u - 1] (G.permTarget π k)
      | .min =>
        ∀ w ∈ G.adj u,
          w ∈ (G.maxAttrStep)^[G.maxAttrDist (G.permTarget π k) u - 1] (G.permTarget π k) := by
  have hk : k ≤ G.r := Nat.le_of_lt_succ (by have := G.permRank_le π u; omega)
  have hspec := G.maxAttrDist_spec (G.permTarget π k)
    ((G.lt_permRank_iff_mem_permAttr π u hk).mp (by omega))
  cases hd : G.maxAttrDist (G.permTarget π k) u with
  | zero =>
    rcases (G.mem_permTarget_iff π k u).mp (by simpa [hd] using hspec.mem_dist) with
      h1 | ⟨j, _, rfl⟩
    · exact absurd h1 hnot1
    · exact absurd (G.vtype_randomVertex (π j)) hnotAvg
  | succ t =>
    have hmem := hspec.mem_dist
    rw [hd, Function.iterate_succ_apply', mem_maxAttrStep_iff] at hmem
    exact ⟨hk, hd ▸ hspec.le_n, Nat.succ_pos t, hmem.resolve_left (hspec.notMem_lt t (by omega))⟩

/-- Every neighbor of a `min` vertex has nested attractor rank at least the vertex's own rank. -/
theorem permRank_le_adj_of_min {u w : Fin G.n} (hu : G.vtype u = .min) (hw : w ∈ G.adj u) :
    G.permRank π u ≤ G.permRank π w := by
  cases hru : G.permRank π u with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨hk, hd_le, _, hstep⟩ := G.permAttr_step_pred π hru (by simp [hu]) (by simp [hu])
    rw [hu] at hstep
    exact (G.lt_permRank_iff_mem_permAttr π w hk).mpr
      (iterate_le_subset G.maxAttrStep_inc _ (by omega) (hstep w hw))

private theorem permMin_adj_dist_lt {u : Fin G.n} (hu : G.vtype u = .min)
    {k : ℕ} (hrk : G.permRank π u = k + 1) {w : Fin G.n} (hw : w ∈ G.adj u) :
    G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u := by
  obtain ⟨_, hd_le, hd_pos, hstep⟩ := G.permAttr_step_pred π hrk (by simp [hu]) (by simp [hu])
  rw [hu] at hstep
  have := G.maxAttrDist_le_of_mem (G.permTarget π k) (by omega) (hstep w hw)
  omega

/-- At every MIN vertex `u`, `permMinStrategy G π` preserves `permRank` and strictly decreases
layer-local attractor distance whenever `permRank G π u = k + 1`. -/
theorem permMinStrategy_rank_and_dist {u : Fin G.n} (hu : G.vtype u = .min) :
    G.permRank π (G.permMinStrategy π u) = G.permRank π u ∧
    ∀ k, G.permRank π u = k + 1 →
      G.maxAttrDist (G.permTarget π k) (G.permMinStrategy π u) <
        G.maxAttrDist (G.permTarget π k) u := by
  refine ⟨?_, fun k hrk => G.permMin_adj_dist_lt π hu hrk (G.permMinStrategy_isMin π u hu)⟩
  by_cases hle : G.permRank π u ≤ G.r
  · have hex : ∃ w ∈ G.adj u, decide (w ∉ G.permAttr π (G.permRank π u)) = true := by
      by_contra hnone
      push Not at hnone
      refine Nat.lt_irrefl (G.permRank π u) ((G.lt_permRank_iff_mem_permAttr π u hle).mpr ?_)
      rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff, hu]
      exact Or.inr fun w hw => of_not_not fun h => hnone w hw (decide_eq_true h)
    obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    rw [show G.permMinStrategy π u = w by
      simp only [permMinStrategy, hle, ↓reduceIte, hfind, Option.getD_some]]
    exact le_antisymm
      (Nat.le_of_not_lt fun hlt => (by simpa using List.find?_some hfind : w ∉ _)
        ((G.lt_permRank_iff_mem_permAttr π w hle).mp hlt))
      (G.permRank_le_adj_of_min π hu (List.mem_of_find?_eq_some hfind))
  · exact le_antisymm ((G.permRank_le π _).trans (Nat.lt_of_not_ge hle))
      (G.permRank_le_adj_of_min π hu (G.permMinStrategy_isMin π u hu))

end PermRanks

/-! ## Attractor witnesses -/

/-- A witness ordering `ord : Fin G.n → ℕ` and MAX strategy `σ` produced by monotonic nested
attractor BFS for permutation `π`. -/
structure IsAttrWitness (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (σ : Fin G.n → Fin G.n) (ord : Fin G.n → ℕ) : Prop where
  /-- `σ` is a valid positional MAX strategy. -/
  isMax : G.IsMaxStrategy σ
  /-- At positive-rank `max` vertices, `σ` preserves rank and strictly decreases `ord`. -/
  max_step : ∀ u, G.vtype u = .max → 0 < G.permRank π u →
    G.permRank π (σ u) = G.permRank π u ∧ ord (σ u) < ord u
  /-- At positive-rank `min` vertices, every same-rank neighbor strictly decreases `ord`. -/
  min_step : ∀ u, G.vtype u = .min → 0 < G.permRank π u →
    ∀ w ∈ G.adj u, G.permRank π w = G.permRank π u → ord w < ord u

/-- The induced MAX strategy `permMaxStrategy G π` and layer-local attractor distance satisfy
`IsAttrWitness G π`. -/
theorem permMaxStrategy_isAttrWitness (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.IsAttrWitness π (G.permMaxStrategy π)
      (fun u => G.maxAttrDist (G.permTarget π (G.permRank π u - 1)) u) where
  isMax := G.permMaxStrategy_isMax π
  max_step u hu hpos := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨hk_le, hd_le, hd_pos, hstep⟩ := G.permAttr_step_pred π hk (by simp [hu]) (by simp [hu])
    obtain ⟨w₀, hw₀_adj, hw₀_t⟩ := by simpa [hu] using hstep
    obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun w =>
          decide (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u))).mpr
        ⟨w₀, hw₀_adj, decide_eq_true
          (Nat.lt_of_le_of_lt (G.maxAttrDist_le_of_mem _ (by omega) hw₀_t) (by omega))⟩)
    have hw_dist : G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u :=
      of_decide_eq_true (by simpa using List.find?_some hfind)
    have hw_in : w ∈ G.permAttr π k := by_contra fun hw_out => by
      have : G.maxAttrDist (G.permTarget π k) w = G.n + 1 := by
        simp [maxAttrDist, List.find?_eq_none.mpr fun s hs hws =>
          hw_out (iterate_le_subset G.maxAttrStep_inc _
            (Nat.lt_succ_iff.mp (List.mem_range.mp hs)) (of_decide_eq_true hws))]
      omega
    have hle_w := G.permRank_adj_le_of_max π hu (List.mem_of_find?_eq_some hfind)
    have hge_w := (G.lt_permRank_iff_mem_permAttr π w hk_le).mpr hw_in
    have hrkw : G.permRank π w = k + 1 := by omega
    simpa only [permMaxStrategy, hk, hfind, Option.getD_some, hrkw, Nat.succ_sub_one,
      Nat.add_sub_cancel, true_and] using hw_dist
  min_step u hu hpos w hw hrkw := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simpa only [hk, hrkw, Nat.succ_sub_one, Nat.add_sub_cancel] using
      G.permMin_adj_dist_lt π hu hk hw

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
