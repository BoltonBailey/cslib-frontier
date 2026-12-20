/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Foundations.Data.List.Filter

/-!
# Smooth, large-image Label Cover

A Label Cover instance `g : Graph (β → γ)` is **`δ`-smooth** (`Cslib.PCP.Encoded.Graph.IsSmooth`)
when, for every left vertex `u` and any two distinct left labels `x₁ ≠ x₂`, at most a `δ` fraction
of the edges leaving `u` map `x₁` and `x₂` to the same right label. The predicate is stated in
multiplicative, division-free form so that isolated left vertices satisfy it without division by
zero.

1. **Parallel repetition preserves smoothness and multiplies projection image sizes**:
   `Cslib.PCP.Encoded.LabelCoverRepetition.isSmooth_pow` shows that `k`-fold parallel repetition
   (`LabelCoverRepetition.pow k g`) keeps smoothness `δ`, and
   `Cslib.PCP.Encoded.LabelCoverRepetition.card_image_pow_ge` shows that a uniform lower bound
   `minImg` on edge image sizes raises to `minImg ^ k`.
2. **Smooth, large-image incidence reduction**: for any parameter `t : ℕ`,
   `Cslib.PCP.Encoded.LabelCoverSmooth.smoothIncidence` groups `(t + 1)`-tuples of edge occurrences
   of a binary CSP `G : Graph (α → α → Bool)` into left vertices with labels
   `Fin (t + 1) → α × α`, and for each coordinate `j : Fin (t + 1)` and endpoint side `s : Bool`
   emits a projection to `(Fin t → α × α) × α` that reveals the remaining `t` pair labels together
   with the repaired `s`-endpoint label of edge `j`.
   `Cslib.PCP.Encoded.LabelCoverSmooth.reduce` falls back to `badGraph a b` (a loopless two-edge
   contradiction of value `1 / 2`) when any edge of `G` has no satisfying pair in `pairs`.

The construction preserves satisfiability (`satisfiable_reduce`), avoids parallel edges on loopless
inputs (`noParallelEdges_reduce`), achieves `1 / (t + 1)`-smoothness (`isSmooth_reduce`), gives
every projection image cardinality at least `(|α| ^ 2) ^ t` (`card_image_reduce_ge`), and retains
unsatisfiability value at least `min (G.unsatVal / 2) (1 / 4)` (`min_half_unsatVal_le_reduce`).

**Scope and attribution.** The `(t + 1)`-tuple `smoothIncidence`, `badGraph`, and `reduce`
construction, together with its smoothness, image-size, and factor-two soundness bounds, is an
original library adaptation to the executable `Graph`, `LabelCoverIncidence`, and
`LabelCoverRepetition` APIs. The references `[Hastad2001]`, `[Raz1998]`, and `[AroraBarak09]`
provide the motivating downstream target (Håstad's Theorem 6.5, perfect-completeness MAX-E3SAT
hardness, tracked in #8364) and parallel-repetition context rather than this specific
construction. Polynomial-time compilation of `reduce` and the downstream hardness reduction are
proved separately.

## Main definitions

* `Cslib.PCP.Encoded.Graph.IsSmooth`: division-free `δ`-smoothness of a Label Cover graph.
* `Cslib.PCP.Encoded.LabelCoverSmooth.badGraph`: loopless two-edge contradiction of value `1 / 2`.
* `Cslib.PCP.Encoded.LabelCoverSmooth.smoothEdge`,
  `Cslib.PCP.Encoded.LabelCoverSmooth.smoothIncidence`,
  `Cslib.PCP.Encoded.LabelCoverSmooth.reduce`: `1 / (t + 1)`-smooth, large-image incidence
  construction from binary CSP to Label Cover.

## Main results

* `Cslib.PCP.Encoded.LabelCoverRepetition.isSmooth_pow`: parallel repetition preserves smoothness.
* `Cslib.PCP.Encoded.LabelCoverRepetition.card_image_pow_ge`: parallel repetition raises edge
  image-size lower bounds to the `k`-th power.
* `Cslib.PCP.Encoded.LabelCoverSmooth.unsatVal_badGraph`: `badGraph a b` has value `1 / 2` when
  `a ≠ b`.
* `Cslib.PCP.Encoded.LabelCoverSmooth.satisfiable_reduce`: perfect completeness.
* `Cslib.PCP.Encoded.LabelCoverSmooth.noParallelEdges_reduce`: loopless inputs give instances
  without parallel edges.
* `Cslib.PCP.Encoded.LabelCoverSmooth.isSmooth_reduce`: unconditional `1 / (t + 1)`-smoothness.
* `Cslib.PCP.Encoded.LabelCoverSmooth.card_image_reduce_ge`: every projection has image size at
  least `(|α| ^ 2) ^ t`.
* `Cslib.PCP.Encoded.LabelCoverSmooth.min_half_unsatVal_le_reduce`: soundness bound
  `min (unsatVal / 2) (1 / 4)`.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
* [R. Raz, *A parallel repetition theorem*][Raz1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 22][AroraBarak09]
-/

public section

namespace Cslib.PCP.Encoded

open Finset
open scoped BigOperators

/-! ### Smooth Label Cover -/

/-- A Label Cover graph `g` is **`δ`-smooth** when for every left vertex `u` and any two distinct
left labels `x₁ ≠ x₂`, the number of edges from `u` on which `x₁` and `x₂` collide is at most `δ`
times the out-degree of `u`. Stated in multiplicative form to avoid division by zero at isolated
left vertices. -/
@[expose] def Graph.IsSmooth {β γ : Type} [DecidableEq γ] (g : Graph (β → γ)) (δ : ℝ) : Prop :=
  ∀ (u : ℕ) (x₁ x₂ : β), x₁ ≠ x₂ →
    ((g.edges.countP fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂) : ℕ) : ℝ) ≤
      δ * (g.edges.countP fun d => decide (d.src = u) : ℕ)

/-- Smoothness is monotone in the collision bound `δ`. -/
theorem Graph.IsSmooth.mono {β γ : Type} [DecidableEq γ] {g : Graph (β → γ)} {δ δ' : ℝ}
    (hg : g.IsSmooth δ) (hδ : δ ≤ δ') : g.IsSmooth δ' :=
  fun u x₁ x₂ hne => (hg u x₁ x₂ hne).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

/-! ### Parallel repetition preserves smoothness and image size -/

namespace LabelCoverRepetition

private theorem countP_tuples_forall {α : Type*} (l : List α) (k : ℕ) (p : Fin k → α → Bool) :
    (tuples k l).countP (fun t => decide (∀ i, p i (t i) = true)) =
      ∏ i : Fin k, l.countP (p i) := by
  rw [countP_tuples, show Finset.univ.filter (fun t : Fin k → Fin l.length =>
      decide (∀ i, p i (l.get (t i)) = true) = true) =
      Fintype.piFinset fun i : Fin k => Finset.univ.filter fun j => p i (l.get j) = true by
    ext t
    simp [Fintype.mem_piFinset], Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, List.get_eq_getElem,
    ← Fin.sum_univ_fun_getElem] using
    List.sum_map_eq_countP (l := l) (f := fun x => if p i x = true then 1 else 0) (fun _ _ => rfl)

/-- **Parallel repetition preserves smoothness**: if `g` is `δ`-smooth, then its `k`-fold parallel
repetition `pow k g` is also `δ`-smooth. -/
theorem isSmooth_pow {β γ : Type} [DecidableEq γ] (k : ℕ) {g : Graph (β → γ)} {δ : ℝ}
    (hg : g.IsSmooth δ) : (pow k g).IsSmooth δ := by
  intro u x₁ x₂ hne
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hne
  by_cases hu : tupleCode k (tupleDecode k u) = u
  · set v := tupleDecode k u
    have hsrc (e : Fin k → Edge (β → γ)) :
        (tupleCode k fun i => (e i).src) = u ↔ ∀ i, (e i).src = v i :=
      ⟨fun h => congrFun (tupleCode_injective k (h.trans hu.symm)),
        fun h => by simp [funext h, v, hu]⟩
    have hprod (y₁ y₂ : Fin k → β) :
        ((pow k g).edges.countP fun d => decide (d.src = u ∧ d.constraint y₁ = d.constraint y₂)) =
          ∏ i : Fin k, g.edges.countP
            fun d => decide (d.src = v i ∧ d.constraint (y₁ i) = d.constraint (y₂ i)) := by
      rw [edges_pow, List.countP_map, ← countP_tuples_forall]
      exact List.countP_congr fun e _ => by
        simp only [Function.comp_apply, decide_eq_true_eq, repEdge, hsrc, funext_iff, forall_and]
    rw [hprod x₁ x₂, show ((pow k g).edges.countP fun d => decide (d.src = u)) =
          ∏ i : Fin k, g.edges.countP fun d => decide (d.src = v i) by simpa using hprod x₁ x₁,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
      Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    have hm := hg (v m₀) (x₁ m₀) (x₂ m₀) hm₀
    exact mul_le_mul hm (Nat.cast_le.2 (Finset.prod_le_prod fun i _ =>
        List.countP_mono_left fun d _ hd => by simp_all))
      (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hm)
  · have hne' : ∀ d ∈ (pow k g).edges, d.src ≠ u := fun d hd h =>
      let ⟨e, _, he⟩ := List.mem_map.mp hd
      hu (by rw [← h, ← he, repEdge, tupleDecode_tupleCode])
    rw [List.countP_eq_zero.mpr fun d hd => by simp [hne' d hd],
      List.countP_eq_zero.mpr fun d hd => by simp [hne' d hd]]
    simp

/-- **Parallel repetition raises projection image-size lower bounds to the `k`-th power**: if every
edge projection of `g` has image of size at least `minImg`, then every edge projection of `pow k g`
has image of size at least `minImg ^ k`. -/
theorem card_image_pow_ge {β γ : Type} [Fintype β] [DecidableEq γ] (k : ℕ)
    {g : Graph (β → γ)} {minImg : ℕ}
    (himg : ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card) :
    ∀ d' ∈ (pow k g).edges, minImg ^ k ≤ (Finset.univ.image d'.constraint).card := by
  intro d' hd'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
  rw [show Finset.univ.image (repEdge e).constraint =
      Fintype.piFinset fun i : Fin k => Finset.univ.image (e i).constraint by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset, repEdge,
      funext_iff, Classical.skolem],
    Fintype.card_piFinset]
  simpa using Finset.prod_le_prod (s := Finset.univ) fun i _ => himg (e i) (mem_tuples.mp he i)

end LabelCoverRepetition

/-! ### Smooth, large-image incidence construction -/

namespace LabelCoverSmooth

open Cslib.Complexity

variable {α : Type}

/-- A loopless two-vertex, two-edge binary CSP gadget forcing `(x₀, x₁)` to equal both `(a, a)`
and `(b, b)`. When `a ≠ b`, it has unsatisfiability value `1 / 2` (`unsatVal_badGraph`). -/
@[expose] def badGraph [DecidableEq α] (a b : α) : Graph (α → α → Bool) :=
  ⟨2, [⟨0, 1, fun x y => decide (x = a ∧ y = a)⟩,
       ⟨0, 1, fun x y => decide (x = b ∧ y = b)⟩]⟩

private theorem isLoopless_badGraph [DecidableEq α] (a b : α) : (badGraph a b).IsLoopless := by
  simp [Graph.IsLoopless, badGraph]

/-- When `a ≠ b`, `badGraph a b` has unsatisfiability value exactly `1 / 2`. -/
theorem unsatVal_badGraph [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ((badGraph a b).toGraph id).unsatVal = 1 / 2 := by
  let : Nonempty α := ⟨a⟩
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun σ => ?_)
  · have h := ((badGraph a b).toGraph id).unsatVal_le fun _ => a
    rw [Graph.unsatFrac_toGraph] at h
    simpa [badGraph, hab] using h
  · rw [Graph.unsatFrac_toGraph, show ((badGraph a b).edges.length : ℝ) = 2 by simp [badGraph]]
    refine div_le_div_of_nonneg_right (Nat.one_le_cast.2 ?_) (by positivity)
    by_cases ha : σ 0 = a <;> simp [badGraph, ha, hab]

/-- One smooth incidence edge for a `(t + 1)`-tuple `e` of indexed source edges, a chosen
coordinate `j : Fin (t + 1)`, and an endpoint selector `s : Bool` (`false` for `src`, `true` for
`dst`). Its projection reveals the remaining `t` pair labels together with the repaired endpoint
label of coordinate `j`. -/
@[expose] def smoothEdge (pairs : List (α × α)) (fallback : α × α) {t : ℕ}
    (e : Fin (t + 1) → Edge (α → α → Bool) × ℕ) (j : Fin (t + 1)) (s : Bool) :
    Edge ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) :=
  ⟨LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2,
   Nat.pair j.val
     (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e (j.succAbove r)).2)
       (if s then (e j).1.dst else (e j).1.src)),
   fun y =>
     (fun r => y (j.succAbove r),
      if s then (LabelCoverIncidence.repair pairs fallback (e j).1.constraint (y j)).2
      else (LabelCoverIncidence.repair pairs fallback (e j).1.constraint (y j)).1)⟩

/-- The `1 / (t + 1)`-smooth, large-image incidence Label Cover graph of a binary CSP `G`. Left
vertices are `(t + 1)`-tuples of indexed edge occurrences of `G`; each left vertex has `2 * (t + 1)`
incident edges, one for each coordinate `j : Fin (t + 1)` and endpoint side `s : Bool`. -/
@[expose] def smoothIncidence (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    Graph ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) :=
  ⟨max (LabelCoverRepetition.tupleCode (t + 1) fun _ => G.edges.length)
      (Nat.pair t
        (Nat.pair (LabelCoverRepetition.tupleCode t fun _ => G.edges.length) G.vertices)) + 1,
   (LabelCoverRepetition.tuples (t + 1) G.edges.zipIdx).flatMap fun e =>
     (List.finRange (t + 1)).flatMap fun j =>
       [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true]⟩

/-- The smooth, large-image incidence reduction from binary CSP to Label Cover: if any edge of `G`
has no satisfying pair in `pairs`, substitute `badGraph a b` before applying `smoothIncidence`;
otherwise apply `smoothIncidence` directly to `G`. -/
@[expose] def reduce [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    Graph ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) :=
  if G.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) then
    smoothIncidence pairs (a, a) t (badGraph a b)
  else
    smoothIncidence pairs (a, a) t G

/-! #### Internal helpers for `smoothIncidence` -/

private theorem length_edges_smoothIncidence (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    (smoothIncidence pairs fallback t G).edges.length =
      G.edges.length ^ (t + 1) * ((t + 1) * 2) := by
  simp [smoothIncidence, List.length_flatMap]

private theorem nodup_tuples {β : Type*} {l : List β} (hl : l.Nodup) :
    ∀ k : ℕ, (LabelCoverRepetition.tuples k l).Nodup
  | 0 => by simp [LabelCoverRepetition.tuples]
  | k + 1 => List.nodup_flatMap.mpr
      ⟨fun _ _ => (nodup_tuples hl k).map fun _ _ h =>
          funext fun j => by simpa using congrFun h j.succ,
       hl.imp fun hne _ hx₁ hx₂ => by
         obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
         obtain ⟨_, _, h⟩ := List.mem_map.mp hx₂
         exact hne (by simpa using (congrFun h 0).symm)⟩

private theorem sum_map_tuples {β : Type*} (l : List β) :
    ∀ (k : ℕ) (f : (Fin k → β) → ℕ),
      ((LabelCoverRepetition.tuples k l).map f).sum =
        ∑ t : Fin k → Fin l.length, f fun i => l.get (t i)
  | 0, f => by
    simp only [LabelCoverRepetition.tuples, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Finset.univ_unique, Finset.sum_singleton]
    exact congrArg f (Subsingleton.elim _ _)
  | k + 1, f => by
    rw [LabelCoverRepetition.tuples]
    simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    rw [← Fin.sum_univ_fun_getElem]
    simp only [Function.comp_apply, List.map_map, sum_map_tuples l k]
    rw [← (Fin.consEquiv fun _ => Fin l.length).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => congrArg f
      (funext fun i => Fin.cases (by simp) (fun _ => by simp) i)

private theorem satisfiable_smoothIncidence [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) {G : Graph (α → α → Bool)} (hG : (G.toGraph id).Satisfiable) :
    ((smoothIncidence pairs fallback t G).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hG
  let pair (idx : ℕ) :=
    (σ (G.edges.getD idx ⟨0, 0, fun _ _ => false⟩).src,
      σ (G.edges.getD idx ⟨0, 0, fun _ _ => false⟩).dst)
  refine (satisfiable_toGraph_projectionEval_iff _).2
    ⟨fun u i => pair (LabelCoverRepetition.tupleDecode (t + 1) u i),
     fun v => (fun r => pair (LabelCoverRepetition.tupleDecode t (Nat.unpair (Nat.unpair v).2).1 r),
       σ (Nat.unpair (Nat.unpair v).2).2),
     fun d hd => ?_⟩
  obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨j, _, hd⟩ := List.mem_flatMap.mp hd
  have hpair (i : Fin (t + 1)) : pair (e i).2 = (σ (e i).1.src, σ (e i).1.dst) := by
    simp [pair, List.getD_eq_getElem?_getD,
      List.mk_mem_zipIdx_iff_getElem?.mp (LabelCoverRepetition.mem_tuples.mp he i)]
  obtain ⟨k, hk⟩ := List.get_of_mem
    (List.fst_mem_of_mem_zipIdx (LabelCoverRepetition.mem_tuples.mp he j))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;>
    simp [smoothEdge, hpair, LabelCoverIncidence.repair_eq pairs fallback
      (R := (e j).1.constraint) (p := (σ (e j).1.src, σ (e j).1.dst)) (hk ▸ hσ k)]

private theorem noParallelEdges_smoothIncidence (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    {G : Graph (α → α → Bool)} (hG : G.IsLoopless) :
    (smoothIncidence pairs fallback t G).NoParallelEdges := by
  rw [Graph.NoParallelEdges, smoothIncidence, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun e he => ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j _ => by
        simpa [smoothEdge] using
          hG _ (List.fst_mem_of_mem_zipIdx (LabelCoverRepetition.mem_tuples.mp he j)),
      (List.nodup_finRange (t + 1)).imp fun hne x hx₁ hx₂ => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
      exact hne (Fin.ext (by simpa [smoothEdge] using congrArg (fun p => (Nat.unpair p.2).1) h))
  · refine (nodup_tuples (List.Nodup.of_map Prod.snd (by simpa using List.nodup_range'))
        (t + 1)).imp_of_mem fun {e₁ e₂} he₁ he₂ hne x hx₁ hx₂ => hne <| funext fun i => ?_
    simp only [List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    have hcode : (LabelCoverRepetition.tupleCode (t + 1) fun i => (e₁ i).2) =
        LabelCoverRepetition.tupleCode (t + 1) fun i => (e₂ i).2 := by
      rcases hx₁ with ⟨_, ⟨_, _, rfl | rfl⟩, rfl⟩ <;> rcases hx₂ with ⟨_, ⟨_, _, rfl | rfl⟩, h⟩ <;>
        exact (congrArg Prod.fst h).symm
    have h2 := congrFun (LabelCoverRepetition.tupleCode_injective (t + 1) hcode) i
    exact Prod.ext (Option.some.inj <|
      (List.mk_mem_zipIdx_iff_getElem?.mp (LabelCoverRepetition.mem_tuples.mp he₁ i)).symm.trans
        (h2 ▸ List.mk_mem_zipIdx_iff_getElem?.mp (LabelCoverRepetition.mem_tuples.mp he₂ i))) h2

private theorem isSmooth_smoothIncidence [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool)) :
    (smoothIncidence pairs fallback t G).IsSmooth (1 / ((t : ℝ) + 1)) := by
  intro u x₁ x₂ hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  rw [one_div_mul_eq_div, le_div_iff₀' (by positivity), ← Nat.cast_one, ← Nat.cast_add,
    ← Nat.cast_mul, Nat.cast_le, smoothIncidence, List.countP_flatMap, List.countP_flatMap,
    ← List.sum_map_mul_left]
  refine List.sum_le_sum fun e _ => ?_
  simp only [Function.comp_apply, List.countP_flatMap, ← Fin.sum_univ_def]
  by_cases hsrc : LabelCoverRepetition.tupleCode (t + 1) (fun i => (e i).2) = u
  · refine (Nat.mul_le_mul_left (t + 1) (m := 2) ?_).trans_eq (by simp [smoothEdge, hsrc])
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ?_) (by simp)]
    · exact List.countP_le_length
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      have hneq (s : Bool) : (smoothEdge pairs fallback e j s).constraint x₁ ≠
          (smoothEdge pairs fallback e j s).constraint x₂ := fun h =>
        hj₀ (by simpa [smoothEdge, hr] using congrFun (congrArg Prod.fst h) r)
      simp [hneq false, hneq true]
  · simp [smoothEdge, hsrc]

private theorem card_image_smoothIncidence_ge [Fintype α] [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool)) :
    ∀ d ∈ (smoothIncidence pairs fallback t G).edges,
      (Fintype.card α ^ 2) ^ t ≤ (Finset.univ.image d.constraint).card := by
  intro d hd
  obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨j, _, hd⟩ := List.mem_flatMap.mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;>
    refine le_trans ?_ (Finset.card_image_le (f := Prod.fst))
  all_goals
    rw [Finset.image_image, Finset.image_univ_of_surjective fun z : Fin t → α × α =>
      ⟨j.insertNth fallback z, funext fun r => by simp [smoothEdge]⟩]
    simp [sq]

private theorem countP_smoothIncidence_eq (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    (G : Graph (α → α → Bool))
    (Q : Edge ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) → Bool) :
    (smoothIncidence pairs fallback t G).edges.countP Q =
      ∑ j : Fin (t + 1), ∑ idx' : Fin t → Fin G.edges.zipIdx.length,
        (G.edges.zipIdx.map fun x =>
          [smoothEdge pairs fallback
              (j.insertNth x fun r => G.edges.zipIdx.get (idx' r)) j false,
           smoothEdge pairs fallback
              (j.insertNth x fun r => G.edges.zipIdx.get (idx' r)) j true].countP Q).sum := by
  rw [smoothIncidence, List.countP_flatMap, sum_map_tuples]
  simp only [Function.comp_apply, List.countP_flatMap, ← Fin.sum_univ_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Fin.insertNthEquiv (fun _ => Fin G.edges.zipIdx.length) j).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (fun i => G.edges.zipIdx.get
      ((Fin.insertNthEquiv (fun _ => Fin G.edges.zipIdx.length) j) (p, idx') i)) =
      j.insertNth (G.edges.zipIdx.get p) fun r => G.edges.zipIdx.get (idx' r) from
    Fin.eq_insertNth_iff.mpr ⟨by simp, funext fun _ => by simp [Fin.removeNth]⟩]
  rfl

private theorem count_violations_le_smoothSlice [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) {t : ℕ} (G : Graph (α → α → Bool))
    (hR : ∀ d ∈ G.edges, ∀ p,
      d.constraint (LabelCoverIncidence.repair pairs fallback d.constraint p).1
        (LabelCoverIncidence.repair pairs fallback d.constraint p).2 = true)
    (τ : ℕ → (Fin (t + 1) → α × α) × ((Fin t → α × α) × α))
    (j : Fin (t + 1)) (e' : Fin t → Edge (α → α → Bool) × ℕ) :
    G.edges.countP (fun d => !d.constraint
        (τ (Nat.pair j.val
          (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e' r).2) d.src))).2.2
        (τ (Nat.pair j.val
          (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e' r).2) d.dst))).2.2) ≤
      (G.edges.zipIdx.map fun x =>
        [smoothEdge pairs fallback (j.insertNth x e') j false,
         smoothEdge pairs fallback (j.insertNth x e') j true].countP
          (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst))).sum := by
  let σ (v : ℕ) : α :=
    (τ (Nat.pair j.val (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e' r).2) v))).2.2
  conv_lhs => rw [← List.zipIdx_map_fst (l := G.edges) (i := 0), List.countP_map]
  refine List.countP_le_sum_map fun x hx hbad => ?_
  let e := j.insertNth (α := fun _ => Edge (α → α → Bool) × ℕ) x e'
  let q := LabelCoverIncidence.repair pairs fallback x.1.constraint
    ((τ (LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2)).1 j)
  by_cases h₁ : q.1 = σ x.1.src <;> by_cases h₂ : q.2 = σ x.1.dst
  · exact absurd (h₁ ▸ h₂ ▸ hR x.1 (List.fst_mem_of_mem_zipIdx hx) _) (by simpa [σ] using hbad)
  all_goals
    refine List.countP_pos_iff.mpr ⟨smoothEdge pairs fallback e j (decide (q.1 = σ x.1.src)),
      by simp [e, h₁], by
        simp only [projectionEval, Bool.not_eq_true', decide_eq_false_iff_not]
        exact fun h => absurd (by simpa [smoothEdge, e, q, σ, h₁] using congrArg Prod.snd h)
          (by first | exact h₁ | exact h₂)⟩

private theorem half_unsatVal_le_smoothIncidence [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool))
    (hR : ∀ d ∈ G.edges, ∀ p,
      d.constraint (LabelCoverIncidence.repair pairs fallback d.constraint p).1
        (LabelCoverIncidence.repair pairs fallback d.constraint p).2 = true) :
    (G.toGraph id).unsatVal / 2 ≤
      ((smoothIncidence pairs fallback t G).toGraph projectionEval).unsatVal := by
  let : Nonempty α := ⟨fallback.1⟩
  rcases eq_or_ne G.edges [] with hnil | hne
  · have : IsEmpty (Fin G.edges.length) := ⟨fun i => by simpa [hnil] using i.isLt⟩
    rw [(G.toGraph id).unsatVal_of_isEmpty, zero_div]
    exact ((smoothIncidence pairs fallback t G).toGraph projectionEval).unsatVal_nonneg
  have hm : 0 < G.edges.length := List.length_pos_iff.mpr hne
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
  rw [Graph.unsatFrac_toGraph, length_edges_smoothIncidence,
    le_div_iff₀ (Nat.cast_pos.2 (by positivity)), countP_smoothIncidence_eq]
  simp only [Nat.cast_sum]
  calc (G.toGraph id).unsatVal / 2 * ((G.edges.length ^ (t + 1) * ((t + 1) * 2) : ℕ) : ℝ)
      = ∑ _j : Fin (t + 1), ∑ _idx' : Fin t → Fin G.edges.zipIdx.length,
          (G.edges.length : ℝ) * (G.toGraph id).unsatVal := by
        simp [Finset.sum_const, List.length_zipIdx]
        ring
    _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun idx' _ =>
        ((le_div_iff₀' (Nat.cast_pos.2 hm)).mp (by
          simpa only [Graph.unsatFrac_toGraph, id_eq] using (G.toGraph id).unsatVal_le fun v =>
            (τ (Nat.pair j.val (Nat.pair (LabelCoverRepetition.tupleCode t fun r =>
              (G.edges.zipIdx.get (idx' r)).2) v))).2.2)).trans
          (Nat.cast_le.mpr (count_violations_le_smoothSlice pairs fallback G hR τ j
            fun r => G.edges.zipIdx.get (idx' r)))

/-! #### Main theorems for `reduce` -/

/-- **Perfect completeness of the smooth incidence reduction**: every satisfiable binary CSP maps
to a satisfiable Label Cover instance, provided `pairs` enumerates all pairs of symbols. -/
theorem satisfiable_reduce [DecidableEq α] (pairs : List (α × α)) (hpairs : ∀ p, p ∈ pairs)
    (a b : α) (t : ℕ) {G : Graph (α → α → Bool)} (hG : (G.toGraph id).Satisfiable) :
    ((reduce pairs a b t G).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hG
  rw [reduce, List.any_eq_false.mpr fun d hd => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hd
    simpa using ⟨σ (G.edges.get i).src, σ (G.edges.get i).dst, hpairs _, hσ i⟩]
  exact satisfiable_smoothIncidence pairs (a, a) t ⟨σ, hσ⟩

/-- **The smooth incidence reduction of a loopless binary CSP has no parallel edges**, including on
the `badGraph` fallback branch. -/
theorem noParallelEdges_reduce [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    {G : Graph (α → α → Bool)} (hG : G.IsLoopless) :
    (reduce pairs a b t G).NoParallelEdges := by
  unfold reduce
  split
  · exact noParallelEdges_smoothIncidence pairs (a, a) t (isLoopless_badGraph a b)
  · exact noParallelEdges_smoothIncidence pairs (a, a) t hG

/-- **Unconditional `1 / (t + 1)`-smoothness**: every output of `reduce` is `1 / (t + 1)`-smooth. -/
theorem isSmooth_reduce [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    (reduce pairs a b t G).IsSmooth (1 / ((t : ℝ) + 1)) := by
  unfold reduce
  split <;> exact isSmooth_smoothIncidence pairs (a, a) t _

/-- **Large projection images**: every edge projection of `reduce pairs a b t G` has image
cardinality at least `(|α| ^ 2) ^ t`. -/
theorem card_image_reduce_ge [Fintype α] [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    ∀ d ∈ (reduce pairs a b t G).edges,
      (Fintype.card α ^ 2) ^ t ≤ (Finset.univ.image d.constraint).card := by
  unfold reduce
  split <;> exact card_image_smoothIncidence_ge pairs (a, a) t _

/-- **Soundness of the smooth incidence reduction**: when `a ≠ b` and `(b, b) ∈ pairs`, the
unsatisfiability value of `reduce pairs a b t G` is at least `min (G.unsatVal / 2) (1 / 4)`. -/
theorem min_half_unsatVal_le_reduce [DecidableEq α] (pairs : List (α × α)) (a b : α)
    (hbb : (b, b) ∈ pairs) (hab : a ≠ b) (t : ℕ) (G : Graph (α → α → Bool)) :
    min ((G.toGraph id).unsatVal / 2) (1 / 4) ≤
      ((reduce pairs a b t G).toGraph projectionEval).unsatVal := by
  by_cases hnone : G.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) = true
  · rw [reduce, ite_eq_left hnone]
    have h := half_unsatVal_le_smoothIncidence pairs (a, a) t (badGraph a b) fun d hd p => by
      simp only [badGraph, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rcases h : pairs.find? (fun q => decide (q.1 = a ∧ q.2 = a)) with _ | q
        · simp only [LabelCoverIncidence.repair, h, Option.getD_none]
          split_ifs <;> simp_all
        · have hq := List.find?_some h
          simp only [LabelCoverIncidence.repair, h, Option.getD_some]
          split_ifs <;> simp_all
      · exact LabelCoverIncidence.satisfies_repair pairs (a, a)
          (List.any_eq_true.mpr ⟨(b, b), hbb, by simp⟩) p
    linarith [unsatVal_badGraph a b hab, min_le_right ((G.toGraph id).unsatVal / 2) (1 / 4)]
  · rw [reduce, ite_eq_right hnone]
    exact (min_le_left _ _).trans (half_unsatVal_le_smoothIncidence pairs (a, a) t G fun d hd =>
      LabelCoverIncidence.satisfies_repair pairs (a, a) (by
        simpa using List.any_eq_false.mp (Bool.eq_false_iff.mpr hnone) d hd))

/-! #### Concrete boundary and non-vacuity checks -/

private example :
    ¬ ({ vertices := 1, edges := [⟨0, 0, fun _ : Bool => false⟩] } :
      Graph (Bool → Bool)).IsSmooth (1 / 2) := by
  intro h
  have hcoll : ((1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((1 : ℕ) : ℝ) := h 0 false true (by decide)
  norm_num at hcoll

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let H := reduce pairs false true 1 (badGraph false true)
    H.IsSmooth (1 / 2) ∧ H.NoParallelEdges ∧
      (∀ d ∈ H.edges, 4 ≤ (Finset.univ.image d.constraint).card) ∧
      (1 / 4 : ℝ) ≤ (H.toGraph projectionEval).unsatVal := by
  refine ⟨?_, noParallelEdges_reduce _ false true 1 (isLoopless_badGraph false true), ?_, ?_⟩
  · have h := isSmooth_reduce
      [(false, false), (false, true), (true, false), (true, true)] false true 1
      (badGraph false true)
    norm_num at h
    exact h
  · simpa using card_image_reduce_ge
      [(false, false), (false, true), (true, false), (true, true)] false true 1
      (badGraph false true)
  · have h := min_half_unsatVal_le_reduce
      [(false, false), (false, true), (true, false), (true, true)] false true (by simp)
      (by decide) 1 (badGraph false true)
    rw [unsatVal_badGraph false true (by decide)] at h
    norm_num at h
    exact h

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let H := LabelCoverRepetition.pow 2 (reduce pairs false true 1 (badGraph false true))
    H.IsSmooth (1 / 2) ∧ ∀ d ∈ H.edges, 16 ≤ (Finset.univ.image d.constraint).card := by
  refine ⟨LabelCoverRepetition.isSmooth_pow 2 ?_, ?_⟩
  · have h := isSmooth_reduce
      [(false, false), (false, true), (true, false), (true, true)] false true 1
      (badGraph false true)
    norm_num at h
    exact h
  · have h := LabelCoverRepetition.card_image_pow_ge 2 (minImg := 4) (by
      simpa using card_image_reduce_ge
        [(false, false), (false, true), (true, false), (true, true)] false true 1
        (badGraph false true))
    simpa using h

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let G : Graph (Bool → Bool → Bool) := ⟨0, []⟩
    ((reduce pairs false true 1 G).toGraph projectionEval).Satisfiable ∧
      (reduce pairs false true 1 G).NoParallelEdges :=
  ⟨satisfiable_reduce _ (by rintro ⟨_ | _, _ | _⟩ <;> simp) false true 1
      ⟨fun _ => false, fun i => i.elim0⟩,
   noParallelEdges_reduce _ false true 1 (Graph.isLoopless_of_edges_eq_nil rfl)⟩

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let loopGraph : Graph (Bool → Bool → Bool) := ⟨1, [⟨0, 0, fun _ _ => true⟩]⟩
    ¬ (reduce pairs false true 0 loopGraph).NoParallelEdges := by
  decide

end LabelCoverSmooth

end Cslib.PCP.Encoded
