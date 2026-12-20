/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Gadget

/-!
# Correctness of the Circle-Graph `[1, 2]`-Domination Gadget Reduction

Intermediate step toward Theorem 2 (`NP`-completeness of `[1, 2]`-domination on circle graphs) of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (§3, pp. 18–22), not Theorem 2
itself. This module proves the two combinatorial correctness directions (after §3, Lemmas 12–13)
for the circle-graph gadget construction `reductionGraph φ` and bound
`reductionBound φ = 7 * m + 2 * t` on `CNF.IsExactThreeDistinct` formulas `φ` (`m = φ.length`
clauses, `t = repetitionCount φ` variable repetitions):

* **Forward completeness (`sat_imp_dom`, after §3 Lemma 12, pp. 21–22):** any satisfying
  assignment of `φ` yields a `[1, 2]`-dominating set `D`
  (`IsOneTwoDominatingSet (reductionGraph φ) D`) of size *exactly* `reductionBound φ` (hence at
  most `reductionBound φ`).
* **Reverse soundness (`dom_imp_sat`, after §3 Lemma 13, p. 22):** any `[1, 2]`-dominating set `D`
  of `reductionGraph φ` with `D.card ≤ reductionBound φ` yields a satisfying assignment of `φ`.
  In an isolated all-false clause gadget, a size-7 `[1, 2]`-dominating set may use one chord of
  `a_j^2` (`7` or `8`); `dom_allFalse_isolated` shows that any incoming or outgoing consistency
  chord attached to the false slot of literal 2 would then acquire three selected neighbors
  (`s_e`, `f_j^2`, and that `a_j^2` chord), so literal 2's variable occurs uniquely in `φ` and can
  be flipped independently to satisfy clause `j`.

**Scope and model boundary.** This module formalizes only the combinatorial reduction correctness
step (after §3, Lemmas 12–13, pp. 21–22) on `CNF ℕ` and `Graph`, not Theorem 2 (`NP`-completeness)
itself. It makes no claim about bit-string encodings, Turing-machine `ComputableInPolyTime`, or
`NP` membership; the separate encoded Theorem 2 direction is recorded in `roadmap/complexity.md`
under *Circle-graph `[1, 2]`-domination NP-completeness*.

## Main results

* `Cslib.Complexity.CircleOneTwoDomination.sat_imp_dom`: forward completeness step toward Theorem 2
  (after §3, Lemma 12).
* `Cslib.Complexity.CircleOneTwoDomination.dom_imp_sat`: reverse soundness step toward Theorem 2
  (after §3, Lemma 13).

## References

* [M. Alambardar Meybodi and A. Poureidi, *On $[1, 2]$-Domination in Interval and Circle Graphs*,
  DMTCS 26:3 #6 (2024)][AlambardarMeybodiPoureidi2024], §3, Theorem 2 and Lemmas 12–13 (pp. 18–22).
-/

public section

namespace Cslib.Complexity.CircleOneTwoDomination

open Cslib.Logic.PL Cslib.Complexity

/-! ### 1. Shared Clause-Bucket and Neighbor Helpers -/

private def connCenters (φ : CNF ℕ) : Finset ℕ :=
  ((Finset.range (3 * φ.length)).filter fun idx ↦ (nextOcc φ idx).isSome).biUnion fun idx ↦
    {34 * φ.length + 5 * (2 * idx + 0) + 1, 34 * φ.length + 5 * (2 * idx + 1) + 1}

private lemma card_connCenters (φ : CNF ℕ) :
    (connCenters φ).card = 2 * repetitionCount φ := by
  rw [connCenters, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun _ _ ↦ Finset.card_pair (by omega), Finset.sum_const,
      smul_eq_mul, repetitionCount_eq_card_filter, mul_comm]
  · intro i1 _ i2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    omega

private def clauseLift (j : ℕ) (S : Finset (Fin 34)) : Finset ℕ :=
  S.image fun g : Fin 34 ↦ 34 * j + g.val

private lemma mem_clauseLift {j : ℕ} {g : Fin 34} {S : Finset (Fin 34)} :
    34 * j + g.val ∈ clauseLift j S ↔ g ∈ S := by
  simp only [clauseLift, Finset.mem_image]
  exact ⟨fun ⟨g', hg', h⟩ ↦ (show g' = g from Fin.ext (by omega)) ▸ hg', fun h ↦ ⟨g, h, rfl⟩⟩

private lemma clauseLift_div {j x : ℕ} {S : Finset (Fin 34)} (hx : x ∈ clauseLift j S) :
    x / 34 = j ∧ x < 34 * (j + 1) := by
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨by omega, by omega⟩

private lemma card_clauseLift (j : ℕ) (S : Finset (Fin 34)) : (clauseLift j S).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (by omega)

private lemma mem_connCenters_iff {φ : CNF ℕ} {x : ℕ} :
    x ∈ connCenters φ ↔ ∃ idx < 3 * φ.length, (nextOcc φ idx).isSome ∧
      ∃ b < 2, x = 34 * φ.length + 5 * (2 * idx + b) + 1 := by
  simp only [connCenters, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨idx, ⟨hidx, hn⟩, h⟩ ↦ ⟨idx, hidx, hn, ?_⟩, ?_⟩
  · rcases h with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · rintro ⟨idx, hidx, hn, b, hb, rfl⟩
    exact ⟨idx, ⟨hidx, hn⟩, by omega⟩

/-! A candidate dominating set is a union of per-clause buckets `S j` (each inside clause gadget
`j`, i.e. `∀ x ∈ S j, x / 34 = j`) and the claw centers `connCenters φ`. -/

private lemma mem_buckets_clause {φ : CNF ℕ} {S : ℕ → Finset ℕ} (hS : ∀ j, ∀ x ∈ S j, x / 34 = j)
    {j : ℕ} (hj : j < φ.length) (g : Fin 34) :
    34 * j + g.val ∈ (Finset.range φ.length).biUnion S ∪ connCenters φ ↔
      34 * j + g.val ∈ S j := by
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, mem_connCenters_iff]
  refine ⟨?_, fun hx ↦ Or.inl ⟨j, hj, hx⟩⟩
  rintro (⟨j', _, hx⟩ | ⟨_, _, _, _, _, h⟩)
  · exact (show j' = j by grind [hS j' _ hx]) ▸ hx
  · omega

private lemma mem_buckets_conn {φ : CNF ℕ} {S : ℕ → Finset ℕ} (hS : ∀ j, ∀ x ∈ S j, x / 34 = j)
    {idx b q : ℕ} (hidx : idx < 3 * φ.length) (hn : (nextOcc φ idx).isSome) (hb : b < 2)
    (hq : q < 5) :
    34 * φ.length + 5 * (2 * idx + b) + q ∈ (Finset.range φ.length).biUnion S ∪ connCenters φ ↔
      q = 1 := by
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, mem_connCenters_iff]
  refine ⟨?_, fun hq1 ↦ Or.inr ⟨idx, hidx, hn, b, hb, by rw [hq1]⟩⟩
  rintro (⟨j, hj, hx⟩ | ⟨_, _, _, _, _, h⟩)
  · grind [hS j _ hx]
  · omega

private lemma card_buckets_union_connCenters {φ : CNF ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ j, ∀ x ∈ S j, x / 34 = j) :
    ((Finset.range φ.length).biUnion S ∪ connCenters φ).card =
      ∑ j ∈ Finset.range φ.length, (S j).card + 2 * repetitionCount φ := by
  rw [Finset.card_union_of_disjoint, Finset.card_biUnion, card_connCenters]
  · exact fun j1 _ j2 _ hne ↦
      Finset.disjoint_left.mpr fun x h1 h2 ↦ hne ((hS j1 x h1).symm.trans (hS j2 x h2))
  · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨_, _, _, _, _, rfl⟩ := mem_connCenters_iff.mp hx2
    grind [hS j _ hx, Finset.mem_range.mp hj]

/-- Truth (`fl = true`) or falsity vertex of literal occurrence `k % 3` inside its clause gadget. -/
private def litFin (k : ℕ) (fl : Bool) : Fin 34 :=
  ⟨6 * (k % 3) + if fl then 0 else 5, by split <;> omega⟩

/-- Truth (`fl = true`) or falsity vertex of literal occurrence `k` in `reductionGraph φ`. -/
private def litVertex (k : ℕ) (fl : Bool) : ℕ :=
  34 * (k / 3) + (litFin k fl).val

private lemma litVertex_bounds (k : ℕ) (fl : Bool) :
    34 * (k / 3) + 6 * (k % 3) ≤ litVertex k fl ∧
      litVertex k fl ≤ 34 * (k / 3) + 6 * (k % 3) + 5 := by
  simp only [litVertex, litFin]
  split <;> omega

private def blitFin (r : Fin 3) : Finset (Fin 34) :=
  {⟨6 * r.val, by omega⟩, ⟨6 * r.val + 3, by omega⟩,
   ⟨6 * r.val + 4, by omega⟩, ⟨6 * r.val + 5, by omega⟩}

private def b5List : List (Fin 34) :=
  [1, 2, 7, 8, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29]

private def bclauseFin : Finset (Fin 34) :=
  blitFin 0 ∪ blitFin 1 ∪ blitFin 2 ∪ {21, 30} ∪ b5List.toFinset

/-- Clause-gadget vertices that are neither literal `t`/`f` slots nor `a`-chords. -/
private def isNonSlot (g : Fin 34) : Bool :=
  18 ≤ g.val || g.val % 6 == 3 || g.val % 6 == 4

/-- A clause-gadget neighbor of the connection chord `e` at `(idx, b)` that is not an `a`-vertex
is one of the two literal endpoints of `e`. -/
private theorem conn_clause_nbr {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {j idx idx' b : ℕ} (hj : j < φ.length) (hidx : idx < 3 * φ.length)
    (hnext : nextOcc φ idx = some idx') (hb : b < 2) {g : Fin 34}
    (hno_a : ∀ (s : Fin 3) (q : Fin 2), g ≠ ⟨6 * s.val + 1 + q.val, by omega⟩)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * φ.length + 5 * (2 * idx + b) + 0)
      (34 * j + g.val)) :
    34 * j + g.val = litVertex idx (decide (b = 0)) ∨
      34 * j + g.val = litVertex idx' (if decide ((literalAt φ idx).2 = (literalAt φ idx').2)
        then !decide (b = 0) else decide (b = 0)) := by
  rcases (adj_conn_clause_iff hφ hidx hnext hb hj g).mp hadj with
    ⟨rfl, h | ⟨s, _, h | h⟩⟩ | ⟨rfl, h | ⟨s, _, h | h⟩⟩ <;>
    (first | exact Or.inl (by rw [h]; rfl) | exact Or.inr (by rw [h]; rfl)
           | exact absurd (Fin.ext h) (hno_a s 0) | exact absurd (Fin.ext h) (hno_a s 1))

private theorem clause_neighbor_of_not_conn {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {j : ℕ} (hj : j < φ.length) (g : Fin 34) {u : ℕ} (hu : u ∈ redVertices φ)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * j + g.val) u)
    (hno_e : ∀ iu < 3 * φ.length, (nextOcc φ iu).isSome → ∀ bu < 2,
      u = 34 * φ.length + 5 * (2 * iu + bu) + 0 → False) :
    ∃ g' : Fin 34, u = 34 * j + g'.val ∧ clauseAdj g g' = true := by
  rcases mem_redVertices_iff.mp hu with hu_cl | ⟨iu, hiu, hnu, bu, hbu, qu, hqu, rfl⟩
  · let g' : Fin 34 := ⟨u % 34, Nat.mod_lt _ (by decide)⟩
    have hu_eq : u = 34 * (u / 34) + g'.val := by dsimp [g']; omega
    have hcc := (adj_clause_clause hj (by omega) g g'
      (hu_eq ▸ (reductionGraph φ).toSimpleGraph.ne_of_adj hadj)).mp (hu_eq ▸ hadj)
    exact ⟨g', by omega, hcc.2⟩
  · exfalso
    rcases Nat.eq_zero_or_pos qu with rfl | hqu1
    · exact hno_e iu hiu hnu bu hbu rfl
    · have hclaw := (claw_adj_iff hφ hiu hnu hbu hqu1 hqu
        (mem_redVertices_iff.mpr (Or.inl (by omega)))).mp hadj
      split_ifs at hclaw <;> omega

private theorem clause_neighbor_of_non_slot {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {j : ℕ} (hj : j < φ.length) {g : Fin 34} (hns : isNonSlot g = true)
    {u : ℕ} (hu : u ∈ redVertices φ)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * j + g.val) u) :
    ∃ g' : Fin 34, u = 34 * j + g'.val ∧ clauseAdj g g' = true := by
  refine clause_neighbor_of_not_conn hφ hj g hu hadj fun iu hiu hnu bu hbu heq ↦ ?_
  obtain ⟨iu', hnu_eq⟩ := Option.isSome_iff_exists.mp hnu
  simp only [isNonSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hns
  have hslot {k : ℕ} {fl : Bool} (h : 34 * j + g.val = litVertex k fl) : False := by
    cases fl <;> simp only [litVertex, litFin, Bool.false_eq_true, ↓reduceIte] at h <;> grind
  rcases conn_clause_nbr hφ hj hiu hnu_eq hbu
      (fun s q h ↦ absurd (congrArg Fin.val h) (by dsimp; omega))
      (heq ▸ hadj).symm with h | h <;> exact hslot h

private theorem card_clause_neighbors_eq {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD_sub : ∀ v ∈ D, v ∈ redVertices φ)
    (he_not_D : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * φ.length + 5 * (2 * idx + b) + 0 ∉ D)
    {j : ℕ} (hj : j < φ.length) {L : List (Fin 34)} (hL_nodup : L.Nodup)
    (hL_iff : ∀ g : Fin 34, 34 * j + g.val ∈ D ↔ g ∈ L) (v : Fin 34) :
    letI := Classical.propDecidable
    (D.filter ((reductionGraph φ).toSimpleGraph.Adj (34 * j + v.val))).card =
      (L.filter (clauseAdj v)).length := by
  classical
  have heq : D.filter ((reductionGraph φ).toSimpleGraph.Adj (34 * j + v.val)) =
      clauseLift j (L.filter (clauseAdj v)).toFinset := by
    ext u
    simp only [Finset.mem_filter, clauseLift, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    refine ⟨fun ⟨huD, hadj⟩ ↦ ?_, fun ⟨g, ⟨hgL, hca⟩, h⟩ ↦ h ▸ ⟨(hL_iff g).mpr hgL, ?_⟩⟩
    · obtain ⟨g, rfl, hca⟩ := clause_neighbor_of_not_conn hφ hj v (hD_sub u huD) hadj
        fun iu hiu hnu bu hbu heq ↦ he_not_D iu hiu hnu bu hbu (heq ▸ huD)
      exact ⟨g, ⟨(hL_iff g).mp huD, hca⟩, rfl⟩
    · have hvg : v ≠ g := fun h ↦ Bool.false_ne_true
        (((congrArg (clauseAdj · g) h).trans (clauseAdj_irrefl g)).symm.trans hca)
      exact (adj_clause_clause hj hj v g (by grind [Fin.val_ne_of_ne hvg])).mpr ⟨rfl, hca⟩
  rw [heq, card_clauseLift, List.toFinset_card_of_nodup (hL_nodup.filter _)]

private theorem claw_center_mem_of_leaves {G : Graph} {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet G D) {c : ℕ} (hc : c ∈ G.vertices) {l : Fin 3 → ℕ}
    (hinj : Function.Injective l) (hlv : ∀ i, l i ∈ G.vertices)
    (hadj_c : ∀ i, G.toSimpleGraph.Adj c (l i))
    (honly : ∀ i, ∀ u ∈ G.vertices, G.toSimpleGraph.Adj (l i) u → u = c) :
    c ∈ D := by
  classical
  obtain ⟨hD_sub, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph G D).mp hD
  by_contra hnot
  have hsub : Finset.univ.image l ⊆ D.filter (G.toSimpleGraph.Adj c) := by
    intro _ hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨by_contra fun hlnot ↦ ?_, hadj_c i⟩
    obtain ⟨u, hu⟩ := Finset.one_le_card.mp (hD_dom (l i) (hlv i) hlnot).1
    obtain ⟨huD, huadj⟩ := Finset.mem_filter.mp hu
    exact hnot (honly i u (hD_sub u huD) huadj ▸ huD)
  have hcard := (Finset.card_le_card hsub).trans (hD_dom c hc hnot).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  omega

private theorem clause_claw_center_mem {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    {j : ℕ} (hj : j < φ.length) {c : Fin 34} {lf : Fin 3 → Fin 34}
    (hinj : Function.Injective lf)
    (honly : ∀ i (g : Fin 34), clauseAdj (lf i) g = true ↔ g = c)
    (hns : ∀ i, isNonSlot (lf i) = true) :
    34 * j + c.val ∈ D :=
  claw_center_mem_of_leaves hD (l := fun i ↦ 34 * j + (lf i).val)
    (mem_redVertices_iff.mpr (Or.inl (by omega)))
    (fun _ _ h ↦ hinj (Fin.ext (by dsimp only at h; omega)))
    (fun i ↦ mem_redVertices_iff.mpr (Or.inl (by omega)))
    (fun i ↦ by
      have hne : lf i ≠ c := fun h ↦ Bool.false_ne_true
        (((congrArg (clauseAdj · c) h).trans (clauseAdj_irrefl c)).symm.trans ((honly i c).mpr rfl))
      exact ((adj_clause_clause hj hj (lf i) c (by grind [Fin.val_ne_of_ne hne])).mpr
        ⟨rfl, (honly i c).mpr rfl⟩).symm)
    (fun i u hu hadj ↦ by
      obtain ⟨g', rfl, hca⟩ := clause_neighbor_of_non_slot hφ hj (hns i) hu hadj
      rw [(honly i g').mp hca])

private theorem claw_centers_mem {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD : IsOneTwoDominatingSet (reductionGraph φ) D) :
    (∀ j < φ.length, 34 * j + 21 ∈ D) ∧
    (∀ j < φ.length, 34 * j + 30 ∈ D) ∧
    (∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * φ.length + 5 * (2 * idx + b) + 1 ∈ D) := by
  let m := φ.length
  refine ⟨fun j hj ↦ clause_claw_center_mem hφ hD hj (c := 21) (lf := ![18, 19, 20])
      (by decide) (fun i ↦ clause_c_leaves_only.1 _ (by revert i; decide)) (by decide),
    fun j hj ↦ clause_claw_center_mem hφ hD hj (c := 30) (lf := ![31, 32, 33])
      (by decide) (fun i ↦ clause_c_leaves_only.2 _ (by revert i; decide)) (by decide),
    fun idx hidx hnext b hb ↦ ?_⟩
  have hmem_v (q : ℕ) (hq : q < 5) : 34 * m + 5 * (2 * idx + b) + q ∈ redVertices φ :=
    mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, hnext, b, hb, q, hq, rfl⟩)
  exact claw_center_mem_of_leaves hD (l := fun i : Fin 3 ↦ 34 * m + 5 * (2 * idx + b) + (i.val + 2))
    (hmem_v 1 (by decide)) (fun _ _ h ↦ Fin.ext (by dsimp only at h; omega))
    (fun i ↦ hmem_v (i.val + 2) (by omega))
    (fun i ↦ (claw_adj_iff hφ hidx hnext hb (by omega) (by omega) (hmem_v 1 (by decide))).mpr
      (by simp [show i.val + 2 ≠ 1 by omega, m]))
    (fun i u hu hadj ↦ by
      simpa [show i.val + 2 ≠ 1 by omega, m] using
        (claw_adj_iff hφ hidx hnext hb (by omega) (by omega) hu).mp hadj.symm)

private theorem nextOcc_max_prev_eq {φ : CNF ℕ} {target : ℕ} (htarget : target < 3 * φ.length)
    (hSne : ((Finset.range target).filter fun p ↦
      (literalAt φ p).1 = (literalAt φ target).1).Nonempty) :
    nextOcc φ (((Finset.range target).filter fun p ↦
      (literalAt φ p).1 = (literalAt φ target).1).max' hSne) = some target := by
  set S := (Finset.range target).filter fun p ↦ (literalAt φ p).1 = (literalAt φ target).1
  have hpm := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hpm
  rw [nextOcc, List.find?_range_eq_some]
  refine ⟨by simp [hpm.1, hpm.2], List.mem_range.mpr htarget, fun mid hmid ↦ ?_⟩
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  exact (le_or_gt mid (S.max' hSne)).imp_right fun hgt heq ↦
    hgt.not_ge (Finset.le_max' S mid
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmid, heq.trans hpm.2⟩))

/-! ### 2. Forward Completeness -/

/-- Intermediate step toward Theorem 2 of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (after §3, Lemma 12, pp. 21–22),
not Theorem 2 (`NP`-completeness) itself: if `φ` is a satisfiable exact-three distinct-variable
formula, then `reductionGraph φ` admits a `[1, 2]`-dominating set of size *exactly*
`reductionBound φ = 7 * φ.length + 2 * repetitionCount φ`. Combinatorial model only; makes no
claim about encodings, polynomial-time computability, or `NP` membership. -/
theorem sat_imp_dom {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) (hsat : φ.Satisfiable) :
    ∃ D : Finset ℕ, IsOneTwoDominatingSet (reductionGraph φ) D ∧
      D.card = reductionBound φ := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let m := φ.length
  let G := (reductionGraph φ).toSimpleGraph
  let evalIdx (idx : ℕ) : Bool := Literal.eval σ (literalAt φ idx)
  let cList (j : ℕ) : List (Fin 34) :=
    clauseDomList (evalIdx (3 * j)) (evalIdx (3 * j + 1)) (evalIdx (3 * j + 2))
  let D := (Finset.range m).biUnion (fun j ↦ clauseLift j (cList j).toFinset) ∪ connCenters φ
  have hS : ∀ j, ∀ x ∈ clauseLift j (cList j).toFinset, x / 34 = j :=
    fun _ _ hx ↦ (clauseLift_div hx).1
  have hcl_sat (j : ℕ) (hj : j < m) : evalIdx (3 * j) = true ∨ evalIdx (3 * j + 1) = true ∨
      evalIdx (3 * j + 2) = true := by
    obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff σ (φ[j])).mp
      ((CNF.eval_eq_true_iff σ φ).mp hσ (φ[j]) (List.getElem_mem hj))
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hl
    have := (hφ (φ[j]) (List.getElem_mem hj)).1
    have hev : evalIdx (3 * j + r) = true := by
      simp [evalIdx, literalAt_getElem φ hj (by omega) hr, hlv]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp_all
  have hclause_mem_D (j : ℕ) (hj : j < m) (g : Fin 34) : 34 * j + g.val ∈ D ↔ g ∈ cList j :=
    (mem_buckets_clause hS hj g).trans (mem_clauseLift.trans List.mem_toFinset)
  have hconn_mem_D := @mem_buckets_conn φ _ hS
  have hD_sub : ∀ v ∈ D, v ∈ redVertices φ := fun v hv ↦
    (Finset.mem_union.mp hv).elim
      (fun hv ↦ match Finset.mem_biUnion.mp hv with
        | ⟨j, hj, hx⟩ => mem_redVertices_iff.mpr
            (Or.inl (by grind [(clauseLift_div hx).2, Finset.mem_range.mp hj])))
      (fun hv ↦ match mem_connCenters_iff.mp hv with
        | ⟨idx, hidx, hn, b, hb, heq⟩ => heq.symm ▸ mem_redVertices_iff.mpr
            (Or.inr ⟨idx, hidx, hn, b, hb, 1, by decide, rfl⟩))
  refine ⟨D, (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mpr ⟨hD_sub, ?_⟩, ?_⟩
  · intro v hv hvD
    rcases mem_redVertices_iff.mp hv with hv_cl | ⟨idx, hidx, hnext, b, hb, q, hq, rfl⟩
    · let g : Fin 34 := ⟨v % 34, Nat.mod_lt _ (by decide)⟩
      have hv_eq : v = 34 * (v / 34) + g.val := by dsimp [g]; omega
      have hval := clauseDomList_valid _ _ _ (hcl_sat (v / 34) (by omega))
      rw [hv_eq, card_clause_neighbors_eq hφ hD_sub (fun _ hidx hn _ hb h ↦
          absurd ((hconn_mem_D hidx hn hb (by decide)).mp h) (by decide))
        (by omega) hval.1 (hclause_mem_D (v / 34) (by omega)) g]
      exact hval.2.2 g fun hmem ↦ hvD (hv_eq ▸ (hclause_mem_D (v / 34) (by omega) g).mpr hmem)
    let se := 34 * m + 5 * (2 * idx + b) + 1
    have hse_D : se ∈ D := (hconn_mem_D hidx hnext hb (by decide)).mpr rfl
    have hq1 : q ≠ 1 := fun h ↦ hvD ((hconn_mem_D hidx hnext hb hq).mpr h)
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · obtain ⟨idx', hnext_eq⟩ := Option.isSome_iff_exists.mp hnext
      obtain ⟨_, hidx', hvar_eq, -, -⟩ := nextOcc_spec hφ hnext_eq
      let isTrue := decide (b = 0)
      let isTrue' :=
        if decide ((literalAt φ idx).2 = (literalAt φ idx').2) then !isTrue else isTrue
      let ep := if evalIdx idx = isTrue then litVertex idx isTrue else litVertex idx' isTrue'
      have hexor : evalIdx idx' = isTrue' → evalIdx idx ≠ isTrue := by
        simp only [evalIdx, Literal.eval, isTrue', hvar_eq]
        cases σ (literalAt φ idx).1 <;> cases (literalAt φ idx).2 <;>
          cases (literalAt φ idx').2 <;> cases isTrue <;> decide
      have hlit_mem (k : ℕ) (hk : k < 3 * m) (fl : Bool) (h : litVertex k fl ∈ D) :
          evalIdx k = fl := by
        have h1 := (clauseDomList_tf_mem _ _ _ ⟨k % 3, Nat.mod_lt _ (by decide)⟩ fl).mp
          ((hclause_mem_D (k / 3) (by omega) (litFin k fl)).mp h)
        rw [← Nat.div_add_mod k 3]
        rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr <;>
          simpa [hr] using h1
      have hsub : D.filter (G.Adj (34 * m + 5 * (2 * idx + b) + 0)) ⊆ {se, ep} := fun u hu ↦ by
        obtain ⟨huD, hadj⟩ := Finset.mem_filter.mp hu
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases mem_redVertices_iff.mp (hD_sub u huD) with
          hu_cl | ⟨iu, hiu, hnu, bu, hbu, qu, hqu, rfl⟩
        · let g : Fin 34 := ⟨u % 34, Nat.mod_lt _ (by decide)⟩
          have hu_eq : u = 34 * (u / 34) + g.val := by dsimp [g]; omega
          rw [hu_eq] at huD hadj ⊢
          rcases conn_clause_nbr hφ (by omega) hidx hnext_eq hb
              (fun s q h ↦ clauseDomList_no_a _ _ _ s q
                (h ▸ (hclause_mem_D (u / 34) (by omega) g).mp huD))
              hadj with h | h <;> rw [h] at huD ⊢
          · exact Or.inr (ite_eq_left (hlit_mem idx hidx _ huD)).symm
          · exact Or.inr (ite_eq_right (hexor (hlit_mem idx' hidx' _ huD))).symm
        · obtain rfl := (hconn_mem_D hiu hnu hbu hqu).mp huD
          have := (claw_adj_iff hφ hiu hnu hbu le_rfl (by decide) hv).mp hadj
          exact Or.inl (by simp only [↓reduceIte] at this; omega)
      exact ⟨Finset.one_le_card.mpr ⟨se, Finset.mem_filter.mpr ⟨hse_D,
        (claw_adj_iff hφ hidx hnext hb le_rfl (by decide) hv).mpr (by simp)⟩⟩,
        (Finset.card_le_card hsub).trans Finset.card_le_two⟩
    · have hsub : D.filter (G.Adj (34 * m + 5 * (2 * idx + b) + q)) ⊆ {se} := fun u hu ↦ by
        obtain ⟨huD, hadj⟩ := Finset.mem_filter.mp hu
        simpa [hq1] using (claw_adj_iff hφ hidx hnext hb hq0 hq (hD_sub u huD)).mp hadj.symm
      exact ⟨Finset.one_le_card.mpr ⟨se, Finset.mem_filter.mpr ⟨hse_D,
        ((claw_adj_iff hφ hidx hnext hb hq0 hq (hD_sub se hse_D)).mpr
          (by simp [hq1, se, m])).symm⟩⟩,
        ((Finset.card_le_card hsub).trans (Finset.card_singleton _).le).trans (by decide)⟩
  · rw [card_buckets_union_connCenters hS, Finset.sum_congr rfl fun j hj ↦ by
      have hval := clauseDomList_valid _ _ _ (hcl_sat j (Finset.mem_range.mp hj))
      rw [card_clauseLift, List.toFinset_card_of_nodup hval.1, hval.2.1]]
    simp [reductionBound, mul_comm]

/-! ### 3. Reverse Soundness Phases and Main Soundness Theorem -/

private def chosenTrue (D : Finset ℕ) (idx : ℕ) : Bool :=
  decide (34 * (idx / 3) + 6 * (idx % 3) ∈ D)

private structure DomBucketData (φ : CNF ℕ) (D : Finset ℕ) : Prop where
  hc1_mem : ∀ j < φ.length, 34 * j + 21 ∈ D
  hc2_mem : ∀ j < φ.length, 34 * j + 30 ∈ D
  hs_mem : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
    34 * φ.length + 5 * (2 * idx + b) + 1 ∈ D
  hBall_eq_D : ((Finset.range φ.length).biUnion fun j ↦ D ∩ clauseLift j bclauseFin) ∪
      connCenters φ = D
  hBlit_eq_one : ∀ j < φ.length, ∀ r : Fin 3, (D ∩ clauseLift j (blitFin r)).card = 1
  hB5_eq_two : ∀ j < φ.length, (D ∩ clauseLift j b5List.toFinset).card = 2
  he_not_D : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
    34 * φ.length + 5 * (2 * idx + b) + 0 ∉ D
  htf_xor : ∀ j < φ.length, ∀ r < 3,
    (34 * j + 6 * r ∈ D ∧ 34 * j + 6 * r + 5 ∉ D) ∨
    (34 * j + 6 * r ∉ D ∧ 34 * j + 6 * r + 5 ∈ D)

private lemma tf_mem_of_chosenTrue {φ : CNF ℕ} {D : Finset ℕ} (hb : DomBucketData φ D)
    {k : ℕ} (hk : k < 3 * φ.length) {fl : Bool} (hck : chosenTrue D k = fl) :
    litVertex k fl ∈ D := by
  subst hck
  rcases hb.htf_xor (k / 3) (by omega) (k % 3) (Nat.mod_lt _ (by decide)) with ⟨ht, _⟩ | ⟨ht, hf⟩
  · simp [chosenTrue, ht, litVertex, litFin]
  · simpa [chosenTrue, ht, litVertex, litFin, Nat.add_assoc] using hf

private theorem dom_bucket_data {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    (hD_card : D.card ≤ reductionBound φ) :
    DomBucketData φ D := by
  classical
  obtain ⟨hD_sub, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  let m := φ.length
  obtain ⟨hc1_mem, hc2_mem, hs_mem⟩ := claw_centers_mem hφ hD
  have memLitBucket (j : ℕ) (r : Fin 3) (d : ℕ) (hd : d = 0 ∨ d = 3 ∨ d = 4 ∨ d = 5)
      (h : 34 * j + 6 * r.val + d ∈ D) :
      34 * j + 6 * r.val + d ∈ D ∩ clauseLift j (blitFin r) :=
    Finset.mem_inter.mpr ⟨h, (Nat.add_assoc _ _ _).symm ▸
      (mem_clauseLift (g := ⟨6 * r.val + d, by omega⟩)).mpr (by
        rcases hd with rfl | rfl | rfl | rfl <;> simp [blitFin])⟩
  have nonSlotCovered (j : ℕ) (hj : j < m) (v : Fin 34) (hns : isNonSlot v = true) :
      34 * j + v.val ∈ D ∨ ∃ g : Fin 34, 34 * j + g.val ∈ D ∧ clauseAdj v g = true :=
    (em (34 * j + v.val ∈ D)).imp_right fun hv ↦ by
      obtain ⟨w, hw⟩ :=
        Finset.one_le_card.mp (hD_dom _ (mem_redVertices_iff.mpr (Or.inl (by omega))) hv).1
      obtain ⟨hwD, hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨g, rfl, hg⟩ := clause_neighbor_of_non_slot hφ hj hns (hD_sub _ hwD) hadj
      exact ⟨g, hwD, hg⟩
  have literalCovered (j : ℕ) (hj : j < m) (r : Fin 3) (q : Fin 2) :
      34 * j + 6 * r.val + (3 + q.val) ∈ D ∨ 34 * j + 6 * r.val ∈ D ∨
        34 * j + 6 * r.val + 5 ∈ D :=
    (nonSlotCovered j hj ⟨6 * r.val + 3 + q.val, by omega⟩ (by simp [isNonSlot]; omega)).imp
      (by simp [Nat.add_assoc]) fun ⟨g, hgD, hg⟩ ↦ match clause_p_neighbors r q g hg with
        | Or.inl ht => Or.inl (ht ▸ hgD)
        | Or.inr hf => Or.inr (by simpa [hf, Nat.add_assoc] using hgD)
  have hBlit_ge (j : ℕ) (hj : j < m) (r : Fin 3) : 1 ≤ (D ∩ clauseLift j (blitFin r)).card :=
    Finset.one_le_card.mpr <| (literalCovered j hj r 0).elim
      (fun h ↦ ⟨_, memLitBucket j r 3 (by decide) h⟩)
      (fun h ↦ h.elim (fun h ↦ ⟨_, memLitBucket j r 0 (by decide) h⟩)
        (fun h ↦ ⟨_, memLitBucket j r 5 (by decide) h⟩))
  have hB5_ge (j : ℕ) (hj : j < m) : 2 ≤ (D ∩ clauseLift j b5List.toFinset).card := by
    have hdom_uw (u : Fin 34) (hu : u ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34))) :
        ∃ g : Fin 34, 34 * j + g.val ∈ D ∩ clauseLift j b5List.toFinset ∧
          (u = g ∨ clauseAdj u g = true) :=
      let hup := (show ∀ v ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34)),
        isNonSlot v = true ∧ v ∈ b5List by decide) u hu
      (nonSlotCovered j hj u hup.1).elim
        (fun h ↦ ⟨u, Finset.mem_inter.mpr ⟨h, mem_clauseLift.mpr (List.mem_toFinset.mpr hup.2)⟩,
          Or.inl rfl⟩)
        (fun ⟨g, hgD, hg⟩ ↦ ⟨g, Finset.mem_inter.mpr ⟨hgD, mem_clauseLift.mpr
          (List.mem_toFinset.mpr (clause_uw_neighbors_in_B5 u hu g hg))⟩, Or.inr hg⟩)
    by_contra! hlt2
    obtain ⟨g, hg, _⟩ := hdom_uw 23 (by simp)
    obtain ⟨u, hu, hug, hna⟩ := clause_no_single_dom_uw g
    obtain ⟨g', hg', hdom⟩ := hdom_uw u hu
    obtain rfl : g' = g :=
      Fin.ext (Nat.add_left_cancel (Finset.card_le_one.mp (by omega) _ hg' _ hg))
    exact hdom.elim hug (by simp [hna])
  have hBclause_sum (j : ℕ) (hj : j < m) : (D ∩ clauseLift j bclauseFin).card =
      (D ∩ clauseLift j (blitFin 0)).card + (D ∩ clauseLift j (blitFin 1)).card +
      (D ∩ clauseLift j (blitFin 2)).card + 2 + (D ∩ clauseLift j b5List.toFinset).card := by
    have hcard_u {S T : Finset (Fin 34)} (h : Disjoint S T) :
        (D ∩ clauseLift j (S ∪ T)).card =
          (D ∩ clauseLift j S).card + (D ∩ clauseLift j T).card := by
      have hdisj : Disjoint (D ∩ clauseLift j S) (D ∩ clauseLift j T) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, hg1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).2
          exact Finset.disjoint_left.mp h hg1 (mem_clauseLift.mp (Finset.mem_inter.mp h2).2)
      rw [show clauseLift j (S ∪ T) = clauseLift j S ∪ clauseLift j T from Finset.image_union S T,
        Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj]
    rw [bclauseFin, hcard_u (by decide), hcard_u (by decide), hcard_u (by decide),
      hcard_u (by decide),
      show D ∩ clauseLift j {21, 30} = clauseLift j {21, 30} from Finset.inter_eq_right.mpr (by
        simp [clauseLift, Finset.insert_subset_iff, hc1_mem j hj, hc2_mem j hj]),
      card_clauseLift, Finset.card_pair (by decide)]
  let Ball := ((Finset.range m).biUnion fun j ↦ D ∩ clauseLift j bclauseFin) ∪ connCenters φ
  have hBall_sub : Ball ⊆ D := Finset.union_subset
    (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left) fun _ hx ↦
      match mem_connCenters_iff.mp hx with
      | ⟨idx, hidx, hn, b, hb, heq⟩ => heq.symm ▸ hs_mem idx hidx hn b hb
  have hS : ∀ j, ∀ x ∈ D ∩ clauseLift j bclauseFin, x / 34 = j :=
    fun _ _ hx ↦ (clauseLift_div (Finset.mem_inter.mp hx).2).1
  have hmin (j : ℕ) (hj : j ∈ Finset.range m) : 7 ≤ (D ∩ clauseLift j bclauseFin).card := by
    have hj' := Finset.mem_range.mp hj
    grind [hBclause_sum j hj', hBlit_ge j hj' 0, hBlit_ge j hj' 1, hBlit_ge j hj' 2, hB5_ge j hj']
  have hsum : (∑ _ ∈ Finset.range m, 7) =
      ∑ j ∈ Finset.range m, (D ∩ clauseLift j bclauseFin).card := by
    have hcard := (card_buckets_union_connCenters hS).symm.trans_le
      ((Finset.card_le_card hBall_sub).trans hD_card)
    exact le_antisymm (Finset.sum_le_sum hmin) (by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, reductionBound, m] at hcard ⊢
      omega)
  have hBall_eq_D : Ball = D := Finset.eq_of_subset_of_card_le hBall_sub (by
    simpa [Ball, card_buckets_union_connCenters hS, ← hsum, m, reductionBound, Nat.mul_comm] using
      hD_card)
  have hcl7 (j : ℕ) (hj : j < m) : (D ∩ clauseLift j bclauseFin).card = 7 :=
    ((Finset.sum_eq_sum_iff_of_le hmin).mp hsum j (Finset.mem_range.mpr hj)).symm
  have hBlit_eq (j : ℕ) (hj : j < m) (r : Fin 3) : (D ∩ clauseLift j (blitFin r)).card = 1 := by
    rcases r with ⟨_ | _ | _ | _, _⟩ <;>
      grind [hcl7 j hj, hBclause_sum j hj, hBlit_ge j hj 0, hBlit_ge j hj 1,
        hBlit_ge j hj 2, hB5_ge j hj]
  refine ⟨hc1_mem, hc2_mem, hs_mem, hBall_eq_D, hBlit_eq, fun j hj ↦ by
      grind [hcl7 j hj, hBclause_sum j hj, hBlit_ge j hj 0, hBlit_ge j hj 1,
        hBlit_ge j hj 2, hB5_ge j hj],
    fun _ hidx hn _ hb hmem ↦
      absurd ((mem_buckets_conn hS hidx hn hb (by decide)).mp (hBall_eq_D ▸ hmem)) (by decide),
    fun j hj r hr ↦ ?_⟩
  let rf : Fin 3 := ⟨r, hr⟩
  have unique := Finset.card_le_one.mp (hBlit_eq j hj rf).le
  by_cases ht : 34 * j + 6 * r ∈ D
  · exact Or.inl ⟨ht, fun hf ↦ absurd
      (unique _ (memLitBucket j rf 0 (by decide) ht) _ (memLitBucket j rf 5 (by decide) hf))
      (by omega)⟩
  · refine Or.inr ⟨ht, by_contra fun hf ↦ ?_⟩
    have hp (q : Fin 2) := (literalCovered j hj rf q).resolve_right (not_or.mpr ⟨ht, hf⟩)
    exact absurd (unique _ (memLitBucket j rf 3 (by decide) (hp 0))
      _ (memLitBucket j rf 4 (by decide) (hp 1))) (by omega)

/-- The connection chord `e` at `(idx, b)` is outside `D` and already has its claw center `s_e`
as a selected neighbor, so it has no two further selected neighbors among the clause vertices. -/
private theorem conn_e_no_two_clause_nbrs {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD : IsOneTwoDominatingSet (reductionGraph φ) D) (hb : DomBucketData φ D)
    {idx b x y : ℕ} (hidx : idx < 3 * φ.length) (hn : (nextOcc φ idx).isSome) (hb2 : b < 2)
    (hx : x < 34 * φ.length) (hy : y < 34 * φ.length) (hxy : x ≠ y) (hxD : x ∈ D) (hyD : y ∈ D)
    (hxa : (reductionGraph φ).toSimpleGraph.Adj (34 * φ.length + 5 * (2 * idx + b) + 0) x)
    (hya : (reductionGraph φ).toSimpleGraph.Adj (34 * φ.length + 5 * (2 * idx + b) + 0) y) :
    False := by
  classical
  obtain ⟨_, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  have hev : 34 * φ.length + 5 * (2 * idx + b) + 0 ∈ redVertices φ :=
    mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, hn, b, hb2, 0, by decide, rfl⟩)
  have h3 : ({34 * φ.length + 5 * (2 * idx + b) + 1, x, y} : Finset ℕ) ⊆
      D.filter ((reductionGraph φ).toSimpleGraph.Adj (34 * φ.length + 5 * (2 * idx + b) + 0)) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · exact ⟨hb.hs_mem idx hidx hn b hb2,
        (claw_adj_iff hφ hidx hn hb2 le_rfl (by decide) hev).mpr (by simp)⟩
    · exact ⟨hxD, hxa⟩
    · exact ⟨hyD, hya⟩
  have hcard := (Finset.card_le_card h3).trans (hD_dom _ hev (hb.he_not_D idx hidx hn b hb2)).2
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_pair hxy] at hcard
  omega

private theorem dom_base_assignment {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D) (hb : DomBucketData φ D) :
    ∃ σ₀ : ℕ → Bool, ∀ idx < 3 * φ.length,
      (σ₀ (literalAt φ idx).1 == (literalAt φ idx).2) = chosenTrue D idx := by
  classical
  let m := φ.length
  have hlink_consistent (idx idx' : ℕ) (hnext : nextOcc φ idx = some idx') :
      (chosenTrue D idx' == (literalAt φ idx').2) =
        (chosenTrue D idx == (literalAt φ idx).2) := by
    obtain ⟨hidx_lt, hidx'_lt, _, hcl_lt, _⟩ := nextOcc_spec hφ hnext
    have hidx : idx < 3 * m := hidx_lt.trans hidx'_lt
    by_contra hne
    let b := if chosenTrue D idx then 0 else 1
    let isTrue := decide (b = 0)
    let isTrue' := if decide ((literalAt φ idx).2 = (literalAt φ idx').2) then !isTrue else isTrue
    have hb2 : b < 2 := (show ∀ c : Bool, (if c then 0 else 1) < 2 by decide) _
    have hc1 : chosenTrue D idx = isTrue :=
      (show ∀ c : Bool, c = decide ((if c then 0 else 1) = 0) by decide) _
    have hc2 : chosenTrue D idx' = isTrue' :=
      (show ∀ c1 c2 p1 p2 : Bool, (c2 == p2) ≠ (c1 == p1) →
        c2 = if decide (p1 = p2) then !decide ((if c1 then 0 else 1) = 0)
          else decide ((if c1 then 0 else 1) = 0) by decide) _ _ _ _ hne
    have := litVertex_bounds idx isTrue
    have := litVertex_bounds idx' isTrue'
    exact conn_e_no_two_clause_nbrs hφ hD hb hidx (by simp [hnext]) hb2 (by omega) (by omega)
      (by omega) (tf_mem_of_chosenTrue hb hidx hc1) (tf_mem_of_chosenTrue hb hidx'_lt hc2)
      ((adj_conn_clause_iff hφ hidx hnext hb2 (by omega) (litFin idx isTrue)).mpr
        (Or.inl ⟨rfl, Or.inl rfl⟩))
      ((adj_conn_clause_iff hφ hidx hnext hb2 (by omega) (litFin idx' isTrue')).mpr
        (Or.inr ⟨rfl, Or.inl rfl⟩))
  let σ₀ (x : ℕ) : Bool :=
    if h : ∃ i < 3 * m, (literalAt φ i).1 = x then
      chosenTrue D (Nat.find h) == (literalAt φ (Nat.find h)).2
    else false
  have hσ₀ (idx : ℕ) : idx < 3 * m →
      σ₀ (literalAt φ idx).1 = (chosenTrue D idx == (literalAt φ idx).2) := by
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hidx
      by_cases hearlier : ∃ prev < idx, (literalAt φ prev).1 = (literalAt φ idx).1
      · obtain ⟨p, hp1, hp2⟩ := hearlier
        have hSne : ((Finset.range idx).filter fun q ↦
            (literalAt φ q).1 = (literalAt φ idx).1).Nonempty :=
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1, hp2⟩⟩
        obtain ⟨hpm1, hpm2⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hSne)
        have hlt := Finset.mem_range.mp hpm1
        rw [← hpm2, ih _ hlt (hlt.trans hidx),
          hlink_consistent _ idx (nextOcc_max_prev_eq hidx hSne)]
      · have hex : ∃ i < 3 * m, (literalAt φ i).1 = (literalAt φ idx).1 := ⟨idx, hidx, rfl⟩
        have hfind : Nat.find hex = idx := le_antisymm (Nat.find_min' hex ⟨hidx, rfl⟩)
          (le_of_not_gt fun hlt ↦ hearlier ⟨Nat.find hex, hlt, (Nat.find_spec hex).2⟩)
        simp only [σ₀, dite_eq_left hex, hfind]
  refine ⟨σ₀, fun idx hidx ↦ ?_⟩
  rw [hσ₀ idx hidx]
  cases chosenTrue D idx <;> cases (literalAt φ idx).2 <;> decide

private theorem dom_allFalse_isolated {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D) (hb : DomBucketData φ D)
    {j : ℕ} (hj : j < φ.length)
    (hfalse0 : chosenTrue D (3 * j) = false) (hfalse1 : chosenTrue D (3 * j + 1) = false)
    (hfalse2 : chosenTrue D (3 * j + 2) = false)
    {idx : ℕ} (hidx : idx < 3 * φ.length)
    (hvar : (literalAt φ idx).1 = (literalAt φ (3 * j + 1)).1) :
    idx = 3 * j + 1 := by
  classical
  obtain ⟨hD_sub, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  let m := φ.length
  have hf_of (r : ℕ) (hr : r < 3) (hf : chosenTrue D (3 * j + r) = false) :
      34 * j + (6 * r + 5) ∈ D := by
    simpa [litVertex, litFin, show (3 * j + r) / 3 = j by omega,
      show (3 * j + r) % 3 = r by omega] using
      tf_mem_of_chosenTrue hb (k := 3 * j + r) (by omega) hf
  have hf0 := hf_of 0 (by decide) hfalse0
  have hf1 := hf_of 1 (by decide) hfalse1
  have hf2 := hf_of 2 (by decide) hfalse2
  obtain ⟨v1, v2, hv12, hB5_eq⟩ := Finset.card_eq_two.mp (hb.hB5_eq_two j hj)
  obtain ⟨hv1D, hv1B⟩ := Finset.mem_inter.mp (hB5_eq ▸ Finset.mem_insert_self v1 {v2})
  obtain ⟨hv2D, hv2B⟩ :=
    Finset.mem_inter.mp (hB5_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
  obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp hv1B
  obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.mp hv2B
  have ha1_in : 34 * j + 7 ∈ D ∨ 34 * j + 8 ∈ D := by
    let L : List (Fin 34) := [5, 11, 17, 21, 30, g1, g2]
    have hD_clause_mem (v : Fin 34) (hmem : 34 * j + v.val ∈ D) : v ∈ L := by
      have hxb := mem_clauseLift.mp (Finset.mem_inter.mp ((mem_buckets_clause
        (fun _ _ hx ↦ (clauseLift_div (Finset.mem_inter.mp hx).2).1) hj v).mp
        (hb.hBall_eq_D.symm ▸ hmem))).2
      have hblit (r : Fin 3) (hfr : 34 * j + (6 * r.val + 5) ∈ D) (hvr : v ∈ blitFin r) :
          v = ⟨6 * r.val + 5, by omega⟩ := Fin.ext <| Nat.add_left_cancel <|
        Finset.card_le_one.mp (hb.hBlit_eq_one j hj r).le
          _ (Finset.mem_inter.mpr ⟨hmem, mem_clauseLift.mpr hvr⟩)
          _ (Finset.mem_inter.mpr
            ⟨hfr, (mem_clauseLift (g := ⟨6 * r.val + 5, by omega⟩)).mpr (by simp [blitFin])⟩)
      simp only [bclauseFin, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxb
      rcases hxb with (((h0 | h1') | h2') | (rfl | rfl)) | h5
      · simp [L, hblit 0 hf0 h0]
      · simp [L, hblit 1 hf1 h1']
      · simp [L, hblit 2 hf2 h2']
      · simp [L]
      · simp [L]
      · rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (hB5_eq ▸ Finset.mem_inter.mpr ⟨hmem, mem_clauseLift.mpr h5⟩ :
              34 * j + v.val ∈ ({34 * j + g1.val, 34 * j + g2.val} : Finset ℕ))) with h | h
        · simp [L, show v = g1 from Fin.ext (by omega)]
        · simp [L, show v = g2 from Fin.ext (by omega)]
    have hL_iff (g : Fin 34) : 34 * j + g.val ∈ D ↔ g ∈ L := by
      refine ⟨hD_clause_mem g, fun hg ↦ ?_⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hf0, hf1, hf2, hb.hc1_mem j hj, hb.hc2_mem j hj, hv1D, hv2D]
    have hnodup7 : L.Nodup := by
      have hnd5 : ∀ a ∈ b5List,
          a.val ≠ 5 ∧ a.val ≠ 11 ∧ a.val ≠ 17 ∧ a.val ≠ 21 ∧ a.val ≠ 30 := by decide
      have := hnd5 g1 (List.mem_toFinset.mp hg1)
      have := hnd5 g2 (List.mem_toFinset.mp hg2)
      simp [L, List.nodup_cons, Fin.ext_iff]
      omega
    rcases clause_all_false_forces_a1 g1 (List.mem_toFinset.mp hg1) g2 (List.mem_toFinset.mp hg2)
        (fun v hv_not ↦ by
          rw [← card_clause_neighbors_eq hφ hD_sub hb.he_not_D hj hnodup7 hL_iff v]
          exact hD_dom _ (mem_redVertices_iff.mpr (Or.inl (by omega)))
            (fun hmem ↦ hv_not (hD_clause_mem v hmem))) with rfl | rfl | rfl | rfl <;>
      simp_all
  by_contra hne_idx
  have hconn_contrad (i1 b1 i2 : ℕ) (hi1 : i1 < 3 * m) (hb1 : b1 < 2)
      (hnext1 : nextOcc φ i1 = some i2)
      (hattach : (i1 = 3 * j + 1 ∧ decide (b1 = 0) = false) ∨
        (i2 = 3 * j + 1 ∧ (if decide ((literalAt φ i1).2 = (literalAt φ i2).2)
          then !decide (b1 = 0) else decide (b1 = 0)) = false)) : False := by
    have hadj (g : Fin 34) (hg : g.val = 11 ∨ g.val = 7 ∨ g.val = 8) :
        (reductionGraph φ).toSimpleGraph.Adj (34 * m + 5 * (2 * i1 + b1) + 0) (34 * j + g.val) := by
      have hside {k : ℕ} {isT : Bool} (hk : k = 3 * j + 1) (ht : isT = false) :
          j = k / 3 ∧ (g.val = 6 * (k % 3) + (if isT then 0 else 5) ∨
            ∃ s : Fin 3, (if isT then s.val < k % 3 else s.val ≤ k % 3) ∧
              (g.val = 6 * s.val + 1 ∨ g.val = 6 * s.val + 2)) :=
        ⟨by omega, hg.elim (fun h ↦ Or.inl (by simp [hk, ht, h]))
          (fun h ↦ Or.inr ⟨1, by simp [hk, ht], h⟩)⟩
      exact (adj_conn_clause_iff hφ hi1 hnext1 hb1 hj g).mpr
        (hattach.imp (fun ⟨hk, ht⟩ ↦ hside hk ht) (fun ⟨hk, ht⟩ ↦ hside hk ht))
    obtain ⟨a, ha_val, haD⟩ : ∃ a : Fin 34, (a.val = 7 ∨ a.val = 8) ∧ 34 * j + a.val ∈ D :=
      ha1_in.elim (fun h ↦ ⟨7, Or.inl rfl, h⟩) (fun h ↦ ⟨8, Or.inr rfl, h⟩)
    exact conn_e_no_two_clause_nbrs hφ hD hb hi1 (by simp [hnext1]) hb1 (by omega) (by omega)
      (by omega) hf1 haD (hadj 11 (Or.inl rfl)) (hadj a (Or.inr ha_val))
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · let S := (Finset.range (3 * j + 1)).filter fun p ↦
      (literalAt φ p).1 = (literalAt φ (3 * j + 1)).1
    have hSne : S.Nonempty := ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hvar⟩⟩
    have hpm := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
    exact hconn_contrad (S.max' hSne)
      (if (literalAt φ (S.max' hSne)).2 = (literalAt φ (3 * j + 1)).2 then 0 else 1)
      (3 * j + 1) (hpm.trans (by omega)) (by split <;> decide)
      (nextOcc_max_prev_eq (by omega) hSne) (Or.inr ⟨rfl, by split_ifs <;> simp_all⟩)
  · have hfind : (nextOcc φ (3 * j + 1)).isSome :=
      List.find?_isSome.mpr ⟨idx, List.mem_range.mpr hidx, by simp [hgt, hvar]⟩
    obtain ⟨i2, hnext_eq⟩ := Option.isSome_iff_exists.mp hfind
    exact hconn_contrad (3 * j + 1) 1 i2 (by omega) (by decide) hnext_eq (Or.inl ⟨rfl, by decide⟩)

/-- Intermediate step toward Theorem 2 of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (after §3, Lemma 13, p. 22), not
Theorem 2 (`NP`-completeness) itself: if `reductionGraph φ` admits a `[1, 2]`-dominating set of
size at most `reductionBound φ = 7 * φ.length + 2 * repetitionCount φ`, then `φ` is satisfiable.
Combinatorial model only; makes no claim about encodings, polynomial-time computability, or `NP`
membership. -/
theorem dom_imp_sat {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    (hD_card : D.card ≤ reductionBound φ) :
    φ.Satisfiable := by
  classical
  let m := φ.length
  have hb : DomBucketData φ D := dom_bucket_data hφ hD hD_card
  obtain ⟨σ₀, hσ₀_match⟩ := dom_base_assignment hφ hD hb
  let isIso (j : ℕ) : Prop :=
    j < m ∧ chosenTrue D (3 * j) = false ∧ chosenTrue D (3 * j + 1) = false ∧
      chosenTrue D (3 * j + 2) = false
  let σ (x : ℕ) : Bool :=
    if h : ∃ j, isIso j ∧ (literalAt φ (3 * j + 1)).1 = x then
      (literalAt φ (3 * h.choose + 1)).2
    else σ₀ x
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hlen := (hφ (φ[j]) (List.getElem_mem hj)).1
  rw [Clause.eval_eq_true_iff σ]
  by_cases hsome : ∃ r < 3, chosenTrue D (3 * j + r) = true
  · obtain ⟨r, hr, htr⟩ := hsome
    refine ⟨(φ[j])[r]'(by omega), List.getElem_mem _, ?_⟩
    rw [← literalAt_getElem φ hj hr (by omega)]
    have hnot : ¬ ∃ j', isIso j' ∧ (literalAt φ (3 * j' + 1)).1 = (literalAt φ (3 * j + r)).1 := by
      rintro ⟨j', ⟨hj', hf0, hf1, hf2⟩, hvar⟩
      have heq := dom_allFalse_isolated hφ hD hb hj' hf0 hf1 hf2 (by omega) hvar.symm
      obtain ⟨rfl, rfl⟩ : j' = j ∧ r = 1 := ⟨by omega, by omega⟩
      exact Bool.false_ne_true (hf1.symm.trans htr)
    simp only [σ, dite_eq_right hnot]
    exact beq_iff_eq.mp (htr ▸ hσ₀_match (3 * j + r) (by omega))
  · have hfalse (r : ℕ) (hr : r < 3) : chosenTrue D (3 * j + r) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hsome ⟨r, hr, h⟩
    have hex : ∃ j', isIso j' ∧ (literalAt φ (3 * j' + 1)).1 = (literalAt φ (3 * j + 1)).1 :=
      ⟨j, ⟨hj, hfalse 0 (by decide), hfalse 1 (by decide), hfalse 2 (by decide)⟩, rfl⟩
    obtain ⟨⟨hj', hf0, hf1, hf2⟩, hvar⟩ := hex.choose_spec
    have hidx_eq := dom_allFalse_isolated hφ hD hb hj' hf0 hf1 hf2 (by omega) hvar.symm
    have hj_eq : hex.choose = j := by omega
    refine ⟨(φ[j])[1]'(by omega), List.getElem_mem _, ?_⟩
    rw [← literalAt_getElem φ hj (by decide) (by omega)]
    simp only [σ, dite_eq_left hex, hj_eq]

end Cslib.Complexity.CircleOneTwoDomination
