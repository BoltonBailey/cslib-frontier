/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis.Model

/-!
# Weighted Set Cover reduction from Label Cover

Combinatorial weighted Set Cover reduction (`toWeightedSetCoverOf`) from Label Cover parameterized
by explicit label lists `bs`, `gs`, fallback label `fallback`, and partition gadget `G`, together
with its coverability, completeness, and soundness guarantees proved via `BipartiteCoverModel`.

## Main definitions

* `Cslib.Complexity.SetCoverReduction.weightedSetSystemOf`,
  `Cslib.Complexity.SetCoverReduction.toWeightedSetCoverOf`: weighted set system and instance
  constructed from a Label Cover graph and partition gadget.

## Main results

* `Cslib.Complexity.SetCoverReduction.weightedSetSystemOf_ground_length`: ground universe size.
* `Cslib.Complexity.SetCoverReduction.weightedSetSystemOf_coverable`,
  `Cslib.Complexity.SetCoverReduction.weightedSetSystemOf_complete`,
  `Cslib.Complexity.SetCoverReduction.weightedSetSystemOf_sound`: coverability, completeness, and
  soundness of `weightedSetSystemOf`.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded

namespace SetCoverReduction

section Combinatorial

variable {β γ : Type}

private def weightedSideInfo {α : Type} (verts : List ℕ) (labels : List α)
    (deg : ℕ → ℕ) : SideInfo α :=
  let items := verts.flatMap fun v => labels.map fun a => (v, a)
  { V := verts.toFinset
    deg := deg
    copies := fun _ => 1
    wt := deg
    n := items.length
    vertex := fun k => items[k].1
    copy := fun _ => 0
    label := fun k => items[k].2
    item_mem := fun k => by
      obtain ⟨v, hv, heq⟩ := List.mem_flatMap.1 (List.getElem_mem k.isLt)
      obtain ⟨a, -, hpair⟩ := List.mem_map.1 heq
      have hv' : items[k].1 = v := (congrArg Prod.fst hpair).symm
      exact ⟨List.mem_toFinset.2 (hv' ▸ hv), Nat.one_pos⟩
    copies_pos := fun _ _ => Nat.one_pos
    copies_mul_wt := fun _ _ => one_mul _ }

private theorem weightedSideInfo_hasAll {α : Type} {verts : List ℕ} {labels : List α}
    (hlabels : ∀ a, a ∈ labels) (deg : ℕ → ℕ) :
    (weightedSideInfo verts labels deg).HasAll := by
  intro v hv r hr a
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 (show (v, a) ∈ verts.flatMap fun v =>
      labels.map fun a => (v, a) from
    List.mem_flatMap.2 ⟨v, List.mem_toFinset.1 hv, List.mem_map.2 ⟨a, hlabels a, rfl⟩⟩)
  exact ⟨⟨k, hk⟩, by simp [weightedSideInfo, hget, Nat.lt_one_iff.1 hr]⟩

/-- Ground elements for the weighted Set Cover reduction: pairs `Nat.pair e x` for edge index
`e < g.edges.length` and gadget element `x < G.size`. -/
@[expose] def weightedGround {γ : Type} (G : PartitionGadget γ) (g : Graph (β → γ)) : List ℕ :=
  (List.range g.edges.length).flatMap fun e =>
    (List.range G.size).map (Nat.pair e)

/-- Left candidate sets `(u, a)` in the weighted reduction, weighted by `degL g u`. -/
@[expose] def weightedLeftSet (fallback : γ) (G : PartitionGadget γ) (g : Graph (β → γ))
    (u : ℕ) (a : β) : WeightedSet :=
  ⟨(List.range g.edges.length).flatMap fun e =>
      let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
      if d.src = u then
        ((List.range G.size).filter fun x => !G.mem x (d.constraint a)).map (Nat.pair e)
      else [],
    degL g u⟩

/-- Right candidate sets `(v, b)` in the weighted reduction, weighted by `degR g v`. -/
@[expose] def weightedRightSet (fallback : γ) (G : PartitionGadget γ) (g : Graph (β → γ))
    (v : ℕ) (b : γ) : WeightedSet :=
  ⟨(List.range g.edges.length).flatMap fun e =>
      let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
      if d.dst = v then
        ((List.range G.size).filter fun x => G.mem x b).map (Nat.pair e)
      else [],
    degR g v⟩

/-- Left item list `(u, a)` for the weighted reduction. -/
@[expose] def weightedLeftItems (bs : List β) (g : Graph (β → γ)) : List (ℕ × β) :=
  (leftVertices g).flatMap fun u => bs.map fun a => (u, a)

/-- Right item list `(v, b)` for the weighted reduction. -/
@[expose] def weightedRightItems (gs : List γ) (g : Graph (β → γ)) : List (ℕ × γ) :=
  (rightVertices g).flatMap fun v => gs.map fun b => (v, b)

/-- Weighted set system constructed by the Lund–Yannakakis / Feige reduction. -/
@[expose] def weightedSetSystemOf (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ)) : WeightedSetSystem :=
  ⟨weightedGround G g,
    (weightedLeftItems bs g).map (fun p => weightedLeftSet fallback G g p.1 p.2) ++
      (weightedRightItems gs g).map (fun p => weightedRightSet fallback G g p.1 p.2)⟩

/-- Computable weighted Set Cover reduction from Label Cover parameterized by explicit label lists
`bs`, `gs`, a fallback label `fallback : γ`, and a partition gadget `G`. -/
@[expose] def toWeightedSetCoverOf (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ)) : WeightedSetCoverInstance :=
  ⟨weightedSetSystemOf bs gs fallback G g, 2 * g.edges.length⟩

/-- Length of the ground universe in `weightedSetSystemOf`. -/
theorem weightedSetSystemOf_ground_length {bs : List β} {gs : List γ} {fallback : γ}
    {G : PartitionGadget γ} {g : Graph (β → γ)} :
    (weightedSetSystemOf bs gs fallback G g).ground.length = g.edges.length * G.size := by
  simp [weightedSetSystemOf, weightedGround, List.length_flatMap, List.map_const',
    List.sum_replicate]

private theorem mem_weightedGround {G : PartitionGadget γ} {g : Graph (β → γ)} {z : ℕ} :
    z ∈ weightedGround G g ↔
      ∃ e < g.edges.length, ∃ x < G.size, Nat.pair e x = z := by
  simp only [weightedGround, List.mem_flatMap, List.mem_map, List.mem_range]

private theorem mem_weightedLeftSet {fallback : γ} {G : PartitionGadget γ} {g : Graph (β → γ)}
    {u : ℕ} {a : β} {e x : ℕ} (he : e < g.edges.length) (hx : x < G.size) :
    Nat.pair e x ∈ (weightedLeftSet fallback G g u a).elements ↔
      g.edges[e].src = u ∧ G.mem x (g.edges[e].constraint a) = false := by
  dsimp only [weightedLeftSet]
  rw [mem_edgeFilter_flatMap g fallback Edge.src u
    (fun e d => ((List.range G.size).filter fun x => !G.mem x (d.constraint a)).map (Nat.pair e))]
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true', Nat.pair_eq_pair]
  exact ⟨fun ⟨_, _, hsrc, _, ⟨_, hx'⟩, rfl, rfl⟩ => ⟨hsrc, hx'⟩,
    fun ⟨hsrc, hmem⟩ => ⟨e, he, hsrc, x, ⟨hx, hmem⟩, rfl, rfl⟩⟩

private theorem mem_weightedRightSet {fallback : γ} {G : PartitionGadget γ} {g : Graph (β → γ)}
    {v : ℕ} {b : γ} {e x : ℕ} (he : e < g.edges.length) (hx : x < G.size) :
    Nat.pair e x ∈ (weightedRightSet fallback G g v b).elements ↔
      g.edges[e].dst = v ∧ G.mem x b = true := by
  dsimp only [weightedRightSet]
  rw [mem_edgeFilter_flatMap g fallback Edge.dst v
    (fun e _ => ((List.range G.size).filter fun x => G.mem x b).map (Nat.pair e))]
  simp only [List.mem_map, List.mem_filter, List.mem_range, Nat.pair_eq_pair]
  exact ⟨fun ⟨_, _, hdst, _, ⟨_, hx'⟩, rfl, rfl⟩ => ⟨hdst, hx'⟩,
    fun ⟨hdst, hmem⟩ => ⟨e, he, hdst, x, ⟨hx, hmem⟩, rfl, rfl⟩⟩

private theorem weightedSets_getElem_left (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    {i : Fin (weightedSetSystemOf bs gs fallback G g).sets.length}
    (k : Fin (weightedLeftItems bs g).length) (hi : (i : ℕ) = k) :
    (weightedSetSystemOf bs gs fallback G g).sets[i] =
      weightedLeftSet fallback G g
        (weightedLeftItems bs g)[k].1 (weightedLeftItems bs g)[k].2 := by
  rw [Fin.getElem_fin]
  simp [hi, weightedSetSystemOf, k.isLt]

private theorem weightedSets_getElem_right (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    {i : Fin (weightedSetSystemOf bs gs fallback G g).sets.length}
    (k : Fin (weightedRightItems gs g).length)
    (hi : (i : ℕ) = (weightedLeftItems bs g).length + k) :
    (weightedSetSystemOf bs gs fallback G g).sets[i] =
      weightedRightSet fallback G g
        (weightedRightItems gs g)[k].1 (weightedRightItems gs g)[k].2 := by
  rw [Fin.getElem_fin]
  simp [hi, weightedSetSystemOf]

private abbrev weightedModel (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ)) : BipartiteCoverModel g G where
  ground := (weightedSetSystemOf bs gs fallback G g).ground
  numSets := (weightedSetSystemOf bs gs fallback G g).sets.length
  mem z i := z ∈ (weightedSetSystemOf bs gs fallback G g).sets[i].elements
  weight i := (weightedSetSystemOf bs gs fallback G g).sets[i].weight
  left := weightedSideInfo (leftVertices g) bs (degL g)
  right := weightedSideInfo (rightVertices g) gs (degR g)
  hVL := rfl
  hVR := rfl
  hdegL := rfl
  hdegR := rfl
  numSets_eq := by
    simp [weightedSetSystemOf, weightedSideInfo, weightedLeftItems, weightedRightItems]
  weight_left k := by
    rw [weightedSets_getElem_left bs gs fallback G g k rfl]
    rfl
  weight_right k := by
    rw [weightedSets_getElem_right bs gs fallback G g k rfl]
    rfl
  ground_elim z hz := by
    obtain ⟨e, he, x, hx, rfl⟩ := mem_weightedGround.1 hz
    refine ⟨⟨e, he⟩, x, hx, 0, Nat.one_pos, 0, Nat.one_pos,
      fun k hsrc _ hmem => ?_, fun k hdst _ hmem => ?_⟩
    · rw [weightedSets_getElem_left bs gs fallback G g k rfl]
      exact (mem_weightedLeftSet he hx).2 ⟨hsrc.symm, hmem⟩
    · rw [weightedSets_getElem_right bs gs fallback G g k rfl]
      exact (mem_weightedRightSet he hx).2 ⟨hdst.symm, hmem⟩
  ground_intro e x hx r₁ hr₁ r₂ hr₂ := by
    obtain rfl : r₁ = 0 := Nat.lt_one_iff.1 hr₁
    obtain rfl : r₂ = 0 := Nat.lt_one_iff.1 hr₂
    refine ⟨Nat.pair e.val x, mem_weightedGround.2 ⟨e.val, e.isLt, x, hx, rfl⟩,
      fun k hmem => ?_, fun k hmem => ?_⟩
    · rw [weightedSets_getElem_left bs gs fallback G g k rfl] at hmem
      obtain ⟨h, b⟩ := (mem_weightedLeftSet e.isLt hx).1 hmem
      exact ⟨h.symm, rfl, b⟩
    · rw [weightedSets_getElem_right bs gs fallback G g k rfl] at hmem
      obtain ⟨h, b⟩ := (mem_weightedRightSet e.isLt hx).1 hmem
      exact ⟨h.symm, rfl, b⟩

/-- Every weighted set system produced by `weightedSetSystemOf` is coverable when `β` is nonempty
and `bs`, `gs` enumerate all labels. -/
theorem weightedSetSystemOf_coverable [Nonempty β] {bs : List β} {gs : List γ} {fallback : γ}
    (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    (G : PartitionGadget γ) (g : Graph (β → γ)) :
    (weightedSetSystemOf bs gs fallback G g).Coverable :=
  (weightedModel bs gs fallback G g).coverable
    (weightedSideInfo_hasAll hbs_all _) (weightedSideInfo_hasAll hgs_all _)

/-- Completeness for `weightedSetSystemOf`: satisfiable Label Cover instances yield covers of total
weight at most `2 * g.edges.length`. -/
theorem weightedSetSystemOf_complete [DecidableEq γ]
    {bs : List β} {gs : List γ} {fallback : γ}
    (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    (hsat : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal) :
    (weightedSetSystemOf bs gs fallback G g).optCoverWeight ≤ 2 * g.edges.length := by
  obtain ⟨C, hC, hwt⟩ := (weightedModel bs gs fallback G g).complete
    (weightedSideInfo_hasAll hbs_all _) (weightedSideInfo_hasAll hgs_all _) hsat
  exact (WeightedSetSystem.optCoverWeight_le hC).trans hwt

/-- Soundness for an explicit weighted cover `C` of `weightedSetSystemOf`. -/
theorem weightedSetSystemOf_sound_of_isCover [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {bs : List β} {gs : List γ} {fallback : γ} {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t)
    (hsep : G.Separates t) {g : Graph (β → γ)} (hm : 0 < g.edges.length) {ρ : ℝ}
    {C : Finset (Fin (weightedSetSystemOf bs gs fallback G g).sets.length)}
    (hC : (weightedSetSystemOf bs gs fallback G g).IsCover C)
    (hwt : ((weightedSetSystemOf bs gs fallback G g).coverWeight C : ℝ) ≤
      ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal :=
  (weightedModel bs gs fallback G g).sound_of_isCover ht hsep hm hC hwt

/-- Soundness for the optimal weighted cover weight of `weightedSetSystemOf`. -/
theorem weightedSetSystemOf_sound [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {bs : List β} {gs : List γ} {fallback : γ} (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t) (hsep : G.Separates t)
    {g : Graph (β → γ)} (hm : 0 < g.edges.length) {ρ : ℝ}
    (hwt : ((weightedSetSystemOf bs gs fallback G g).optCoverWeight : ℝ) ≤
      ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  obtain ⟨C, hC, hCwt⟩ := WeightedSetSystem.exists_isCover_optCoverWeight
    (weightedSetSystemOf_coverable hbs_all hgs_all G g)
  exact weightedSetSystemOf_sound_of_isCover ht hsep hm hC (hCwt.symm ▸ hwt)

end Combinatorial

end SetCoverReduction

end Cslib.Complexity
