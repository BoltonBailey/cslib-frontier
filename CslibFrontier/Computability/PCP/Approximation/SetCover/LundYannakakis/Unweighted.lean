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
# Unweighted Set Cover reduction from Label Cover

Combinatorial unweighted Set Cover reduction (`toSetCoverOf`) from Label Cover parameterized by
explicit label lists `bs`, `gs`, fallback label `fallback`, and partition gadget `G`, duplicating
each edge's gadget universe `degL g d.src * degR g d.dst` times to equalize vertex degrees.

## Main definitions

* `Cslib.Complexity.SetCoverReduction.setSystemOf`,
  `Cslib.Complexity.SetCoverReduction.toSetCoverOf`: unweighted set system and instance constructed
  from a Label Cover graph and partition gadget.

## Main results

* `Cslib.Complexity.SetCoverReduction.setSystemOf_ground_length_le`,
  `Cslib.Complexity.SetCoverReduction.setSystemOf_ground_length_ge`,
  `Cslib.Complexity.SetCoverReduction.setSystemOf_ground_length_pos`: upper and lower bounds on the
  ground universe size of `setSystemOf`.
* `Cslib.Complexity.SetCoverReduction.setSystemOf_coverable`,
  `Cslib.Complexity.SetCoverReduction.setSystemOf_complete`,
  `Cslib.Complexity.SetCoverReduction.setSystemOf_sound`: coverability, completeness, and
  soundness of `setSystemOf`.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded

namespace SetCoverReduction

section Combinatorial

variable {β γ : Type}

private def unweightedSideInfo {α : Type} (verts : List ℕ) (labels : List α)
    (deg : ℕ → ℕ) (hdeg_pos : ∀ v ∈ verts, 0 < deg v) : SideInfo α :=
  let items := verts.flatMap fun v => (List.range (deg v)).flatMap fun r => labels.map fun a =>
    (v, r, a)
  { V := verts.toFinset
    deg := deg
    copies := deg
    wt := fun _ => 1
    n := items.length
    vertex := fun k => items[k].1
    copy := fun k => items[k].2.1
    label := fun k => items[k].2.2
    item_mem := fun k => by
      obtain ⟨v, hv, heq⟩ := List.mem_flatMap.1 (List.getElem_mem k.isLt)
      obtain ⟨r, hr, heq2⟩ := List.mem_flatMap.1 heq
      obtain ⟨a, -, hpair⟩ := List.mem_map.1 heq2
      have hv' : items[k].1 = v := (congrArg Prod.fst hpair).symm
      have hr' : items[k].2.1 = r := (congrArg (fun p => p.2.1) hpair).symm
      exact ⟨List.mem_toFinset.2 (hv' ▸ hv), hv' ▸ hr' ▸ List.mem_range.1 hr⟩
    copies_pos := fun v hv => hdeg_pos v (List.mem_toFinset.1 hv)
    copies_mul_wt := fun _ _ => mul_one _ }

private theorem unweightedSideInfo_hasAll {α : Type} {verts : List ℕ} {labels : List α}
    (hlabels : ∀ a, a ∈ labels) (deg : ℕ → ℕ) (hdeg_pos : ∀ v ∈ verts, 0 < deg v) :
    (unweightedSideInfo verts labels deg hdeg_pos).HasAll := by
  intro v hv r hr a
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 (show (v, r, a) ∈ verts.flatMap fun v =>
      (List.range (deg v)).flatMap fun r => labels.map fun a => (v, r, a) from
    List.mem_flatMap.2 ⟨v, List.mem_toFinset.1 hv,
      List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨a, hlabels a, rfl⟩⟩⟩)
  exact ⟨⟨k, hk⟩, by simp [unweightedSideInfo, hget]⟩

/-- Ground elements for the unweighted Set Cover reduction: quadruples `(e, x, r₁, r₂)` encoded as
`Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂)` for each edge `e`, gadget element `x < G.size`, left copy
`r₁ < degL g e.src`, and right copy `r₂ < degR g e.dst`. -/
@[expose] def unweightedGround (fallback : γ) (G : PartitionGadget γ) (g : Graph (β → γ)) :
    List ℕ :=
  (List.range g.edges.length).flatMap fun e =>
    let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
    (List.range G.size).flatMap fun x =>
      (List.range (degL g d.src)).flatMap fun r₁ =>
        (List.range (degR g d.dst)).map fun r₂ =>
          Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂)

/-- Left candidate sets `(u, r₁, a)` in the unweighted reduction. -/
@[expose] def unweightedLeftSet (fallback : γ) (G : PartitionGadget γ) (g : Graph (β → γ))
    (u r₁ : ℕ) (a : β) : List ℕ :=
  (List.range g.edges.length).flatMap fun e =>
    let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
    if d.src = u then
      ((List.range G.size).filter fun x => !G.mem x (d.constraint a)).flatMap fun x =>
        (List.range (degR g d.dst)).map fun r₂ =>
          Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂)
    else []

/-- Right candidate sets `(v, r₂, b)` in the unweighted reduction. -/
@[expose] def unweightedRightSet (fallback : γ) (G : PartitionGadget γ) (g : Graph (β → γ))
    (v r₂ : ℕ) (b : γ) : List ℕ :=
  (List.range g.edges.length).flatMap fun e =>
    let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
    if d.dst = v then
      ((List.range G.size).filter fun x => G.mem x b).flatMap fun x =>
        (List.range (degL g d.src)).map fun r₁ =>
          Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂)
    else []

/-- Left item list `(u, r₁, a)` for the unweighted reduction. -/
@[expose] def unweightedLeftItems (bs : List β) (g : Graph (β → γ)) : List (ℕ × ℕ × β) :=
  (leftVertices g).flatMap fun u =>
    (List.range (degL g u)).flatMap fun r₁ =>
      bs.map fun a => (u, r₁, a)

/-- Right item list `(v, r₂, b)` for the unweighted reduction. -/
@[expose] def unweightedRightItems (gs : List γ) (g : Graph (β → γ)) : List (ℕ × ℕ × γ) :=
  (rightVertices g).flatMap fun v =>
    (List.range (degR g v)).flatMap fun r₂ =>
      gs.map fun b => (v, r₂, b)

/-- Unweighted set system constructed by the Lund–Yannakakis / Feige reduction. -/
@[expose] def setSystemOf (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ)) : SetSystem :=
  ⟨unweightedGround fallback G g,
    (unweightedLeftItems bs g).map
        (fun (u, r₁, a) => unweightedLeftSet fallback G g u r₁ a) ++
      (unweightedRightItems gs g).map
        (fun (v, r₂, b) => unweightedRightSet fallback G g v r₂ b)⟩

/-- Computable unweighted Set Cover reduction from Label Cover parameterized by explicit label
lists `bs`, `gs`, a fallback label `fallback : γ`, and a partition gadget `G`. -/
@[expose] def toSetCoverOf (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ)) : SetCoverInstance :=
  ⟨setSystemOf bs gs fallback G g, 2 * g.edges.length⟩

private theorem mem_unweightedGround {fallback : γ} {G : PartitionGadget γ}
    {g : Graph (β → γ)} {z : ℕ} :
    z ∈ unweightedGround fallback G g ↔
      ∃ e < g.edges.length, ∃ x < G.size,
        ∃ r₁ < degL g (g.edges.getD e ⟨0, 0, fun _ => fallback⟩).src,
          ∃ r₂ < degR g (g.edges.getD e ⟨0, 0, fun _ => fallback⟩).dst,
            Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂) = z := by
  simp only [unweightedGround, List.mem_flatMap, List.mem_map, List.mem_range]

private theorem mem_unweightedLeftSet {fallback : γ} {G : PartitionGadget γ} {g : Graph (β → γ)}
    {u r₁' : ℕ} {a : β} {e x r₁ r₂ : ℕ} (he : e < g.edges.length) (hx : x < G.size)
    (hr₂ : r₂ < degR g g.edges[e].dst) :
    Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂) ∈ unweightedLeftSet fallback G g u r₁' a ↔
      g.edges[e].src = u ∧ r₁ = r₁' ∧ G.mem x (g.edges[e].constraint a) = false := by
  dsimp only [unweightedLeftSet]
  rw [mem_edgeFilter_flatMap g fallback Edge.src u (fun e d =>
    ((List.range G.size).filter fun x => !G.mem x (d.constraint a)).flatMap fun x =>
      (List.range (degR g d.dst)).map fun r₂ => Nat.pair (Nat.pair e x) (Nat.pair r₁' r₂))]
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, Bool.not_eq_true', List.mem_map,
    Nat.pair_eq_pair]
  exact ⟨fun ⟨_, _, hsrc, _, ⟨_, hx'⟩, _, _, ⟨rfl, rfl⟩, hr, rfl⟩ => ⟨hsrc, hr.symm, hx'⟩,
    fun ⟨hsrc, h, hmem⟩ => ⟨e, he, hsrc, x, ⟨hx, hmem⟩, r₂, hr₂, ⟨rfl, rfl⟩, h.symm, rfl⟩⟩

private theorem mem_unweightedRightSet {fallback : γ} {G : PartitionGadget γ} {g : Graph (β → γ)}
    {v r₂' : ℕ} {b : γ} {e x r₁ r₂ : ℕ} (he : e < g.edges.length) (hx : x < G.size)
    (hr₁ : r₁ < degL g g.edges[e].src) :
    Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂) ∈ unweightedRightSet fallback G g v r₂' b ↔
      g.edges[e].dst = v ∧ r₂ = r₂' ∧ G.mem x b = true := by
  dsimp only [unweightedRightSet]
  rw [mem_edgeFilter_flatMap g fallback Edge.dst v (fun e d =>
    ((List.range G.size).filter fun x => G.mem x b).flatMap fun x =>
      (List.range (degL g d.src)).map fun r₁ => Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂'))]
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, Nat.pair_eq_pair]
  exact ⟨fun ⟨_, _, hdst, _, ⟨_, hx'⟩, _, _, ⟨rfl, rfl⟩, rfl, hr⟩ => ⟨hdst, hr.symm, hx'⟩,
    fun ⟨hdst, h, hmem⟩ => ⟨e, he, hdst, x, ⟨hx, hmem⟩, r₁, hr₁, ⟨rfl, rfl⟩, rfl, h.symm⟩⟩

/-- Upper bound on the ground universe length of `setSystemOf`. -/
theorem setSystemOf_ground_length_le {bs : List β} {gs : List γ} {fallback : γ}
    {G : PartitionGadget γ} {g : Graph (β → γ)} :
    (setSystemOf bs gs fallback G g).ground.length ≤ g.edges.length ^ 3 * G.size := by
  simp only [setSystemOf, unweightedGround, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  exact (List.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul
    List.countP_le_length List.countP_le_length)).trans_eq (by
      simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
      ring)

/-- Lower bound on the ground universe length of `setSystemOf` when `g` has at least one edge. -/
theorem setSystemOf_ground_length_ge {bs : List β} {gs : List γ} {fallback : γ}
    {G : PartitionGadget γ} {g : Graph (β → γ)} (hm : 0 < g.edges.length) :
    G.size ≤ (setSystemOf bs gs fallback G g).ground.length := by
  simp only [setSystemOf, unweightedGround, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have hr₁ := degL_pos_of_mem (mem_leftVertices.2 ⟨g.edges[0], List.getElem_mem hm, rfl⟩)
  have hr₂ := degR_pos_of_mem (mem_rightVertices.2 ⟨g.edges[0], List.getElem_mem hm, rfl⟩)
  have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e =>
    G.size * (degL g (g.edges.getD e ⟨0, 0, fun _ => fallback⟩).src *
      degR g (g.edges.getD e ⟨0, 0, fun _ => fallback⟩).dst)) (List.mem_range.2 hm))
  exact (Nat.le_mul_of_pos_right G.size (by positivity : 0 < degL g _ * degR g _)).trans
    (by simpa [hm] using hmem)

/-- Positivity of the ground universe length of `setSystemOf` for nonempty graphs and gadgets. -/
theorem setSystemOf_ground_length_pos {bs : List β} {gs : List γ} {fallback : γ}
    {G : PartitionGadget γ} {g : Graph (β → γ)}
    (hm : 0 < g.edges.length) (hG : 0 < G.size) :
    0 < (setSystemOf bs gs fallback G g).ground.length :=
  hG.trans_le (setSystemOf_ground_length_ge hm)

private theorem unweightedSets_getElem_left (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    {i : Fin (setSystemOf bs gs fallback G g).sets.length}
    (k : Fin (unweightedLeftItems bs g).length) (hi : (i : ℕ) = k) :
    (setSystemOf bs gs fallback G g).sets[i] =
      unweightedLeftSet fallback G g (unweightedLeftItems bs g)[k].1
        (unweightedLeftItems bs g)[k].2.1 (unweightedLeftItems bs g)[k].2.2 := by
  rw [Fin.getElem_fin]
  simp [hi, setSystemOf, k.isLt]

private theorem unweightedSets_getElem_right (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    {i : Fin (setSystemOf bs gs fallback G g).sets.length}
    (k : Fin (unweightedRightItems gs g).length)
    (hi : (i : ℕ) = (unweightedLeftItems bs g).length + k) :
    (setSystemOf bs gs fallback G g).sets[i] =
      unweightedRightSet fallback G g (unweightedRightItems gs g)[k].1
        (unweightedRightItems gs g)[k].2.1 (unweightedRightItems gs g)[k].2.2 := by
  rw [Fin.getElem_fin]
  simp [hi, setSystemOf]

private abbrev unweightedModel (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) (g : Graph (β → γ)) : BipartiteCoverModel g G where
  ground := (setSystemOf bs gs fallback G g).ground
  numSets := (setSystemOf bs gs fallback G g).sets.length
  mem z i := z ∈ (setSystemOf bs gs fallback G g).sets[i]
  weight _ := 1
  left := unweightedSideInfo (leftVertices g) bs (degL g) (fun _ => degL_pos_of_mem)
  right := unweightedSideInfo (rightVertices g) gs (degR g) (fun _ => degR_pos_of_mem)
  hVL := rfl
  hVR := rfl
  hdegL := rfl
  hdegR := rfl
  numSets_eq := by
    simp [setSystemOf, unweightedSideInfo, unweightedLeftItems, unweightedRightItems]
  weight_left _ := rfl
  weight_right _ := rfl
  ground_elim z hz := by
    obtain ⟨e, he, x, hx, r₁, hr₁, r₂, hr₂, rfl⟩ := mem_unweightedGround.1 hz
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some] at hr₁ hr₂
    refine ⟨⟨e, he⟩, x, hx, r₁, hr₁, r₂, hr₂, fun k hsrc hr₁' hmem => ?_,
      fun k hdst hr₂' hmem => ?_⟩
    · rw [unweightedSets_getElem_left bs gs fallback G g k rfl]
      exact (mem_unweightedLeftSet he hx hr₂).2 ⟨hsrc.symm, hr₁'.symm, hmem⟩
    · rw [unweightedSets_getElem_right bs gs fallback G g k rfl]
      exact (mem_unweightedRightSet he hx hr₁).2 ⟨hdst.symm, hr₂'.symm, hmem⟩
  ground_intro e x hx r₁ hr₁ r₂ hr₂ := by
    refine ⟨Nat.pair (Nat.pair e.val x) (Nat.pair r₁ r₂), mem_unweightedGround.2
      ⟨e.val, e.isLt, x, hx, r₁, by simpa [e.isLt, unweightedSideInfo] using hr₁,
        r₂, by simpa [e.isLt, unweightedSideInfo] using hr₂, rfl⟩,
      fun k hmem => ?_, fun k hmem => ?_⟩
    · rw [unweightedSets_getElem_left bs gs fallback G g k rfl] at hmem
      obtain ⟨h, r, b⟩ := (mem_unweightedLeftSet e.isLt hx hr₂).1 hmem
      exact ⟨h.symm, r.symm, b⟩
    · rw [unweightedSets_getElem_right bs gs fallback G g k rfl] at hmem
      obtain ⟨h, r, b⟩ := (mem_unweightedRightSet e.isLt hx hr₁).1 hmem
      exact ⟨h.symm, r.symm, b⟩

/-- Every unweighted set system produced by `setSystemOf` is coverable when `β` is nonempty and
`bs`, `gs` enumerate all labels. -/
theorem setSystemOf_coverable [Nonempty β] {bs : List β} {gs : List γ} {fallback : γ}
    (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    (G : PartitionGadget γ) (g : Graph (β → γ)) :
    (setSystemOf bs gs fallback G g).Coverable :=
  (unweightedModel bs gs fallback G g).coverable
    (unweightedSideInfo_hasAll hbs_all (degL g) (fun _ => degL_pos_of_mem))
    (unweightedSideInfo_hasAll hgs_all (degR g) (fun _ => degR_pos_of_mem))

/-- Completeness for `setSystemOf`: satisfiable Label Cover instances yield covers of size at most
`2 * g.edges.length`. -/
theorem setSystemOf_complete [DecidableEq γ]
    {bs : List β} {gs : List γ} {fallback : γ}
    (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    (hsat : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal) :
    (setSystemOf bs gs fallback G g).optCoverSize ≤ 2 * g.edges.length := by
  obtain ⟨C, hC, hcard⟩ := (unweightedModel bs gs fallback G g).complete
    (unweightedSideInfo_hasAll hbs_all _ fun _ => degL_pos_of_mem)
    (unweightedSideInfo_hasAll hgs_all _ fun _ => degR_pos_of_mem) hsat
  exact (SetSystem.optCoverSize_le hC).trans (by simpa [unweightedModel] using hcard)

/-- Soundness for an explicit cover `C` of `setSystemOf`. -/
theorem setSystemOf_sound_of_isCover [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {bs : List β} {gs : List γ} {fallback : γ} {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t)
    (hsep : G.Separates t) {g : Graph (β → γ)} (hm : 0 < g.edges.length) {ρ : ℝ}
    {C : Finset (Fin (setSystemOf bs gs fallback G g).sets.length)}
    (hC : (setSystemOf bs gs fallback G g).IsCover C)
    (hcard : (C.card : ℝ) ≤ ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal :=
  (unweightedModel bs gs fallback G g).sound_of_isCover ht hsep hm hC
    (by simpa [unweightedModel] using hcard)

/-- Soundness for the optimal cover size of `setSystemOf`. -/
theorem setSystemOf_sound [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {bs : List β} {gs : List γ} {fallback : γ} (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t) (hsep : G.Separates t)
    {g : Graph (β → γ)} (hm : 0 < g.edges.length) {ρ : ℝ}
    (hcard : ((setSystemOf bs gs fallback G g).optCoverSize : ℝ) ≤ ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  obtain ⟨C, hC, hCcard⟩ := SetSystem.exists_isCover_optCoverSize
    (setSystemOf_coverable hbs_all hgs_all G g)
  exact setSystemOf_sound_of_isCover ht hsep hm hC (hCcard.symm ▸ hcard)

end Combinatorial

end SetCoverReduction

end Cslib.Complexity
