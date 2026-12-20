/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
public import CslibFrontier.Computability.PCP.Approximation.SetCover.PartitionGadget
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Combinatorial bipartite Set Cover model for Lund–Yannakakis / Feige reductions

Shared combinatorial core underlying both the weighted and unweighted Lund–Yannakakis / Feige
reductions ([LundYannakakis1994]; [Feige1998]) from encoded Label Cover (`Graph (β → γ)`) to Set
Cover:

1. **Label extraction (`exists_labelling_of_list_sets`)**: given candidate label sets
   `L u : Finset β`, `R v : Finset γ` with total degree-weighted size at most `ρ * (2 * m)` and a
   matching `(a, b) ∈ L u × R v` on every edge with `|L u| + |R v| ≤ t`, Markov's inequality and
   uniform random selection produce a deterministic labelling satisfying at least
   `(1 - 2 * ρ / t) * (4 / t ^ 2)` of the edges.
2. **Vertex degrees & bipartite cover model (`SideInfo`, `BipartiteCoverModel`)**: uniform
   completeness (`BipartiteCoverModel.complete`), coverability (`BipartiteCoverModel.coverable`),
   and soundness (`BipartiteCoverModel.sound_of_isCover`) across arbitrary weighted and unweighted
   encodings of the duplicated bipartite incidence structure.

## Main definitions

* `Cslib.Complexity.SetCoverReduction.leftVertices`,
  `Cslib.Complexity.SetCoverReduction.rightVertices`,
  `Cslib.Complexity.SetCoverReduction.degL`, `Cslib.Complexity.SetCoverReduction.degR`:
  deduplicated endpoint lists and left/right degrees of a Label Cover graph.
* `Cslib.Complexity.SetCoverReduction.SideInfo`,
  `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel`: abstract single-side and bipartite
  cover representations shared by the weighted and unweighted reductions.

## Main results

* `Cslib.Complexity.exists_labelling_of_list_sets`: randomized label extraction from small
  candidate label sets.
* `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel.coverable`,
  `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel.complete`,
  `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel.sound_of_isCover`: shared coverability,
  completeness, and soundness theorems for bipartite Set Cover reductions.

## References

* [C. Lund, M. Yannakakis, *On the hardness of approximating minimization
  problems*][LundYannakakis1994]
* [U. Feige, *A threshold of ln n for approximating set cover*][Feige1998]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded

/-! ### Core Label-Cover label extraction lemma -/

section LabelExtraction

private theorem exists_choice_sum_ge {α : Type} [DecidableEq α] [Nonempty α] {m : ℕ}
    (E : Finset (Fin m)) (vtx : Fin m → ℕ) (S : ℕ → Finset α) (tgt : Fin m → α)
    (htgt : ∀ i ∈ E, tgt i ∈ S (vtx i)) (w : Fin m → ℝ) :
    ∃ f : ℕ → α,
      ∑ i ∈ E, w i / (S (vtx i)).card ≤ ∑ i ∈ E.filter fun i => tgt i = f (vtx i), w i := by
  classical
  have hpick (u : ℕ) (hu : (S u).Nonempty) : ∃ a ∈ S u,
      ∑ i ∈ E.filter (vtx · = u), w i / (S (vtx i)).card ≤
        ∑ i ∈ (E.filter (vtx · = u)).filter (tgt · = a), w i :=
    Finset.exists_le_of_sum_le hu <| le_of_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul,
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
        ← Finset.sum_div, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hu.card_pos.ne')]
      exact (Finset.sum_fiberwise_of_maps_to (s := E.filter (vtx · = u)) (t := S u) (g := tgt)
        (f := w) fun i hi => (Finset.mem_filter.1 hi).2 ▸ htgt i (Finset.mem_filter.1 hi).1).symm
  let f (u : ℕ) : α := if hu : (S u).Nonempty then (hpick u hu).choose else Classical.arbitrary α
  refine ⟨f, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := E.image vtx) (g := vtx)
      fun _ => Finset.mem_image_of_mem _,
    ← Finset.sum_fiberwise_of_maps_to (t := E.image vtx) (g := vtx) fun i hi =>
      Finset.mem_image_of_mem _ (Finset.mem_filter.1 hi).1]
  refine Finset.sum_le_sum fun u hu => ?_
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hu
  have hne : (S (vtx i₀)).Nonempty := ⟨tgt i₀, htgt i₀ hi₀⟩
  have hfu : f (vtx i₀) = (hpick _ hne).choose := dite_eq_left hne
  refine (hpick _ hne).choose_spec.2.trans_eq (Finset.sum_congr ?_ fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, by rw [h2, hfu, h3]⟩, h2⟩,
    fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, by rwa [h2, hfu] at h3⟩⟩

/-- **Core Lund–Yannakakis label-extraction lemma**: given candidate label sets `L u : Finset β`
and `R v : Finset γ` such that every edge `(u, v)` with `|L u| + |R v| ≤ t` has a matching pair
`(a, b) ∈ L u × R v` and `∑ e, (|L e.src| + |R e.dst|) ≤ ρ * (2 * m)`, some deterministic
labelling satisfies at least `(1 - 2 * ρ / t) * (4 / t ^ 2)` of the edges of `g`. -/
theorem exists_labelling_of_list_sets {β γ : Type} [DecidableEq γ] [Nonempty β] [Nonempty γ]
    (g : Graph (β → γ)) (L : ℕ → Finset β) (R : ℕ → Finset γ) {t : ℕ} (ht : 0 < t)
    {ρ : ℝ} (hm : 0 < g.edges.length)
    (hmatch : ∀ i : Fin g.edges.length,
      (L (g.edges[i].src)).card + (R (g.edges[i].dst)).card ≤ t →
        ∃ a ∈ L (g.edges[i].src), ∃ b ∈ R (g.edges[i].dst), (g.edges[i].constraint) a = b)
    (hsum : ∑ i : Fin g.edges.length,
      (((L (g.edges[i].src)).card + (R (g.edges[i].dst)).card : ℕ) : ℝ) ≤
        ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  let m := g.edges.length
  have ht0 : (0 : ℝ) < t := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  let goodPred (i : Fin m) := (L g.edges[i].src).card + (R g.edges[i].dst).card ≤ t
  let goodEdges := Finset.univ.filter goodPred
  have hgood_card : (1 - 2 * ρ / t) * m ≤ goodEdges.card := by
    have hsplit : goodEdges.card + (Finset.univ.filter fun i => ¬goodPred i).card = m :=
      (Finset.card_filter_add_card_filter_not goodPred).trans (by simp [m])
    have hbad : ((Finset.univ.filter fun i => ¬goodPred i).card : ℝ) * t ≤ ρ * (2 * m) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun i hi => by
          exact_mod_cast (Nat.lt_of_not_le (Finset.mem_filter.1 hi).2).le).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hsum)
    have hdiv : ((Finset.univ.filter fun i => ¬goodPred i).card : ℝ) ≤ (2 * ρ / t) * m :=
      (le_div_iff₀ ht0).2 hbad |>.trans_eq (by ring)
    cast_linarith
  let aStar (i : Fin m) : β :=
    if hi : i ∈ goodEdges then (hmatch i (Finset.mem_filter.1 hi).2).choose
    else Classical.arbitrary β
  have hspec (i : Fin m) (hi : i ∈ goodEdges) :
      aStar i ∈ L g.edges[i].src ∧ g.edges[i].constraint (aStar i) ∈ R g.edges[i].dst :=
    let ⟨ha, _, hb, hab⟩ := (hmatch i (Finset.mem_filter.1 hi).2).choose_spec
    ⟨by simpa only [aStar, hi, ↓reduceDIte] using ha,
      by simpa only [aStar, hi, ↓reduceDIte, hab] using hb⟩
  obtain ⟨ℓ, hℓ⟩ := exists_choice_sum_ge goodEdges (fun i => g.edges[i].src) L aStar
    (fun i hi => (hspec i hi).1) (fun i => (1 : ℝ) / (R g.edges[i].dst).card)
  obtain ⟨r, hr⟩ := exists_choice_sum_ge (goodEdges.filter fun i => aStar i = ℓ g.edges[i].src)
    (fun i => g.edges[i].dst) R (fun i => g.edges[i].constraint (aStar i))
    (fun i hi => (hspec i (Finset.mem_filter.1 hi).1).2) (fun _ => 1)
  let σ (x : ℕ) : β × γ := (ℓ x, r x)
  have hsub : ((goodEdges.filter fun i => aStar i = ℓ g.edges[i].src).filter
      fun i => g.edges[i].constraint (aStar i) = r g.edges[i].dst) ⊆
      Finset.univ.filter fun i : Fin m => (g.toGraph projectionEval).Satisfies σ i := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (satisfies_toGraph_projectionEval_iff ..).2 <| by
      simp only [Finset.mem_filter, Fin.getElem_fin] at hi
      simpa only [σ, List.get_eq_getElem, ← hi.1.2] using hi.2⟩
  have hsat : (goodEdges.card : ℝ) * (4 / (t : ℝ) ^ 2) ≤
      (Finset.univ.filter fun i : Fin m => (g.toGraph projectionEval).Satisfies σ i).card := by
    refine le_trans ?_ ((hℓ.trans hr).trans (by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub)))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have hL : 0 < (L g.edges[i].src).card := Finset.card_pos.2 ⟨_, (hspec i hi).1⟩
    have hR : 0 < (R g.edges[i].dst).card := Finset.card_pos.2 ⟨_, (hspec i hi).2⟩
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm ((R _).card : ℝ), ← mul_assoc]
    exact_mod_cast (_root_.four_mul_le_sq_add _ _).trans
      (Nat.pow_le_pow_left (Finset.mem_filter.1 hi).2 2)
  have hcompl : ((g.toGraph projectionEval).unsatEdges σ).card +
      (Finset.univ.filter fun i : Fin m => (g.toGraph projectionEval).Satisfies σ i).card = m :=
    (add_comm _ _).trans ((Finset.card_filter_add_card_filter_not _).trans (by simp [m]))
  have h1' : (g.toGraph projectionEval).unsatVal * m ≤ _ := (le_div_iff₀ hm0).1 (by
    simpa [ConstraintGraph.unsatFrac, m] using
      ConstraintGraph.unsatVal_le (g.toGraph projectionEval) σ)
  exact le_of_mul_le_mul_right (by
    have := mul_le_mul_of_nonneg_right hgood_card (by positivity : (0 : ℝ) ≤ 4 / (t : ℝ) ^ 2)
    cast_linarith) hm0

end LabelExtraction

/-! ### Shared bipartite incidence structure and cover model -/

namespace SetCoverReduction

section Combinatorial

variable {β γ : Type}

/-- Deduplicated list of left endpoints appearing in `g.edges`. -/
@[expose] def leftVertices (g : Graph (β → γ)) : List ℕ :=
  (g.edges.map Edge.src).eraseDupsBy fun a b => decide (a = b)

/-- Deduplicated list of right endpoints appearing in `g.edges`. -/
@[expose] def rightVertices (g : Graph (β → γ)) : List ℕ :=
  (g.edges.map Edge.dst).eraseDupsBy fun a b => decide (a = b)

/-- Left degree of vertex `u` in `g.edges`. -/
@[expose] def degL (g : Graph (β → γ)) (u : ℕ) : ℕ :=
  g.edges.countP fun d => decide (d.src = u)

/-- Right degree of vertex `v` in `g.edges`. -/
@[expose] def degR (g : Graph (β → γ)) (v : ℕ) : ℕ :=
  g.edges.countP fun d => decide (d.dst = v)

/-- Membership characterization for `leftVertices g`. -/
theorem mem_leftVertices {g : Graph (β → γ)} {u : ℕ} :
    u ∈ leftVertices g ↔ ∃ d ∈ g.edges, d.src = u := by
  simp only [leftVertices, List.mem_eraseDupsBy_eq, List.mem_map]

/-- Membership characterization for `rightVertices g`. -/
theorem mem_rightVertices {g : Graph (β → γ)} {v : ℕ} :
    v ∈ rightVertices g ↔ ∃ d ∈ g.edges, d.dst = v := by
  simp only [rightVertices, List.mem_eraseDupsBy_eq, List.mem_map]

private theorem deg_pos_of_mem {g : Graph (β → γ)} {proj : Edge (β → γ) → ℕ} {u : ℕ}
    (hu : ∃ d ∈ g.edges, proj d = u) :
    0 < g.edges.countP (fun d => decide (proj d = u)) :=
  List.countP_pos_iff.2 (hu.imp fun _ ⟨hd, hdu⟩ => ⟨hd, decide_eq_true hdu⟩)

/-- Every vertex in `leftVertices g` has positive left degree. -/
theorem degL_pos_of_mem {g : Graph (β → γ)} {u : ℕ} (hu : u ∈ leftVertices g) :
    0 < degL g u :=
  deg_pos_of_mem (mem_leftVertices.1 hu)

/-- Every vertex in `rightVertices g` has positive right degree. -/
theorem degR_pos_of_mem {g : Graph (β → γ)} {v : ℕ} (hv : v ∈ rightVertices g) :
    0 < degR g v :=
  deg_pos_of_mem (mem_rightVertices.1 hv)

private theorem sum_map_eq_sum_countP_mul {α : Type*} (l : List α) (proj : α → ℕ)
    (S : Finset ℕ) (hS : ∀ x ∈ l, proj x ∈ S) (f : ℕ → ℕ) :
    (l.map fun x => f (proj x)).sum =
      ∑ u ∈ S, l.countP (fun x => decide (proj x = u)) * f u := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.countP_cons, add_mul, Finset.sum_add_distrib, hS x List.mem_cons_self,
      ih fun y hy => hS y (List.mem_cons_of_mem x hy), add_comm]

private theorem sum_over_edges_deg (g : Graph (β → γ)) (proj : Edge (β → γ) → ℕ)
    (V : Finset ℕ) (hV : ∀ d ∈ g.edges, proj d ∈ V) (f : ℕ → ℕ) :
    ∑ i : Fin g.edges.length, f (proj g.edges[i]) =
      ∑ u ∈ V, g.edges.countP (fun d => decide (proj d = u)) * f u := by
  rw [← sum_map_eq_sum_countP_mul g.edges proj V hV f, ← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_getElem (xs := g.edges), List.map_ofFn]
  rfl

private theorem sum_deg_eq_length (g : Graph (β → γ)) (proj : Edge (β → γ) → ℕ)
    (V : Finset ℕ) (hV : ∀ d ∈ g.edges, proj d ∈ V) :
    ∑ u ∈ V, g.edges.countP (fun d => decide (proj d = u)) = g.edges.length := by
  simpa using (sum_over_edges_deg g proj V hV (fun _ => 1)).symm

/-- Membership characterization for flat-maps filtering `g.edges` by an endpoint projection. -/
theorem mem_edgeFilter_flatMap (g : Graph (β → γ)) (fallback : γ)
    (proj : Edge (β → γ) → ℕ) (u : ℕ) (body : ℕ → Edge (β → γ) → List ℕ) (z : ℕ) :
    z ∈ ((List.range g.edges.length).flatMap fun e =>
        let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
        if proj d = u then body e d else []) ↔
      ∃ (e : ℕ) (he : e < g.edges.length), proj (g.edges[e]'he) = u ∧
        z ∈ body e (g.edges[e]'he) := by
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨fun ⟨e, he, hz⟩ => ?_, fun ⟨e, he, h, hz⟩ => ⟨e, he, ?_⟩⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some] at hz
    split_ifs at hz with h
    · exact ⟨e, he, h, hz⟩
    · cases hz
  · simp [he, h, hz]

/-- Abstract single-side representation of vertices, copy counts, set weights, and indexed
candidate items for bipartite Set Cover reductions. -/
structure SideInfo (α : Type) where
  /-- Support set of vertices on this side. -/
  V : Finset ℕ
  /-- Vertex degree on this side. -/
  deg : ℕ → ℕ
  /-- Number of vertex copies per vertex (`1` in weighted, `deg` in unweighted). -/
  copies : ℕ → ℕ
  /-- Weight per set belonging to vertex `v` (`deg v` in weighted, `1` in unweighted). -/
  wt : ℕ → ℕ
  /-- Total number of candidate sets on this side. -/
  n : ℕ
  /-- Vertex index attached to candidate index `k : Fin n`. -/
  vertex : Fin n → ℕ
  /-- Copy index attached to candidate index `k : Fin n`. -/
  copy : Fin n → ℕ
  /-- Label attached to candidate index `k : Fin n`. -/
  label : Fin n → α
  /-- Every candidate item belongs to a vertex in `V` with valid copy index. -/
  item_mem : ∀ k : Fin n, vertex k ∈ V ∧ copy k < copies (vertex k)
  /-- Every vertex in `V` has at least one copy. -/
  copies_pos : ∀ v ∈ V, 0 < copies v
  /-- Copies times weight equals vertex degree. -/
  copies_mul_wt : ∀ v ∈ V, copies v * wt v = deg v

/-- Predicate asserting that every `(vertex, copy, label)` triple appears in `S`. -/
@[expose] def SideInfo.HasAll {α : Type} (S : SideInfo α) : Prop :=
  ∀ v ∈ S.V, ∀ r < S.copies v, ∀ a : α,
    ∃ k : Fin S.n, S.vertex k = v ∧ S.copy k = r ∧ S.label k = a

private theorem SideInfo.chooseCover {α : Type} (S : SideInfo α) (hAll : S.HasAll) (lab : ℕ → α) :
    ∃ C : Finset (Fin S.n),
      (∀ v ∈ S.V, ∀ r < S.copies v,
        ∃ k ∈ C, S.vertex k = v ∧ S.copy k = r ∧ S.label k = lab v) ∧
      ∑ k ∈ C, S.wt (S.vertex k) ≤ ∑ v ∈ S.V, S.deg v := by
  classical
  let pick (p : Σ v : ↥S.V, Fin (S.copies v.val)) : Fin S.n :=
    (hAll p.1.val p.1.property p.2.val p.2.isLt (lab p.1.val)).choose
  have hspec (p : Σ v : ↥S.V, Fin (S.copies v.val)) :
      S.vertex (pick p) = p.1.val ∧ S.copy (pick p) = p.2.val ∧ S.label (pick p) = lab p.1.val :=
    (hAll p.1.val p.1.property p.2.val p.2.isLt (lab p.1.val)).choose_spec
  refine ⟨Finset.univ.image pick, fun v hv r hr =>
    ⟨pick ⟨⟨v, hv⟩, ⟨r, hr⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hspec _⟩,
    (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans_eq ?_⟩
  rw [Fintype.sum_sigma]
  exact (Finset.sum_congr rfl fun v _ => by
    simpa [(hspec _).1] using S.copies_mul_wt v.val v.property).trans
    (Finset.sum_coe_sort S.V S.deg)

private theorem SideInfo.exists_candOfCover {α : Type} (S : SideInfo α) (Sub : Finset (Fin S.n)) :
    ∃ (cand : ℕ → Finset α) (rStar : ℕ → ℕ),
      (∀ v ∈ S.V, rStar v < S.copies v) ∧
      (∀ k ∈ Sub, S.copy k = rStar (S.vertex k) → S.label k ∈ cand (S.vertex k)) ∧
      ∑ v ∈ S.V, S.deg v * (cand v).card ≤ ∑ k ∈ Sub, S.wt (S.vertex k) := by
  classical
  let rep (v r : ℕ) : Finset α :=
    ((Sub.filter fun k => S.vertex k = v).filter fun k => S.copy k = r).image S.label
  have hmin (v : ℕ) (hv : v ∈ S.V) := Finset.exists_min_image (Finset.range (S.copies v))
    (fun r => (rep v r).card) ⟨0, Finset.mem_range.2 (S.copies_pos v hv)⟩
  let rStar (v : ℕ) : ℕ := if hv : v ∈ S.V then (hmin v hv).choose else 0
  refine ⟨fun v => rep v (rStar v), rStar,
    fun v hv => by simpa only [rStar, hv, ↓reduceDIte] using
      Finset.mem_range.1 (hmin v hv).choose_spec.1,
    fun k hk hr => Finset.mem_image.2 ⟨k, Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨hk, rfl⟩, hr⟩, rfl⟩, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Sub) (t := S.V) (fun k _ => (S.item_mem k).1)]
  refine Finset.sum_le_sum fun v hv =>
    (show S.deg v * (rep v (rStar v)).card = S.wt v * ∑ _r ∈ Finset.range (S.copies v),
      (rep v (rStar v)).card by simp [← S.copies_mul_wt v hv, mul_assoc, mul_left_comm]).trans_le
      ((Nat.mul_le_mul_left _ (Finset.sum_le_sum fun r hr => le_trans (by
        simpa only [rStar, hv, ↓reduceDIte] using (hmin v hv).choose_spec.2 r hr)
        Finset.card_image_le)).trans_eq ?_)
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.2 fun k hk =>
      Finset.mem_range.2 ((Finset.mem_filter.1 hk).2 ▸ (S.item_mem k).2),
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]

/-- Abstract bipartite Set Cover model capturing both the weighted and unweighted Lund–Yannakakis /
Feige reductions over Label Cover graph `g` and partition gadget `G`. -/
structure BipartiteCoverModel {β γ : Type} (g : Graph (β → γ)) (G : PartitionGadget γ) where
  /-- Ground universe list of the set system. -/
  ground : List ℕ
  /-- Total number of candidate sets (`left.n + right.n`). -/
  numSets : ℕ
  /-- Membership predicate `mem z i` (`z` belongs to candidate set `i`). -/
  mem : ℕ → Fin numSets → Prop
  /-- Weight assigned to candidate set `i`. -/
  weight : Fin numSets → ℕ
  /-- Left-side candidate-set descriptor. -/
  left : SideInfo β
  /-- Right-side candidate-set descriptor. -/
  right : SideInfo γ
  /-- Left vertex set matches `leftVertices g`. -/
  hVL : left.V = (leftVertices g).toFinset
  /-- Right vertex set matches `rightVertices g`. -/
  hVR : right.V = (rightVertices g).toFinset
  /-- Left degrees match `degL g`. -/
  hdegL : left.deg = degL g
  /-- Right degrees match `degR g`. -/
  hdegR : right.deg = degR g
  /-- Total number of sets equals `left.n + right.n`. -/
  numSets_eq : numSets = left.n + right.n
  /-- Left candidate set weights match `left.wt`. -/
  weight_left : ∀ k : Fin left.n,
    weight ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) numSets_eq.symm⟩ =
      left.wt (left.vertex k)
  /-- Right candidate set weights match `right.wt`. -/
  weight_right : ∀ k : Fin right.n,
    weight ⟨left.n + k.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) numSets_eq.symm⟩ =
      right.wt (right.vertex k)
  /-- Every ground element arises from some `(edge, gadget element, copy pair)` covered by matching
  left/right sets. -/
  ground_elim : ∀ z ∈ ground,
    ∃ e : Fin g.edges.length, ∃ x < G.size,
      ∃ r₁ < left.copies g.edges[e].src, ∃ r₂ < right.copies g.edges[e].dst,
        (∀ k : Fin left.n, left.vertex k = g.edges[e].src → left.copy k = r₁ →
          G.mem x (g.edges[e].constraint (left.label k)) = false →
          mem z ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) numSets_eq.symm⟩) ∧
        (∀ k : Fin right.n, right.vertex k = g.edges[e].dst → right.copy k = r₂ →
          G.mem x (right.label k) = true →
          mem z ⟨left.n + k.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) numSets_eq.symm⟩)
  /-- Every `(edge, gadget element, copy pair)` is realized by a ground element only covered by
  consistent left/right labels. -/
  ground_intro : ∀ (e : Fin g.edges.length) (x : ℕ), x < G.size →
    ∀ r₁ < left.copies g.edges[e].src, ∀ r₂ < right.copies g.edges[e].dst,
      ∃ z ∈ ground,
        (∀ k : Fin left.n,
          mem z ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) numSets_eq.symm⟩ →
          left.vertex k = g.edges[e].src ∧ left.copy k = r₁ ∧
          G.mem x (g.edges[e].constraint (left.label k)) = false) ∧
        (∀ k : Fin right.n,
          mem z ⟨left.n + k.val,
            Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) numSets_eq.symm⟩ →
          right.vertex k = g.edges[e].dst ∧ right.copy k = r₂ ∧
          G.mem x (right.label k) = true)

private def BipartiteCoverModel.idxL {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.left.n) : Fin M.numSets :=
  ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) M.numSets_eq.symm⟩

private def BipartiteCoverModel.idxR {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.right.n) : Fin M.numSets :=
  ⟨M.left.n + k.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) M.numSets_eq.symm⟩

private def BipartiteCoverModel.idxEquiv {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) : Fin M.left.n ⊕ Fin M.right.n ≃ Fin M.numSets :=
  finSumFinEquiv.trans (finCongr M.numSets_eq.symm)

private theorem BipartiteCoverModel.idxEquiv_inl {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.left.n) :
    M.idxEquiv (Sum.inl k) = M.idxL k :=
  Fin.ext rfl

private theorem BipartiteCoverModel.idxEquiv_inr {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.right.n) :
    M.idxEquiv (Sum.inr k) = M.idxR k :=
  Fin.ext rfl

private theorem BipartiteCoverModel.src_mem_leftV {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (e : Fin g.edges.length) : g.edges[e].src ∈ M.left.V :=
  M.hVL ▸ List.mem_toFinset.2 (mem_leftVertices.2 ⟨g.edges[e], List.getElem_mem e.isLt, rfl⟩)

private theorem BipartiteCoverModel.dst_mem_rightV {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (e : Fin g.edges.length) : g.edges[e].dst ∈ M.right.V :=
  M.hVR ▸ List.mem_toFinset.2 (mem_rightVertices.2 ⟨g.edges[e], List.getElem_mem e.isLt, rfl⟩)

/-- Coverability of any complete bipartite Set Cover model when `β` is nonempty. -/
theorem BipartiteCoverModel.coverable [Nonempty β]
    {g : Graph (β → γ)} {G : PartitionGadget γ} (M : BipartiteCoverModel g G)
    (hL : M.left.HasAll) (hR : M.right.HasAll) :
    ∃ C : Finset (Fin M.numSets), ∀ z ∈ M.ground, ∃ i ∈ C, M.mem z i := by
  refine ⟨Finset.univ, fun z hz => ?_⟩
  obtain ⟨e, x, _, r₁, hr₁, r₂, hr₂, hcovL, hcovR⟩ := M.ground_elim z hz
  cases hbit : G.mem x (g.edges[e].constraint (Classical.arbitrary β))
  · obtain ⟨k, hk1, hk2, hk3⟩ := hL _ (M.src_mem_leftV e) r₁ hr₁ (Classical.arbitrary β)
    exact ⟨M.idxL k, Finset.mem_univ _, hcovL k hk1 hk2 (hk3.symm ▸ hbit)⟩
  · obtain ⟨k, hk1, hk2, hk3⟩ := hR _ (M.dst_mem_rightV e) r₂ hr₂ _
    exact ⟨M.idxR k, Finset.mem_univ _, hcovR k hk1 hk2 (hk3.symm ▸ hbit)⟩

/-- Completeness of a bipartite Set Cover model: a satisfiable Label Cover instance admits a
cover of total weight at most `2 * g.edges.length`. -/
theorem BipartiteCoverModel.complete [DecidableEq γ]
    {g : Graph (β → γ)} {G : PartitionGadget γ} (M : BipartiteCoverModel g G)
    (hL : M.left.HasAll) (hR : M.right.HasAll)
    (hsat : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal) :
    ∃ C : Finset (Fin M.numSets),
      (∀ z ∈ M.ground, ∃ i ∈ C, M.mem z i) ∧ ∑ i ∈ C, M.weight i ≤ 2 * g.edges.length := by
  classical
  obtain ⟨ℓ, r, hsat_edge⟩ := (satisfiable_toGraph_projectionEval_iff g).1
    ((ConstraintGraph.unsatVal_eq_zero_iff _).1
      (le_antisymm (by linarith) (ConstraintGraph.unsatVal_nonneg _)))
  obtain ⟨CL, hCL_cov, hCL_wt⟩ := M.left.chooseCover hL ℓ
  obtain ⟨CR, hCR_cov, hCR_wt⟩ := M.right.chooseCover hR r
  refine ⟨CL.image M.idxL ∪ CR.image M.idxR, fun z hz => ?_, ?_⟩
  · obtain ⟨e, x, _, r₁, hr₁, r₂, hr₂, hcovL, hcovR⟩ := M.ground_elim z hz
    cases hbit : G.mem x (g.edges[e].constraint (ℓ g.edges[e].src))
    · obtain ⟨k, hkCL, hk1, hk2, hk3⟩ := hCL_cov _ (M.src_mem_leftV e) r₁ hr₁
      exact ⟨M.idxL k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkCL),
        hcovL k hk1 hk2 (hk3.symm ▸ hbit)⟩
    · obtain ⟨k, hkCR, hk1, hk2, hk3⟩ := hCR_cov _ (M.dst_mem_rightV e) r₂ hr₂
      exact ⟨M.idxR k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkCR),
        hcovR k hk1 hk2 (hk3.symm ▸ hsat_edge g.edges[e] (List.getElem_mem e.isLt) ▸ hbit)⟩
  · have hwtL : ∑ i ∈ CL.image M.idxL, M.weight i ≤ g.edges.length :=
      (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans <| by
        simpa only [idxL, M.weight_left, M.hVL, M.hdegL, degL,
          sum_deg_eq_length g Edge.src _ fun d hd =>
            List.mem_toFinset.2 (mem_leftVertices.2 ⟨d, hd, rfl⟩)]
          using hCL_wt
    have hwtR : ∑ i ∈ CR.image M.idxR, M.weight i ≤ g.edges.length :=
      (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans <| by
        simpa only [idxR, M.weight_right, M.hVR, M.hdegR, degR,
          sum_deg_eq_length g Edge.dst _ fun d hd =>
            List.mem_toFinset.2 (mem_rightVertices.2 ⟨d, hd, rfl⟩)]
          using hCR_wt
    have := Finset.sum_union_inter (s₁ := CL.image M.idxL) (s₂ := CR.image M.idxR) (f := M.weight)
    omega

/-- Soundness of a bipartite Set Cover model: any cover of weight at most `ρ * (2 * m)` extracts
a Label Cover labelling satisfying at least `(1 - 2 * ρ / t) * (4 / t ^ 2)` of the edges. -/
theorem BipartiteCoverModel.sound_of_isCover [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {g : Graph (β → γ)} {G : PartitionGadget γ} (M : BipartiteCoverModel g G)
    {t : ℕ} (ht : 0 < t) (hsep : G.Separates t) (hm : 0 < g.edges.length) {ρ : ℝ}
    {C : Finset (Fin M.numSets)}
    (hC : ∀ z ∈ M.ground, ∃ i ∈ C, M.mem z i)
    (hwt : ((∑ i ∈ C, M.weight i : ℕ) : ℝ) ≤ ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  let SubL : Finset (Fin M.left.n) := Finset.univ.filter fun k => M.idxL k ∈ C
  let SubR : Finset (Fin M.right.n) := Finset.univ.filter fun k => M.idxR k ∈ C
  obtain ⟨L, r₁Star, hr₁Star, hL_mem, hsumL⟩ := M.left.exists_candOfCover SubL
  obtain ⟨R, r₂Star, hr₂Star, hR_mem, hsumR⟩ := M.right.exists_candOfCover SubR
  have hpart : (∑ k ∈ SubL, M.left.wt (M.left.vertex k)) +
      (∑ k ∈ SubR, M.right.wt (M.right.vertex k)) = ∑ i ∈ C, M.weight i := by
    rw [← Finset.univ_inter C, ← Finset.sum_ite_mem Finset.univ C M.weight,
      ← Fintype.sum_equiv M.idxEquiv
        (fun s => if M.idxEquiv s ∈ C then M.weight (M.idxEquiv s) else 0) _ (fun _ => rfl),
      Fintype.sum_sum_type, Finset.sum_filter, Finset.sum_filter]
    simp only [M.idxEquiv_inl, M.idxEquiv_inr, ← M.weight_left, ← M.weight_right, idxL, idxR]
  have hsum_nat : ∑ i : Fin g.edges.length, ((L g.edges[i].src).card + (R g.edges[i].dst).card) ≤
      ∑ i ∈ C, M.weight i := by
    rw [Finset.sum_add_distrib,
      sum_over_edges_deg g Edge.src _
        (fun d hd => List.mem_toFinset.2 (mem_leftVertices.2 ⟨d, hd, rfl⟩)) (fun u => (L u).card),
      sum_over_edges_deg g Edge.dst _
        (fun d hd => List.mem_toFinset.2 (mem_rightVertices.2 ⟨d, hd, rfl⟩)) (fun v => (R v).card)]
    exact (Nat.add_le_add (by simpa only [M.hVL, M.hdegL, degL] using hsumL)
      (by simpa only [M.hVR, M.hdegR, degR] using hsumR)).trans hpart.le
  refine exists_labelling_of_list_sets g L R ht hm (fun i hle => ?_)
    (le_trans (by exact_mod_cast hsum_nat) hwt)
  refine G.exists_eq_of_covers hsep g.edges[i].constraint _ _ hle fun x hx => ?_
  obtain ⟨z, hz, hbackL, hbackR⟩ := M.ground_intro i x hx
    (r₁Star _) (hr₁Star _ (M.src_mem_leftV i)) (r₂Star _) (hr₂Star _ (M.dst_mem_rightV i))
  obtain ⟨j, hjC, hjz⟩ := hC z hz
  obtain ⟨k | k, rfl⟩ := M.idxEquiv.surjective j
  · obtain ⟨hsrc, hr1, hmem⟩ := hbackL k hjz
    exact .inl ⟨M.left.label k,
      hsrc ▸ hL_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjC⟩) (hsrc.symm ▸ hr1), hmem⟩
  · obtain ⟨hdst, hr2, hmem⟩ := hbackR k hjz
    exact .inr ⟨M.right.label k,
      hdst ▸ hR_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjC⟩) (hdst.symm ▸ hr2), hmem⟩

end Combinatorial

end SetCoverReduction

end Cslib.Complexity
