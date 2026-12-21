/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Cochain
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.SwapWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local minimality, slack greedy descent, and the non-abelian Bianchi bound

Constants, local edge-vote weights, slack local minimality (`IsLocallyMinimal`), Step 1 (slack
greedy descent), and Step 2 (non-abelian Bianchi edge-link lower bound) for local-to-global
non-abelian `1`-cosystolic expansion on two-sided local spectral expanders.

## Main definitions

* `Cslib.HighDimExpander.cosysAlpha`, `cosysDistFactor`, `cosysThreshold`, `cosysSpectralBound`:
  explicit numerical constants `α = 1 / (4 × 10⁷)`, `C₀ = 4 / (3 α)`, `δ₀ = β₀ α / 80`, and
  `λ_cosys = min(10⁻¹¹, β₀ √α / (80 √3))`.
* `Cslib.HighDimExpander.WeightedPureComplex.edgeVoteWeight`: probability weight of the local
  edge vote `φ(u, z) * φ(z, w) = γ`.
* `Cslib.HighDimExpander.WeightedPureComplex.IsLocallyMinimal`: `Prop`-valued structure packaging
  slack local optimality under single-edge flips (`edgeVoteWeight_le`) and heavy-vertex star
  decoding (`star_decoding_gt`).

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.edgeVoteWeight_self`: the self-vote weight of
  `φ(u, w)` equals `1 - ρ_φ({u, w})`.
* `Cslib.HighDimExpander.WeightedPureComplex.exists_locallyMinimal`: slack greedy descent produces
  a locally minimal `φ*` within distance `C₀ * (wt(δφ) - wt(δφ*))`.
* `Cslib.HighDimExpander.WeightedPureComplex.bianchi_vote_eq`: non-abelian Bianchi identity on a
  `4`-face `{v, u, w, z}`.
* `Cslib.HighDimExpander.WeightedPureComplex.bad_triangle_of_unique_bad_edge`: non-abelian
  conjugation rule showing that a link triangle `{u, w, z}` with a unique bad vertical triangle
  above its edges is itself bad.
* `Cslib.HighDimExpander.WeightedPureComplex.bianchi_edge_link_bound`: edge-link lower bound
  `p_bad + p_{B_v} ≥ (4/5)(1 - λ) ρ({v, u})`.

## Implementation notes

`IsLocallyMinimal` is modeled as a `Prop`-valued `structure` with named fields `edgeVoteWeight_le`
and `star_decoding_gt` rather than a raw conjunction, so Move 1 and Move 2 optimality conditions are
accessed by name without tuple projections. The singleton-level summation identity
`PureComplex.sum_verts_eq_sum_level_one` is exposed `protected` for reuse in link-counting proofs.
-/

@[expose] public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

section Constants

/-- Heavy-vertex threshold `α = 1 / (4 × 10⁷)` for non-abelian local-to-global decoding. -/
noncomputable def cosysAlpha : ℝ := 1 / 40000000

/-- Explicit distance-to-cocycle constant `C₀ = 4 / (3 α) = 16 × 10⁷ / 3`. -/
noncomputable def cosysDistFactor : ℝ := 4 / (3 * cosysAlpha)

/-- Defect-weight threshold `δ₀(β₀) = β₀ * α / 80`. -/
noncomputable def cosysThreshold (β₀ : ℝ) : ℝ := β₀ * cosysAlpha / 80

/-- Local spectral expansion threshold `λ_cosys(β₀) = min(10⁻¹¹, β₀ √α / (80 √3))`. -/
noncomputable def cosysSpectralBound (β₀ : ℝ) : ℝ :=
  min (1 / 100000000000) (β₀ * Real.sqrt cosysAlpha / (80 * Real.sqrt 3))

/-- Positivity of `cosysAlpha`. -/
theorem cosysAlpha_pos : 0 < cosysAlpha := by
  unfold cosysAlpha
  norm_num

/-- Positivity of `cosysDistFactor`. -/
theorem cosysDistFactor_pos : 0 < cosysDistFactor := by
  unfold cosysDistFactor cosysAlpha
  norm_num

/-- Numeric comparison `10 / 3 ≤ cosysDistFactor`. -/
theorem ten_div_three_le_cosysDistFactor : (10 : ℝ) / 3 ≤ cosysDistFactor := by
  unfold cosysDistFactor cosysAlpha
  norm_num

end Constants

/-- Summing over `X.verts` via singletons equals summing over `X.level 1`. -/
protected theorem PureComplex.sum_verts_eq_sum_level_one {α : Type*} [DecidableEq α] {d : ℕ}
    {M : Type*} [AddCommMonoid M] (X : PureComplex α d) (f : Finset α → M) :
    ∑ z ∈ X.verts, f {z} = ∑ s ∈ X.level 1, f s := by
  refine sum_bij (fun z _ => {z})
    (fun z hz => PureComplex.mem_level.mpr ⟨X.mem_verts_iff.mp hz, card_singleton z⟩)
    (fun _ _ _ _ h => singleton_injective h) ?_ (fun _ _ => rfl)
  intro s hs
  obtain ⟨hsf, hsc⟩ := PureComplex.mem_level.mp hs
  obtain ⟨z, rfl⟩ := card_eq_one.mp hsc
  exact ⟨z, X.mem_verts_iff.mpr hsf, rfl⟩

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ} {Γ : Type*} [Group Γ]

open Classical in
/-- Local vote weight `Pr_{z ∼ μ_{e, 1}}[φ(u, z) * φ(z, w) = γ]` for oriented edge `(u, w)`. -/
noncomputable def edgeVoteWeight (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (u w : α) (γ : Γ) : ℝ :=
  ∑ s ∈ W.complex.linkLevel {u, w} 1,
    W.condWeight 2 {u, w} 1 s * (if ∃ z, s = {z} ∧ φ.val u z * φ.val z w = γ then 1 else 0)

/-- At `γ = φ(u, w)`, a triangle `{u, w, z}` is flat iff the vote `φ(u, z) * φ(z, w)` equals
`φ(u, w)`. -/
private theorem vote_eq_iff_not_bad (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {u w z : α} (ht : ({u, w, z} : Finset α) ∈ W.complex.level 3) :
    φ.val u z * φ.val z w = φ.val u w ↔ ({u, w, z} : Finset α) ∉ φ.badTriangles := by
  rw [Cochain1.mem_badTriangles]
  simp only [ht, true_and, not_not, Cochain1.isFlatTriangle_iff_triple φ ht]
  let he := (Cochain1.edges_of_mem_level_three ht).2.2.2.2
  have hz1 : φ.val w z = (φ.val z w)⁻¹ := φ.inv_symm (pair_comm w z ▸ he.1)
  have hz2 : φ.val z u = (φ.val u z)⁻¹ := φ.inv_symm (pair_comm z u ▸ he.2)
  rw [hz1, hz2, mul_assoc, ← mul_inv_rev, mul_inv_eq_one, eq_comm]

/-- For `e = {u, w} ∈ X(2)` (`3 ≤ d`), the vote weight of `φ(u, w)` equals `1 - ρ_φ(e)`. -/
theorem edgeVoteWeight_self (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {u w : α} (he : ({u, w} : Finset α) ∈ W.complex.level 2) :
    W.edgeVoteWeight φ u w (φ.val u w) = 1 - W.edgeDefect φ {u, w} := by
  classical
  have hsum : W.edgeVoteWeight φ u w (φ.val u w) + W.edgeDefect φ {u, w} =
      ∑ s ∈ W.complex.linkLevel {u, w} 1, W.condWeight 2 {u, w} 1 s := by
    unfold edgeVoteWeight edgeDefect
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨_, hdisj, hunion, hcard⟩ := PureComplex.mem_linkLevel.mp hs
    obtain ⟨z, rfl⟩ := card_eq_one.mp hcard
    have htri_eq : ({u, w} : Finset α) ∪ {z} = {u, w, z} := by
      rw [union_comm, singleton_union, insert_comm, pair_comm z w]
    have ht : ({u, w, z} : Finset α) ∈ W.complex.level 3 :=
      PureComplex.mem_level.mpr ⟨(union_comm {u, w} {z} ▸ htri_eq) ▸ hunion, by
        rw [← htri_eq, union_comm, card_union_of_disjoint hdisj, card_singleton,
          (PureComplex.mem_level.mp he).2]⟩
    simp only [singleton_inj, exists_eq_left', vote_eq_iff_not_bad W φ ht, ← htri_eq]
    split_ifs <;> simp
  rw [W.sum_condWeight_eq_one (r := 2) (t := 1) hd he] at hsum
  linarith

/-- Slack local minimality (`IsLocallyMinimal`): neither Move 1 (single-edge flip with slack
`τ = 1/10`) nor Move 2 (heavy-vertex star decoding with `μ_v ≥ α` halving `μ_v`) applies to `φ`. -/
structure IsLocallyMinimal (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) : Prop where
  /-- Move 1 optimality: no single-edge flip improves the edge vote weight by more than `1/10`. -/
  edgeVoteWeight_le : ∀ {u w : α}, ({u, w} : Finset α) ∈ W.complex.level 2 →
    ∀ γ : Γ, W.edgeVoteWeight φ u w γ ≤ 1 - W.edgeDefect φ {u, w} + 1 / 10
  /-- Move 2 optimality: no heavy-vertex star decoding (`μ_v ≥ cosysAlpha`) halves `μ_v`. -/
  star_decoding_gt : ∀ {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1),
    cosysAlpha ≤ W.vertexStarDefect φ v →
    ∀ g' : α → Γ, (1 / 2 : ℝ) * W.vertexStarDefect φ v <
      (W.link 1 {v} hv).cochainDist (φ.restrictLink hv)
        (Cochain1.coboundary (W.complex.link 1 {v} hv) g')

section Step1GreedyDescent

/-- Cochains agreeing on all ordered pairs inside a triangle `t` agree on `t ∈ badTriangles`. -/
private theorem mem_badTriangles_congr {W : WeightedPureComplex α d}
    {φ φ' : Cochain1 W.complex Γ} {t : Finset α} (ht : t ∈ W.complex.level 3)
    (heq : ∀ a ∈ t, ∀ b ∈ t, φ'.val a b = φ.val a b) :
    t ∈ φ'.badTriangles ↔ t ∈ φ.badTriangles := by
  simp only [Cochain1.mem_badTriangles, ht, true_and, not_iff_not]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun htri => ?_
  subst htri
  simp only [heq a (by simp) b (by simp), heq b (by simp) c (by simp), heq c (by simp) a (by simp)]

/-- Expressing a defect-weight drop supported on triangles containing `s ∈ X(r)` via `linkLevel`. -/
private theorem defectWeight_sub_of_bad_congr (W : WeightedPureComplex α d) {r t : ℕ}
    (hrt : r + t = 3) (hch : (3 : ℕ).choose t = 3) {s : Finset α}
    (hs : s ∈ W.complex.level r) {φ φ' : Cochain1 W.complex Γ}
    (hcongr : ∀ τ ∈ W.complex.level 3, ¬ s ⊆ τ → (τ ∈ φ'.badTriangles ↔ τ ∈ φ.badTriangles)) :
    W.defectWeight φ - W.defectWeight φ' =
      3 * W.weight r s *
        ((∑ σ ∈ W.complex.linkLevel s t,
            W.condWeight r s t σ * (if s ∪ σ ∈ φ.badTriangles then (1 : ℝ) else 0)) -
          (∑ σ ∈ W.complex.linkLevel s t,
            W.condWeight r s t σ * (if s ∪ σ ∈ φ'.badTriangles then (1 : ℝ) else 0))) := by
  rw [W.defectWeight_eq_sum_ind φ, W.defectWeight_eq_sum_ind φ', ← sum_sub_distrib]
  have hfilt : ∑ τ ∈ W.complex.level 3,
        (W.weight 3 τ * (if τ ∈ φ.badTriangles then (1 : ℝ) else 0) -
          W.weight 3 τ * (if τ ∈ φ'.badTriangles then (1 : ℝ) else 0)) =
      ∑ τ ∈ (W.complex.level 3).filter (fun τ => s ⊆ τ),
        W.weight 3 τ * ((if τ ∈ φ.badTriangles then (1 : ℝ) else 0) -
          (if τ ∈ φ'.badTriangles then (1 : ℝ) else 0)) := by
    rw [sum_filter]
    refine sum_congr rfl fun τ hτ => ?_
    by_cases hsub : s ⊆ τ
    · simp only [hsub, ↓reduceIte, mul_sub]
    · simp only [hsub, ↓reduceIte, hcongr τ hτ hsub, sub_self]
  rw [hfilt, ← hrt, ← sum_linkLevel_eq_superset W.complex hs (r := r) (t := t)
    (fun τ => W.weight (r + t) τ * ((if τ ∈ φ.badTriangles then (1 : ℝ) else 0) -
      (if τ ∈ φ'.badTriangles then (1 : ℝ) else 0))), ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hwm := W.weight_mul_condWeight hs hσ
  have hchR : ((r + t).choose t : ℝ) = 3 := by
    rw [hrt]
    exact_mod_cast hch
  rw [hchR] at hwm
  have heq : W.weight (r + t) (σ ∪ s) = 3 * W.weight r s * W.condWeight r s t σ := by linarith
  rw [heq, union_comm σ s]
  ring

/-- Flipping `(u, w)` leaves all votes `c_{(u,w)}(z)` unchanged. -/
private theorem edgeVoteWeight_flipEdge (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {u w : α} (he : ({u, w} : Finset α) ∈ W.complex.level 2) (γ : Γ) :
    W.edgeVoteWeight φ u w γ =
      1 - W.edgeDefect (φ.flipEdge u w (Cochain1.ne_of_mem_level_two he) γ) {u, w} := by
  classical
  set huw := Cochain1.ne_of_mem_level_two he
  set φ' := φ.flipEdge u w huw γ
  have hval : φ'.val u w = γ := by simp only [φ', Cochain1.flipEdge, and_self, ↓reduceIte]
  rw [← W.edgeVoteWeight_self hd φ' he, hval]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨_, hdj, _, hcard⟩ := PureComplex.mem_linkLevel.mp hs
  obtain ⟨z, rfl⟩ := card_eq_one.mp hcard
  have hzu : z ≠ u := fun h => disjoint_left.mp hdj (mem_singleton_self z) (by simp [h])
  have hzw : z ≠ w := fun h => disjoint_left.mp hdj (mem_singleton_self z) (by simp [h])
  have ha1 : φ'.val u z = φ.val u z := by
    simp only [φ', Cochain1.flipEdge, hzw, hzu, huw, and_false, ↓reduceIte]
  have ha2 : φ'.val z w = φ.val z w := by
    simp only [φ', Cochain1.flipEdge, hzu, hzw, false_and, ↓reduceIte]
  simp only [singleton_inj, exists_eq_left', ha1, ha2]

/-- Exact drop in `defectWeight` after a single-edge flip on `{u, w}`. -/
private theorem defectWeight_sub_flipEdge (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {u w : α} (he : ({u, w} : Finset α) ∈ W.complex.level 2) (γ : Γ) :
    W.defectWeight φ - W.defectWeight (φ.flipEdge u w (Cochain1.ne_of_mem_level_two he) γ) =
      3 * W.weight 2 {u, w} * (W.edgeVoteWeight φ u w γ - (1 - W.edgeDefect φ {u, w})) := by
  have hsub := W.defectWeight_sub_of_bad_congr (r := 2) (t := 1) rfl rfl he (φ := φ)
    (φ' := φ.flipEdge u w (Cochain1.ne_of_mem_level_two he) γ) fun τ hτ hnot =>
    mem_badTriangles_congr hτ fun a ha b hb => by
      have h1 : ¬ (a = u ∧ b = w) := fun ⟨rau, rbw⟩ =>
        hnot (insert_subset (rau ▸ ha) (singleton_subset_iff.mpr (rbw ▸ hb)))
      have h2 : ¬ (a = w ∧ b = u) := fun ⟨raw, rbu⟩ =>
        hnot (insert_subset (rbu ▸ hb) (singleton_subset_iff.mpr (raw ▸ ha)))
      simp only [Cochain1.flipEdge, h1, h2, ↓reduceIte]
  simp only [hsub, W.edgeVoteWeight_flipEdge hd φ he γ, edgeDefect]
  ring

/-- Distance bound for a single-edge flip on `{u, w}`. -/
private theorem cochainDist_flipEdge_le (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {u w : α} (huw : u ≠ w) (γ : Γ) :
    W.cochainDist φ (φ.flipEdge u w huw γ) ≤ W.weight 2 {u, w} := by
  have hsub : φ.diffEdges (φ.flipEdge u w huw γ) ⊆ {{u, w}} := by
    intro e hm
    classical
    obtain ⟨_, a, b, rfl, hne⟩ := mem_filter.mp hm
    by_cases h1 : (a = u ∧ b = w) ∨ (a = w ∧ b = u)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_singleton_self _
      · rw [pair_comm]
        exact mem_singleton_self _
    · exact (hne (by simp only [Cochain1.flipEdge, (not_or.mp h1).1, (not_or.mp h1).2,
        ↓reduceIte])).elim
  exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => W.weight_nonneg 2 e).trans_eq
    (sum_singleton _ _)

/-- Updating the star at `v` matches `dist_{X_v}(φ_v, δ g')`. -/
private theorem updateStar_starDefect_eq (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (g' : α → Γ) :
    W.vertexStarDefect (φ.updateStar v g') v =
      (W.link 1 {v} hv).cochainDist (φ.restrictLink hv)
        (Cochain1.coboundary (W.complex.link 1 {v} hv) g') := by
  set φ' := φ.updateStar v g'
  rw [W.vertexStarDefect_eq_link_cochainDist hd φ' hv]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  by_cases he : e ∈ W.complex.linkLevel {v} 2
  · obtain ⟨_, hdj, _, hcard⟩ := PureComplex.mem_linkLevel.mp he
    obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp hcard
    have ha : a ≠ v := fun h =>
      disjoint_left.mp hdj (mem_insert_self a {b}) (h ▸ mem_singleton_self v)
    have hb : b ≠ v := fun h =>
      disjoint_left.mp hdj (mem_insert_of_mem (mem_singleton_self b)) (h ▸ mem_singleton_self v)
    have hL := Cochain1.mem_diffEdges_pair (X := W.complex.link 1 {v} hv)
      (φ₁ := φ'.restrictLink hv)
      (φ₂ := Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ'.val v u)) he
    have hR := Cochain1.mem_diffEdges_pair (X := W.complex.link 1 {v} hv)
      (φ₁ := φ.restrictLink hv)
      (φ₂ := Cochain1.coboundary (W.complex.link 1 {v} hv) g') he
    refine hL.trans (Iff.trans ?_ hR.symm)
    simp only [φ', Cochain1.restrictLink, Cochain1.coboundary, Cochain1.updateStar,
      ha, hb, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte]
  · classical
    exact iff_of_false (fun hm => he (mem_filter.mp hm).1) (fun hm => he (mem_filter.mp hm).1)

/-- Exact drop in `defectWeight` after star decoding at vertex `v`. -/
private theorem defectWeight_sub_updateStar (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (g' : α → Γ) :
    W.defectWeight φ - W.defectWeight (φ.updateStar v g') =
      3 * W.weight 1 {v} * (W.vertexStarDefect φ v - W.vertexStarDefect (φ.updateStar v g') v) :=
  W.defectWeight_sub_of_bad_congr (r := 1) (t := 2) rfl rfl hv fun τ hτ hnot =>
    mem_badTriangles_congr hτ fun a ha b hb => by
      have hav : a ≠ v := fun h => hnot (singleton_subset_iff.mpr (h ▸ ha))
      have hbv : b ≠ v := fun h => hnot (singleton_subset_iff.mpr (h ▸ hb))
      simp only [Cochain1.updateStar, hav, hbv, false_and, ↓reduceIte]

/-- Edge distance bound for star decoding at vertex `v`. -/
private theorem cochainDist_updateStar_le (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (g' : α → Γ) :
    W.cochainDist φ (φ.updateStar v g') ≤ 2 * W.weight 1 {v} := by
  have hsub : φ.diffEdges (φ.updateStar v g') ⊆
      (W.complex.level 2).filter (fun e => ({v} : Finset α) ⊆ e) := by
    intro e hm
    classical
    obtain ⟨heL, a, b, rfl, hne⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨heL, by_contra fun hnv => hne ?_⟩
    have ha : a ≠ v := fun h => hnv (singleton_subset_iff.mpr (by simp [h]))
    have hb : b ≠ v := fun h => hnv (singleton_subset_iff.mpr (by simp [h]))
    simp only [Cochain1.updateStar, ha, hb, false_and, ↓reduceIte]
  have hsup := W.sum_weight_superset (r := 1) (m := 2) (by omega) (by omega) hv
  rw [show ((2 : ℕ).choose 1 : ℝ) = 2 by norm_num] at hsup
  exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => W.weight_nonneg 2 e).trans_eq hsup

/-- Positive minimum step size `m₀ > 0` for terminating slack greedy descent. -/
private theorem exists_min_step_pos (W : WeightedPureComplex α d) (hd : 3 ≤ d) :
    ∃ m₀ : ℝ, 0 < m₀ ∧
      (∀ e ∈ W.complex.level 2, m₀ ≤ (3 / 10 : ℝ) * W.weight 2 e) ∧
      (∀ s ∈ W.complex.level 1, m₀ ≤ (3 * cosysAlpha / 2) * W.weight 1 s) := by
  have hne2 := W.complex.level_nonempty (r := 2) (by omega)
  have hne1 := W.complex.level_nonempty (r := 1) (by omega)
  set S2 := (W.complex.level 2).image (fun e => (3 / 10 : ℝ) * W.weight 2 e)
  set S1 := (W.complex.level 1).image (fun s => (3 * cosysAlpha / 2) * W.weight 1 s)
  have hm2 : 0 < S2.min' (hne2.image _) :=
    let ⟨_, he, heq⟩ := mem_image.mp (S2.min'_mem (hne2.image _))
    heq ▸ mul_pos (by norm_num) (W.weight_pos he)
  have hm1 : 0 < S1.min' (hne1.image _) :=
    let ⟨_, hs, heq⟩ := mem_image.mp (S1.min'_mem (hne1.image _))
    heq ▸ mul_pos (by linarith [cosysAlpha_pos]) (W.weight_pos hs)
  refine ⟨min (S2.min' (hne2.image _)) (S1.min' (hne1.image _)), lt_min hm2 hm1,
    fun e he => (min_le_left _ _).trans (S2.min'_le _ (mem_image.mpr ⟨e, he, rfl⟩)),
    fun s hs => (min_le_right _ _).trans (S1.min'_le _ (mem_image.mpr ⟨s, hs, rfl⟩))⟩

/-- A `0`-defect cochain is automatically locally minimal. -/
private theorem isLocallyMinimal_of_defect_zero (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    {φ : Cochain1 W.complex Γ} (h0 : W.defectWeight φ = 0) : W.IsLocallyMinimal φ where
  edgeVoteWeight_le {u w} he γ := by
    have hed : W.edgeDefect φ {u, w} = 0 := by
      have hle : W.weight 2 {u, w} * W.edgeDefect φ {u, w} ≤ 0 := by
        rw [← h0, ← W.sum_edgeDefect_eq φ]
        exact single_le_sum (fun e _ => mul_nonneg (W.weight_nonneg 2 e)
          (W.edgeDefect_nonneg φ e)) he
      nlinarith [W.weight_pos he, W.edgeDefect_nonneg φ {u, w}]
    have hve : W.edgeVoteWeight φ u w γ ≤ 1 := by
      classical
      calc
        W.edgeVoteWeight φ u w γ
            ≤ ∑ s ∈ W.complex.linkLevel {u, w} 1, W.condWeight 2 {u, w} 1 s :=
              sum_le_sum fun s _ => mul_le_of_le_one_right (W.condWeight_nonneg 2 _ 1 s)
                (by split_ifs <;> norm_num)
        _ = 1 := W.sum_condWeight_eq_one (r := 2) (t := 1) hd he
    linarith
  star_decoding_gt {v} hv hα := by
    exfalso
    have hle : W.weight 1 {v} * W.vertexStarDefect φ v ≤ 0 := by
      rw [← h0, ← W.sum_vertexStarDefect_eq φ]
      exact single_le_sum
        (f := fun s => W.weight 1 s * ∑ e ∈ W.complex.linkLevel s 2,
          W.condWeight 1 s 2 e * (if s ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0))
        (fun s _ => mul_nonneg (W.weight_nonneg 1 s) (sum_nonneg fun e _ =>
          mul_nonneg (W.condWeight_nonneg 1 s 2 e) (by split_ifs <;> norm_num))) hv
    nlinarith [W.weight_pos hv, cosysAlpha_pos]

/-- **Step 1 (Slack Greedy Descent):** starting from any `φ₀ ∈ C¹(X; Γ)`, iteratively apply
Move 1 or Move 2 to reach a locally minimal `φ* ∈ C¹(X; Γ)` with
`wt(δφ*) ≤ wt(δφ₀)` and `dist(φ₀, φ*) ≤ C₀ * (wt(δφ₀) - wt(δφ*))`. -/
theorem exists_locallyMinimal (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ₀ : Cochain1 W.complex Γ) :
    ∃ φ : Cochain1 W.complex Γ, W.IsLocallyMinimal φ ∧
      W.defectWeight φ ≤ W.defectWeight φ₀ ∧
      W.cochainDist φ₀ φ ≤ cosysDistFactor * (W.defectWeight φ₀ - W.defectWeight φ) := by
  obtain ⟨m₀, hm₀, hm2, hm1⟩ := exists_min_step_pos W hd
  -- Induct on the maximum remaining number of descent steps `n ≥ wt(δφ) / m₀`.
  have hclaim : ∀ n : ℕ, ∀ φ : Cochain1 W.complex Γ, W.defectWeight φ ≤ (n : ℝ) * m₀ →
      ∃ φs : Cochain1 W.complex Γ, W.IsLocallyMinimal φs ∧
        W.defectWeight φs ≤ W.defectWeight φ ∧
        W.cochainDist φ φs ≤ cosysDistFactor * (W.defectWeight φ - W.defectWeight φs) := by
    intro n
    induction n with
    | zero =>
      intro φ hle
      have h0 := le_antisymm (by simpa only [Nat.cast_zero, zero_mul] using hle)
        (W.defectWeight_nonneg φ)
      exact ⟨φ, isLocallyMinimal_of_defect_zero W hd h0, le_rfl,
        by rw [W.cochainDist_self, sub_self, mul_zero]⟩
    | succ k ih =>
      intro φ hle
      by_cases hmin : W.IsLocallyMinimal φ
      · exact ⟨φ, hmin, le_rfl, by rw [W.cochainDist_self, sub_self, mul_zero]⟩
      · have hmove :
            (∃ u w : α, ({u, w} : Finset α) ∈ W.complex.level 2 ∧ ∃ γ : Γ,
              1 - W.edgeDefect φ {u, w} + 1 / 10 < W.edgeVoteWeight φ u w γ) ∨
            (∃ v : α, ∃ hv : ({v} : Finset α) ∈ W.complex.level 1,
              cosysAlpha ≤ W.vertexStarDefect φ v ∧ ∃ g' : α → Γ,
                (W.link 1 {v} hv).cochainDist (φ.restrictLink hv)
                  (Cochain1.coboundary (W.complex.link 1 {v} hv) g') ≤
                  (1 / 2 : ℝ) * W.vertexStarDefect φ v) := by
          contrapose! hmin
          exact ⟨fun he γ => hmin.1 _ _ he γ, fun hv hα g' => hmin.2 _ hv hα g'⟩
        rw [Nat.cast_succ] at hle
        rcases hmove with ⟨u, w, he, γ, hgain⟩ | ⟨v, hv, hα, g', hhalf⟩
        · -- Move 1: single-edge flip decreases defect by at least `(3/10) * w({u, w}) ≥ m₀`.
          have hdrop := W.defectWeight_sub_flipEdge hd φ he γ
          have hdist := W.cochainDist_flipEdge_le φ (Cochain1.ne_of_mem_level_two he) γ
          set φ' := φ.flipEdge u w (Cochain1.ne_of_mem_level_two he) γ
          have hdec : (3 / 10 : ℝ) * W.weight 2 {u, w} ≤ W.defectWeight φ - W.defectWeight φ' := by
            nlinarith [hdrop, hgain, W.weight_pos he]
          obtain ⟨φs, hms, hsle, hsd⟩ := ih φ' (by linarith [hm2 {u, w} he])
          have hstep_dist : W.cochainDist φ φ' ≤
              cosysDistFactor * (W.defectWeight φ - W.defectWeight φ') := by
            nlinarith [hdist, hdec, W.weight_pos he, ten_div_three_le_cosysDistFactor]
          exact ⟨φs, hms, hsle.trans (by linarith [W.weight_pos he]),
            (W.cochainDist_triangle φ φ' φs).trans (by linarith)⟩
        · -- Move 2: heavy-vertex star decoding decreases defect by at least `(3α/2) * w({v}) ≥ m₀`.
          have hdrop := W.defectWeight_sub_updateStar φ hv g'
          have hdist := W.cochainDist_updateStar_le hd φ hv g'
          have hstar := W.updateStar_starDefect_eq hd φ hv g'
          set φ' := φ.updateStar v g'
          have hdec : (3 * cosysAlpha / 2) * W.weight 1 {v} ≤
              W.defectWeight φ - W.defectWeight φ' := by
            nlinarith [hdrop, hstar, hhalf, hα, W.weight_pos hv]
          obtain ⟨φs, hms, hsle, hsd⟩ := ih φ' (by linarith [hm1 {v} hv])
          have hcd : W.cochainDist φ φ' ≤
              cosysDistFactor * (W.defectWeight φ - W.defectWeight φ') := by
            unfold cosysDistFactor cosysAlpha at hdec ⊢
            linarith [hdist, hdec]
          exact ⟨φs, hms, hsle.trans (by nlinarith [W.weight_pos hv, cosysAlpha_pos, hdec]),
            (W.cochainDist_triangle φ φ' φs).trans (by linarith)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (W.defectWeight φ₀ / m₀)
  exact hclaim n φ₀ ((div_lt_iff₀ hm₀).mp hn).le

end Step1GreedyDescent

section Step2Bianchi

/-- Non-abelian Bianchi identity on a `4`-face `{v, u, w, z}`: if both `{v, w, z}` and
`{u, w, z}` are flat, then the local votes on `(v, u)` at `w` and `z` coincide. -/
theorem bianchi_vote_eq (W : WeightedPureComplex α d) {φ : Cochain1 W.complex Γ}
    {v u w z : α}
    (hv_flat : ({v, w, z} : Finset α) ∈ W.complex.level 3)
    (hu_flat : ({u, w, z} : Finset α) ∈ W.complex.level 3)
    (hfv : φ.IsFlatTriangle {v, w, z})
    (hfu : φ.IsFlatTriangle {u, w, z}) :
    φ.val v w * φ.val w u = φ.val v z * φ.val z u := by
  have h1 := (Cochain1.isFlatTriangle_iff_triple φ hv_flat).mp hfv
  have h2 := (Cochain1.isFlatTriangle_iff_triple φ hu_flat).mp hfu
  have hvz_inv : φ.val z v = (φ.val v z)⁻¹ :=
    φ.inv_symm (pair_comm z v ▸ (Cochain1.edges_of_mem_level_three hv_flat).2.2.2.2.2)
  rw [hvz_inv] at h1
  have hvp : φ.val v z = φ.val v w * φ.val w z := (mul_inv_eq_one.mp h1).symm
  have hwu : φ.val w z * φ.val z u = φ.val w u := by
    rw [mul_assoc] at h2
    exact (eq_inv_of_mul_eq_one_right h2).trans
      (φ.inv_symm (Cochain1.edges_of_mem_level_three hu_flat).2.2.2.1).symm
  rw [hvp, mul_assoc, hwu]

/-- **Unique-bad-edge conjugation rule:** if `t = {u, w, z} ∈ X_v(3)` contains `{v, u, w}` bad
and both `{v, w, z}`, `{v, z, u}` flat, then `t` itself is bad. -/
theorem bad_triangle_of_unique_bad_edge (W : WeightedPureComplex α d) {φ : Cochain1 W.complex Γ}
    {v u w z : α}
    (ht : ({u, w, z} : Finset α) ∈ W.complex.level 3)
    (hvuw : ({v, u, w} : Finset α) ∈ W.complex.level 3)
    (hvwz : ({v, w, z} : Finset α) ∈ W.complex.level 3)
    (hvzu : ({v, z, u} : Finset α) ∈ W.complex.level 3)
    (hbad_uw : ({v, u, w} : Finset α) ∈ φ.badTriangles)
    (hgood_wz : ({v, w, z} : Finset α) ∉ φ.badTriangles)
    (hgood_zu : ({v, z, u} : Finset α) ∉ φ.badTriangles) :
    ({u, w, z} : Finset α) ∈ φ.badTriangles := by
  have hfwz : φ.val v w * φ.val w z * φ.val z v = 1 :=
    (Cochain1.isFlatTriangle_iff_triple φ hvwz).mp <|
      not_not.mp fun h => hgood_wz (Cochain1.mem_badTriangles.mpr ⟨hvwz, h⟩)
  have hfzu : φ.val v z * φ.val z u * φ.val u v = 1 :=
    (Cochain1.isFlatTriangle_iff_triple φ hvzu).mp <|
      not_not.mp fun h => hgood_zu (Cochain1.mem_badTriangles.mpr ⟨hvzu, h⟩)
  refine Cochain1.mem_badTriangles.mpr ⟨ht, fun hf => ?_⟩
  have hprod : (φ.val v u * φ.val u w * φ.val w v) *
      (φ.val v w * φ.val w z * φ.val z v) * (φ.val v z * φ.val z u * φ.val u v) =
      φ.val v u * (φ.val u w * φ.val w z * φ.val z u) * (φ.val v u)⁻¹ := by
    rw [φ.inv_symm (Cochain1.edges_of_mem_level_three hvwz).2.2.2.1,
      φ.inv_symm (Cochain1.edges_of_mem_level_three hvzu).2.2.2.1,
      φ.inv_symm (Cochain1.edges_of_mem_level_three hvuw).2.2.2.1]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [hfwz, hfzu, (Cochain1.isFlatTriangle_iff_triple φ ht).mp hf] at hprod
  simp only [mul_one, mul_inv_cancel] at hprod
  exact (Cochain1.mem_badTriangles.mp hbad_uw).2
    ((Cochain1.isFlatTriangle_iff_triple φ hvuw).mpr hprod)

/-- Elementary variance inequality for the edge-vote distribution with no slack `1/10` flip. -/
private theorem one_sub_sum_sq_ge {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hnn : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {ρ : ℝ} (hρ : p i₀ = 1 - ρ) (hmax : ∀ i ∈ s, p i ≤ 1 - ρ + 1 / 10) :
    (4 / 5 : ℝ) * ρ ≤ 1 - ∑ i ∈ s, p i ^ 2 := by
  classical
  have hρ0 : 0 ≤ ρ := by linarith [hsum ▸ single_le_sum hnn hi₀]
  by_cases hhalf : ρ ≤ 1 / 2
  · have hrem : ∑ i ∈ s.erase i₀, p i = ρ := by linarith [add_sum_erase s p hi₀]
    have hsq_le : ∑ i ∈ s.erase i₀, p i ^ 2 ≤ ρ ^ 2 := by
      rw [← hrem, sq, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (fun j hj => hnn j (mem_of_mem_erase hj)) hi)
        (hnn i (mem_of_mem_erase hi))
    have htot := (add_sum_erase s (fun i => p i ^ 2) hi₀).symm
    nlinarith
  · have hbound : ∑ i ∈ s, p i ^ 2 ≤ (1 - ρ + 1 / 10) * ∑ i ∈ s, p i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => by nlinarith [hmax i hi, hnn i hi]
    rw [hsum, mul_one] at hbound
    linarith

omit [Group Γ] in
/-- Partitioning link vertices by a coloring `c : α → Γ` sums vertex weights to `1`. -/
private theorem sum_fiber_weight_eq_one {k : ℕ} (L : WeightedPureComplex α k) (hk : 1 ≤ k)
    (c : α → Γ) [DecidableEq Γ] (gammas : Finset Γ)
    (hcov : ∀ z ∈ L.complex.verts, c z ∈ gammas) :
    ∑ γ ∈ gammas, ∑ z ∈ L.complex.verts.filter (fun z => c z = γ), L.weight 1 {z} = 1 := by
  have hdj : Set.PairwiseDisjoint (gammas : Set Γ)
      (fun γ => L.complex.verts.filter (fun z => c z = γ)) := fun γ₁ _ γ₂ _ hne =>
    disjoint_left.mpr fun z h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hbi : gammas.biUnion (fun γ => L.complex.verts.filter (fun z => c z = γ)) =
      L.complex.verts := by
    ext z
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨_, _, hz, _⟩ => hz, fun hz => ⟨c z, hcov z hz, hz, rfl⟩⟩
  rw [← sum_biUnion hdj, hbi, L.complex.sum_verts_eq_sum_level_one (L.weight 1)]
  exact L.sum_weight_eq_one hk

omit [Group Γ] in
/-- Partition bound for vertices of the edge link `X_{v, u}` sharing the same vote `c`. -/
private theorem edge_link_same_vote_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (c : α → Γ) [DecidableEq Γ] {v u : α}
    (he : ({v, u} : Finset α) ∈ W.complex.level 2) (gammas : Finset Γ)
    (hcov_g : ∀ z ∈ (W.link 2 {v, u} he).complex.verts, c z ∈ gammas) :
    ∑ f ∈ ((W.link 2 {v, u} he).complex.level 2).filter
        (fun f => ∃ γ ∈ gammas, f ⊆ (W.link 2 {v, u} he).complex.verts.filter (fun z => c z = γ)),
        (W.link 2 {v, u} he).weight 2 f ≤
      lam + (1 - lam) * ∑ γ ∈ gammas,
        (∑ z ∈ (W.link 2 {v, u} he).complex.verts.filter (fun z => c z = γ),
          (W.link 2 {v, u} he).weight 1 {z}) ^ 2 := by
  set L := W.link 2 {v, u} he
  set vs := L.complex.verts
  set fiber : Γ → Finset α := fun γ => vs.filter (fun z => c z = γ)
  have hmem_vs : ∀ z : α, z ∈ vs ↔ ({z} : Finset α) ∈ L.complex.level 1 := fun z => by
    rw [L.complex.mem_verts_iff, PureComplex.mem_level]
    simp only [card_singleton, and_true]
  have hfiber_sum : ∑ γ ∈ gammas, ∑ z ∈ fiber γ, L.weight 1 {z} = 1 :=
    sum_fiber_weight_eq_one L (by omega) c gammas hcov_g
  -- Union-bound monochromatic edges over the fibers and apply link spectral expansion to each.
  have hsplit : ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ),
        L.weight 2 f ≤
      ∑ γ ∈ gammas, ∑ f ∈ (L.complex.level 2).filter (fun f => f ⊆ fiber γ), L.weight 2 f := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun f _ => ?_
    split_ifs with hex
    · obtain ⟨γ, hγ, hfγ⟩ := hex
      simpa only [hfγ, ↓reduceIte] using single_le_sum (f := fun γ' =>
        if f ⊆ fiber γ' then L.weight 2 f else 0)
        (fun _ _ => by split_ifs <;> [exact L.weight_nonneg 2 f; exact le_rfl]) hγ
    · exact sum_nonneg fun _ _ => by split_ifs <;> [exact L.weight_nonneg 2 f; exact le_rfl]
  have heach : ∑ γ ∈ gammas, ∑ f ∈ (L.complex.level 2).filter (fun f => f ⊆ fiber γ), L.weight 2 f ≤
      ∑ γ ∈ gammas, ((∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 +
        lam * (∑ z ∈ fiber γ, L.weight 1 {z}) * (1 - ∑ z ∈ fiber γ, L.weight 1 {z})) :=
    sum_le_sum fun γ _ => L.weight_edges_within_le (by omega) (hW.link he)
      (fun z hz => (hmem_vs z).mp (mem_filter.mp hz).1)
  calc
    ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ), L.weight 2 f
        ≤ ∑ γ ∈ gammas, ((∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 +
            lam * (∑ z ∈ fiber γ, L.weight 1 {z}) * (1 - ∑ z ∈ fiber γ, L.weight 1 {z})) :=
          hsplit.trans heach
    _ = lam * (∑ γ ∈ gammas, ∑ z ∈ fiber γ, L.weight 1 {z}) +
          (1 - lam) * ∑ γ ∈ gammas, (∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun γ _ => by ring
    _ = lam + (1 - lam) * ∑ γ ∈ gammas, (∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 := by
        rw [hfiber_sum, mul_one]

/-- In the edge link `L = W.link 2 {v, u} he`, if both `{v} ∪ f` and `{u} ∪ f` are flat triangles,
then the two vertices of `f` cast the same edge vote `c z = φ(v, z) * φ(z, u)`. -/
private theorem bianchi_pair_in_fiber (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    [DecidableEq Γ] {v u : α} {he : ({v, u} : Finset α) ∈ W.complex.level 2}
    {f : Finset α} (hf : f ∈ W.complex.linkLevel {v, u} 2)
    (hbu : {u} ∪ f ∉ φ.badTriangles) (hbv : {v} ∪ f ∉ φ.badTriangles) :
    ∃ γ ∈ insert (φ.val v u)
        ((W.link 2 {v, u} he).complex.verts.image (fun z => φ.val v z * φ.val z u)),
      f ⊆ (W.link 2 {v, u} he).complex.verts.filter (fun z => φ.val v z * φ.val z u = γ) := by
  set L := W.link 2 {v, u} he
  obtain ⟨hf_face, hdisj, hunion, hcard⟩ := PureComplex.mem_linkLevel.mp hf
  obtain ⟨w, z, hwz, rfl⟩ := card_eq_two.mp hcard
  have mk1 : ∀ x ∈ ({w, z} : Finset α), x ∈ L.complex.verts := fun x hx =>
    L.complex.mem_verts_iff.mpr <| (PureComplex.mem_level.mp <|
      show ({x} : Finset α) ∈ L.complex.level 1 from PureComplex.mem_linkLevel.mpr
        ⟨W.complex.down_closed hf_face (singleton_subset_iff.mpr hx),
          hdisj.mono_left (singleton_subset_iff.mpr hx),
          W.complex.down_closed hunion (union_subset_union_left (singleton_subset_iff.mpr hx)),
          card_singleton x⟩).1
  have mk3 : ∀ a ∈ ({v, u} : Finset α), ({a, w, z} : Finset α) ∈ W.complex.level 3 := fun a ha =>
    PureComplex.mem_level.mpr
      ⟨W.complex.down_closed hunion <| by
          rw [← singleton_union, union_comm]
          exact union_subset_union_right (singleton_subset_iff.mpr ha),
        by
          rw [← singleton_union,
            card_union_of_disjoint (hdisj.symm.mono_left (singleton_subset_iff.mpr ha)),
            card_singleton, card_pair hwz]⟩
  have hv_l := mk3 v (mem_insert_self v {u})
  have hu_l := mk3 u (mem_insert_of_mem (mem_singleton_self u))
  have heq_c := W.bianchi_vote_eq hv_l hu_l
    (by_contra fun hnf => hbv ((singleton_union v {w, z}).symm ▸
      Cochain1.mem_badTriangles.mpr ⟨hv_l, hnf⟩))
    (by_contra fun hnf => hbu ((singleton_union u {w, z}).symm ▸
      Cochain1.mem_badTriangles.mpr ⟨hu_l, hnf⟩))
  refine ⟨φ.val v w * φ.val w u,
    mem_insert_of_mem (mem_image.mpr ⟨w, mk1 w (mem_insert_self w {z}), rfl⟩), fun y hy => ?_⟩
  rcases mem_insert.mp hy with hyw | hyz
  · rw [hyw]
    exact mem_filter.mpr ⟨mk1 w (mem_insert_self w {z}), rfl⟩
  · rw [mem_singleton.mp hyz]
    exact mem_filter.mpr ⟨mk1 z (mem_insert_of_mem (mem_singleton_self z)), heq_c.symm⟩

/-- **Step 2 (Non-Abelian Bianchi Edge-Link Lower Bound):** for any locally minimal `φ` on a
two-sided `λ`-HDX (`4 ≤ d`, `λ ≤ 1`), at every oriented edge `(v, u)` with `{v, u} ∈ X(2)`,
`Pr[{u} ∪ f bad] + Pr[{v} ∪ f bad] ≥ (4/5)(1 - λ) ρ({v, u})`. -/
theorem bianchi_edge_link_bound (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam1 : lam ≤ 1)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    {v u : α} (he : ({v, u} : Finset α) ∈ W.complex.level 2) :
    (∑ f ∈ W.complex.linkLevel {v, u} 2, W.condWeight 2 {v, u} 2 f *
        (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)) +
      (∑ f ∈ W.complex.linkLevel {v, u} 2, W.condWeight 2 {v, u} 2 f *
        (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)) ≥
      (4 / 5 : ℝ) * (1 - lam) * W.edgeDefect φ {v, u} := by
  classical
  set L := W.link 2 {v, u} he
  set vs := L.complex.verts
  set c : α → Γ := fun z => φ.val v z * φ.val z u
  set gammas := insert (φ.val v u) (vs.image c)
  set fiber : Γ → Finset α := fun γ => vs.filter (fun z => c z = γ)
  have hcov_g : ∀ z ∈ vs, c z ∈ gammas := fun z hz =>
    mem_insert_of_mem (mem_image.mpr ⟨z, hz, rfl⟩)
  -- Upper bound monochromatic pairs in `L` via spectral expansion across vote fibers.
  have hsame := W.edge_link_same_vote_le hd hW c he gammas hcov_g
  have hvote_eq : ∀ γ, ∑ z ∈ fiber γ, L.weight 1 {z} = W.edgeVoteWeight φ v u γ := fun γ => by
    unfold edgeVoteWeight
    rw [sum_filter]
    refine (sum_congr rfl fun z _ => ?_).trans (L.complex.sum_verts_eq_sum_level_one _)
    rw [W.link_weight_eq he (by omega)]
    simp only [singleton_inj, exists_eq_left']
    split_ifs <;> simp
  -- Lower bound `1 - ∑ p(γ)^2` using Move 1 local minimality.
  have hvar := one_sub_sum_sq_ge (mem_insert_self (φ.val v u) (vs.image c))
    (fun γ _ => sum_nonneg fun z _ => L.weight_nonneg 1 {z})
    (sum_fiber_weight_eq_one L (by omega) c gammas hcov_g)
    (by rw [hvote_eq, W.edgeVoteWeight_self (by omega) φ he])
    (fun γ _ => hvote_eq γ ▸ hmin.edgeVoteWeight_le he γ)
  -- Every bichromatic pair in `L` witnesses at least one bad triangle `{u} ∪ f` or `{v} ∪ f`.
  set sumBad : α → ℝ := fun a => ∑ f ∈ W.complex.linkLevel {v, u} 2,
    W.condWeight 2 {v, u} 2 f * (if {a} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)
  have hcov : 1 - ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ),
      L.weight 2 f ≤ sumBad u + sumBad v := by
    conv_lhs => rw [← L.sum_weight_eq_one (r := 2) (by omega), sum_filter, ← sum_sub_distrib]
    rw [← sum_add_distrib]
    refine sum_le_sum fun f hf => ?_
    rw [W.link_weight_eq he (by omega)]
    have hnnf := W.condWeight_nonneg 2 {v, u} 2 f
    by_cases hgood : ∃ γ ∈ gammas, f ⊆ fiber γ
    · simp only [hgood, ↓reduceIte, sub_self]
      positivity
    · simp only [hgood, ↓reduceIte, sub_zero]
      by_cases hu_b : {u} ∪ f ∈ φ.badTriangles
      · simp only [hu_b, ↓reduceIte, mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · by_cases hv_b : {v} ∪ f ∈ φ.badTriangles
        · simp only [hu_b, hv_b, ↓reduceIte, mul_zero, mul_one, zero_add, le_refl]
        · exact (hgood (W.bianchi_pair_in_fiber φ hf hu_b hv_b)).elim
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  nlinarith [hsame, hvar, hcov]

end Step2Bianchi

end WeightedPureComplex

end Cslib.HighDimExpander
