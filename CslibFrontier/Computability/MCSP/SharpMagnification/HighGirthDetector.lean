/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HashComposition
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Girth
import CslibFrontier.Foundations.Combinatorics.Subsets.PermImageCount
import CslibFrontier.Foundations.Probability.ProductDensity
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High-Girth 1-Detectors and Moderate-Shrinkage `B₂` Hash Steps (after CLY22 §3.1–3.2)

Fixed-`n` nonuniform steps after Chen, Li, and Yang, CCC 2022, ECCC TR22-086 (Constructions 1–3
and Theorem 3.4) toward a moderate-shrinkage `ε`-almost-universal hash family over full `B₂`
circuits of size at most `2 * n`. In this module the final theorem `exists_moderateHashB2` fixes
`n` and concludes `Nonempty (AlmostUniversalHashB2 n (m + b) (2 * n) ε)`, which erases
uniformity/explicitness, `𝔽₂`-linearity, and seed-cardinality bounds (the proof uses
`exists_highGirth_simpleGraph`, `Classical.choose`, and `Equiv.Perm (Fin n)`). See
`ExplicitHighGirth.lean` for the executable greedy high-girth graph construction and
`AsymptoticHash.lean` (`clyModerateHashB2` and `clyFinalHashB2`) for the explicit binary-seeded
polylogarithmic-seed hash families.

1. **Greedy high-girth graphs** (`exists_highGirth_simpleGraph`):
   Whenever `2 ≤ m`, `1 ≤ d`, `3 ≤ g`, `(2 * d + 1) ^ (g - 2) ≤ m / 2`, and `E ≤ d * m / 2`, there
   exists an `m`-vertex simple graph with `E` edges, maximum degree `≤ 2 * d`, and girth at least
   `g`.
2. **Eulerian edge sets and double-counting** (`card_eulerian_subsets_le`):
   No nonempty edge set of size `< g` is Eulerian (`not_isEulerian_of_card_lt_girth`).
   By the `(k - α, α)` double-counting argument (CLY22 Lemma 3.3), among all `k`-edge subsets
   (`g ≤ k ≤ n`), at most a `1 / (n - k + α).choose α` fraction are Eulerian.
3. **Modulo-group coordinate sampling** (`groupSample_miss_prob_le`, CLY22 Lemma 3.1):
   Partitioning `Fin n` modulo `b` into `b` groups of size `≤ 2 * n / b` and sampling one
   coordinate per group misses any vector of Hamming weight `≥ r` with probability at most
   `Real.exp (-(b * r : ℝ) / (2 * n))`.
4. **Combined `B₂` hash family step** (`exists_moderateHashB2`, after CLY22 Constructions 1–3 and
   Theorem 3.4):
   Permuting coordinates by `σ : Equiv.Perm (Fin n)` into the high-girth 1-detector and appending
   `b` coordinate projections yields a fixed-`n` nonuniform `Nonempty (AlmostUniversalHashB2 ...)`
   witness of circuit size at most `2 * n`.

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.BitString Cslib.Probability Finset
open Cslib.ForMathlib.Finset (perm_image_card_eq_subset_card_mul)
open scoped NNReal

section HighGirthGraph

private theorem adj_of_sup_edge_of_ne {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : (G ⊔ SimpleGraph.edge u v).Adj x y) (hne : s(x, y) ≠ s(u, v)) : G.Adj x y := by
  rcases h with hG | hedge
  · exact hG
  · simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hedge
    exact absurd hedge.1 hne

private theorem walk_self_nil_of_support_nodup {V : Type*} {G : SimpleGraph V} {u : V} :
    ∀ q : G.Walk u u, q.support.Nodup → q = .nil
  | .nil, _ => rfl
  | .cons _ q', hnod => by
    exfalso
    exact (List.nodup_cons.mp hnod).1 q'.end_mem_support

private theorem exists_walk_avoid_edge_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {w : V} (q : G.Walk w u), q.support.Nodup → q.edges.Nodup → s(u, v) ∈ q.edges →
      ∃ (_h : G.Adj u v) (r : G.Walk v w), s(u, v) ∉ r.edges ∧ r.length + 1 = q.length
  | _, .nil, _, _, hmem => by simp at hmem
  | w, @SimpleGraph.Walk.cons _ _ _ w' _ h₁ q₁, hsupp, hedge, hmem => by
    have hwnu : w ≠ u := by
      intro heq
      subst heq
      exact (List.nodup_cons.mp hsupp).1 q₁.end_mem_support
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    have hedge_tail : q₁.edges.Nodup := (List.nodup_cons.mp hedge).2
    have hne_head : s(w, w') ∉ q₁.edges := (List.nodup_cons.mp hedge).1
    have hsupp_tail : q₁.support.Nodup := (List.nodup_cons.mp hsupp).2
    rcases hmem with heq | hmem₁
    · have hpair : (w = u ∧ w' = v) ∨ (w = v ∧ w' = u) := by
        simpa [Sym2.eq_iff] using heq.symm
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hwnu
      · have hnil : q₁ = .nil := walk_self_nil_of_support_nodup q₁ hsupp_tail
        subst hnil
        exact ⟨h₁.symm, .nil, by simp, by simp⟩
    · obtain ⟨h₂, r₁, hr₁_not, hr₁_len⟩ :=
        exists_walk_avoid_edge_of_isPath q₁ hsupp_tail hedge_tail hmem₁
      have hne_edge : s(w, w') ≠ s(u, v) := fun he => hne_head (he ▸ hmem₁)
      refine ⟨h₂, r₁.concat h₁.symm, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton]
        rintro (h | h)
        · exact hr₁_not h
        · rw [Sym2.eq_swap (a := w')] at h
          exact hne_edge h.symm
      · simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
        omega

open Classical in
private theorem exists_walk_avoid_edge_of_isCycle {V : Type*} {G : SimpleGraph V} {u v a : V}
    (p : G.Walk a a) (hp : p.IsCycle) (hmem : s(u, v) ∈ p.edges) :
    ∃ r : G.Walk v u, s(u, v) ∉ r.edges ∧ r.length + 1 = p.length := by
  have hu : u ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
  let c : G.Walk u u := p.rotate u hu
  have hc : c.IsCycle := hp.rotate hu
  have hcmem : s(u, v) ∈ c.edges := (p.rotate_edges u hu).mem_iff.mpr hmem
  have hclen : c.length = p.length := p.length_rotate u hu
  cases hce : c with
  | nil =>
    rw [hce] at hc
    have h3 := hc.three_le_length
    simp at h3
  | @cons _ w _ h₀ q =>
    rw [hce] at hc hcmem hclen
    have hnodup_edges : (s(u, w) :: q.edges).Nodup := hc.isTrail.edges_nodup
    have hnodup_supp : q.support.Nodup := hc.support_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcmem
    rcases hcmem with heq | hqmem
    · have hpair : (u = u ∧ v = w) ∨ (u = w ∧ v = u) := by
        simpa [Sym2.eq_iff] using heq
      rcases hpair with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨q, (List.nodup_cons.mp hnodup_edges).1, by
          simp only [SimpleGraph.Walk.length_cons] at hclen; exact hclen⟩
      · exact absurd rfl h₀.ne
    · have hwne : w ≠ v := by
        intro hw
        subst hw
        exact (List.nodup_cons.mp hnodup_edges).1 hqmem
      obtain ⟨_, r₁, hr₁_not, hr₁_len⟩ :=
        exists_walk_avoid_edge_of_isPath q hnodup_supp (List.nodup_cons.mp hnodup_edges).2 hqmem
      refine ⟨r₁.concat h₀.symm, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton]
        rintro (h | h)
        · exact hr₁_not h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨huw, _⟩ | ⟨_, hvw⟩
          · exact h₀.ne huw
          · exact hwne hvw.symm
      · simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hr₁_len hclen ⊢
        omega

private theorem walk_edges_in_left_of_sup_edge {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {x y : V} (r : (G ⊔ SimpleGraph.edge u v).Walk x y),
      s(u, v) ∉ r.edges → ∀ d ∈ r.edges, d ∈ G.edgeSet
  | _, _, .nil, _, d, hd => by simp at hd
  | x, _, @SimpleGraph.Walk.cons _ _ _ z _ hadj q, hnot, d, hd => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnot hd
    have hhead : s(x, z) ≠ s(u, v) := fun he => hnot (Or.inl he.symm)
    have hq : s(u, v) ∉ q.edges := fun hm => hnot (Or.inr hm)
    rcases hd with rfl | hdq
    · exact adj_of_sup_edge_of_ne hadj hhead
    · exact walk_edges_in_left_of_sup_edge q hq d hdq

open Classical in
theorem noShortCycle_sup_edge {m g : ℕ} (G : SimpleGraph (Fin m))
    (hG : (g : ℕ∞) ≤ G.egirth) {u v : Fin m}
    (hdist : v ∉ SimpleGraph.closedBall G u (g - 2)) :
    (g : ℕ∞) ≤ (G ⊔ SimpleGraph.edge u v).egirth := by
  refine SimpleGraph.le_egirth.mpr fun a p hp => ?_
  by_cases hmem : s(u, v) ∈ p.edges
  · obtain ⟨r, hr_not, hr_len⟩ := exists_walk_avoid_edge_of_isCycle p hp hmem
    let rG := r.transfer G (walk_edges_in_left_of_sup_edge r hr_not)
    have hrG_len : rG.length = r.length := SimpleGraph.Walk.length_transfer _ _
    by_contra! hlt
    have hlt_nat : p.length < g := by exact_mod_cast hlt
    have hlen : rG.reverse.length ≤ g - 2 := by
      simp only [SimpleGraph.Walk.length_reverse, hrG_len]
      omega
    exact hdist ((G.edist_le rG.reverse).trans (by exact_mod_cast hlen))
  · have htr := walk_edges_in_left_of_sup_edge p hmem
    let pG := p.transfer G htr
    have hcyc : pG.IsCycle := hp.transfer htr
    simpa only [pG, SimpleGraph.Walk.length_transfer] using SimpleGraph.le_egirth.mp hG a pG hcyc

/-- In any simple graph on `Fin m` with maximum degree `≤ 2 * d`, strictly fewer than `d * m / 2`
edges, and `(g - 2)`-balls of size at most `m / 2`, every vertex `u` has a vertex `v` of degree
`< 2 * d` outside `closedBall G u (g - 2)`. -/
theorem exists_lowDeg_outside_ball {m d g : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2 * d) (hE : G.edgeFinset.card < d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) (u : Fin m) :
    ∃ v : Fin m, G.degree v < 2 * d ∧ v ∉ SimpleGraph.closedBall G u (g - 2) := by
  let H : Finset (Fin m) := Finset.univ.filter fun v => G.degree v = 2 * d
  have hsum : 2 * d * H.card ≤ ∑ v ∈ H, G.degree v := by
    rw [show 2 * d * H.card = ∑ _v ∈ H, 2 * d by simp [sum_const, mul_comm]]
    exact (sum_congr rfl fun v hv => ((mem_filter.mp hv).2).symm).le
  have hhand : ∑ v ∈ H, G.degree v ≤ 2 * G.edgeFinset.card :=
    (sum_le_sum_of_subset (subset_univ H)).trans_eq
      (by simpa using G.sum_degrees_eq_twice_card_edges)
  have hH2 : 2 * H.card < m := by
    have h1 : 2 * d * H.card < d * m := by
      have : 2 * G.edgeFinset.card < d * m := by omega
      omega
    nlinarith
  let ball : Finset (Fin m) := Finset.univ.filter fun v => G.edist u v ≤ ((g - 2 : ℕ) : ℕ∞)
  have hbu : (H ∪ ball).card < m := by
    have hb : ball.card ≤ (2 * d + 1) ^ (g - 2) := by
      simpa [ball] using SimpleGraph.card_edist_le_le hdeg u (g - 2)
    calc
      (H ∪ ball).card ≤ H.card + ball.card := card_union_le _ _
      _ ≤ H.card + (2 * d + 1) ^ (g - 2) := by gcongr
      _ ≤ H.card + m / 2 := by gcongr
      _ < m := by omega
  obtain ⟨v, hv⟩ : ∃ v : Fin m, v ∉ H ∪ ball := by
    by_contra hall
    push Not at hall
    have : H ∪ ball = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, card_fin] at hbu
    exact lt_irrefl m hbu
  rw [mem_union, not_or] at hv
  exact ⟨v, Nat.lt_of_le_of_ne (hdeg v) fun he => hv.1 (mem_filter.mpr ⟨mem_univ _, he⟩),
    fun hmem => hv.2 (mem_filter.mpr ⟨mem_univ _, hmem⟩)⟩

/-- In a sparse graph with small `(g - 2)`-balls, there exist two distinct low-degree vertices
separated by distance greater than `g - 2`. -/
theorem exists_lowDeg_pair {m d g : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2 * d) (hE : G.edgeFinset.card < d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) :
    ∃ u v : Fin m, u ≠ v ∧ G.degree u < 2 * d ∧ G.degree v < 2 * d ∧
      v ∉ SimpleGraph.closedBall G u (g - 2) := by
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hE
  obtain ⟨u, hdu, _⟩ := exists_lowDeg_outside_ball G hdeg hE hball ⟨0, hm⟩
  obtain ⟨v, hdv, hv_ball⟩ := exists_lowDeg_outside_ball G hdeg hE hball u
  exact ⟨u, v, fun he => hv_ball (by subst he; simp [SimpleGraph.closedBall]), hdu, hdv, hv_ball⟩

open Classical in
/-- Adding a single edge between two distinct vertices of degree `< 2 * d` preserves the
maximum-degree bound `≤ 2 * d`. -/
theorem degree_sup_edge_le {m d : ℕ} (G : SimpleGraph (Fin m)) {u v : Fin m}
    [DecidableRel G.Adj] [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj]
    (hdeg : ∀ w, G.degree w ≤ 2 * d) (huv : u ≠ v)
    (hdu : G.degree u < 2 * d) (hdv : G.degree v < 2 * d) (w : Fin m) :
    (G ⊔ SimpleGraph.edge u v).degree w ≤ 2 * d := by
  by_cases hwu : w = u
  · subst hwu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G ⊔ SimpleGraph.edge w v).neighborFinset w ⊆ insert v (G.neighborFinset w) := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases hz with hG | hedge
      · exact mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hG)
      · simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff] at hedge
        rcases hedge.1 with ⟨_, rfl⟩ | ⟨hwv', _⟩
        · exact mem_insert_self _ _
        · exact absurd hwv' huv
    have hc : ((G ⊔ SimpleGraph.edge w v).neighborFinset w).card ≤ (G.neighborFinset w).card + 1 :=
      (card_le_card hsub).trans (card_insert_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree (G := G)] at hc
    omega
  · by_cases hwv : w = v
    · subst hwv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (G ⊔ SimpleGraph.edge u w).neighborFinset w ⊆
          insert u (G.neighborFinset w) := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        rcases hz with hG | hedge
        · exact mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hG)
        · simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq_iff] at hedge
          rcases hedge.1 with ⟨hwu', _⟩ | ⟨_, rfl⟩
          · exact absurd hwu'.symm huv
          · exact mem_insert_self _ _
      have hc : ((G ⊔ SimpleGraph.edge u w).neighborFinset w).card ≤
          (G.neighborFinset w).card + 1 :=
        (card_le_card hsub).trans (card_insert_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree (G := G)] at hc
      omega
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (G ⊔ SimpleGraph.edge u v).neighborFinset w ⊆ G.neighborFinset w := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        refine adj_of_sup_edge_of_ne hz fun he => ?_
        rw [Sym2.eq_iff] at he
        rcases he with ⟨hwu', _⟩ | ⟨hwv', _⟩
        · exact hwu hwu'
        · exact hwv hwv'
      exact (card_le_card hsub).trans (by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg w)

open Classical in
/-- Existence of greedy high-girth degree-bounded graphs on `m` vertices (Chandran 2003 / CLY22
Theorem 2.12 style construction). -/
theorem exists_highGirth_simpleGraph {m d g E : ℕ} (hg : 3 ≤ g)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) (hE : E ≤ d * m / 2) :
    ∃ G : SimpleGraph (Fin m),
      G.edgeFinset.card = E ∧ (∀ v, G.degree v ≤ 2 * d) ∧ (g : ℕ∞) ≤ G.egirth := by
  induction E with
  | zero =>
    refine ⟨⊥, by simp, fun v => by simp, SimpleGraph.le_egirth.mpr fun u p hp => ?_⟩
    exfalso
    cases p with
    | nil =>
      have h3 := hp.three_le_length
      simp at h3
    | cons hadj _ => exact hadj
  | succ E ih =>
    obtain ⟨G, hcard, hdeg, hcyc⟩ := ih (Nat.le_of_succ_le hE)
    obtain ⟨u, v, huv, hdu, hdv, hdist⟩ :=
      exists_lowDeg_pair G hdeg (by omega) hball
    have hnot : ¬G.Adj u v := fun hadj =>
      hdist ((G.edist_le hadj.toWalk).trans (by exact_mod_cast (by omega : 1 ≤ g - 2)))
    refine ⟨G ⊔ SimpleGraph.edge u v, ?_, fun w => by
        convert degree_sup_edge_le G hdeg huv hdu hdv w,
      noShortCycle_sup_edge G hcyc hdist⟩
    convert (G.card_edgeFinset_sup_edge hnot huv).trans (by rw [hcard])

end HighGirthGraph

section EulerianDoubleCounting

/-- An edge-index subset `T` is Eulerian with respect to edge incidence map `edges` if every
vertex touches an even number of edges in `T`. -/
@[expose]
def IsEulerianEdgeSet {m n : ℕ} (edges : Fin n → Sym2 (Fin m)) (T : Finset (Fin n)) : Prop :=
  ∀ v : Fin m, Even (T.filter fun e => v ∈ edges e).card

instance {m n : ℕ} (edges : Fin n → Sym2 (Fin m)) (T : Finset (Fin n)) :
    Decidable (IsEulerianEdgeSet edges T) :=
  inferInstanceAs (Decidable (∀ v : Fin m, Even (T.filter fun e => v ∈ edges e).card))

open Classical in
theorem isEulerian_symmDiff {m n : ℕ} {edges : Fin n → Sym2 (Fin m)} {A B : Finset (Fin n)}
    (hA : IsEulerianEdgeSet edges A) (hB : IsEulerianEdgeSet edges B) :
    IsEulerianEdgeSet edges (symmDiff A B) := by
  intro v
  let P : Fin n → Prop := fun e => v ∈ edges e
  have hfilter : (symmDiff A B).filter P = symmDiff (A.filter P) (B.filter P) := by
    ext e
    simp only [mem_filter, Finset.mem_symmDiff]
    tauto
  change Even ((symmDiff A B).filter P).card
  rw [hfilter, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Finset.card_sdiff, Finset.card_sdiff]
  rcases hA v with ⟨a, ha⟩
  rcases hB v with ⟨b, hb⟩
  change (A.filter P).card = a + a at ha
  change (B.filter P).card = b + b at hb
  have h1 : (A.filter P ∩ B.filter P).card ≤ (A.filter P).card := card_le_card inter_subset_left
  have h2 : (A.filter P ∩ B.filter P).card ≤ (B.filter P).card := card_le_card inter_subset_right
  rw [inter_comm (B.filter P) (A.filter P)]
  refine ⟨a + b - (A.filter P ∩ B.filter P).card, ?_⟩
  omega

private theorem mem_edges_adj_of_subgraph {V : Type*} {H : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : ∀ x y, H.Adj x y → s(x, y) ∈ S) :
    ∀ {a b : V} (c : H.Walk a b), ∀ d ∈ c.edges, d ∈ S
  | _, _, .nil, _, hd => by simp at hd
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj q, d, hd => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hd
    rcases hd with rfl | hq
    · exact hS a b hadj
    · exact mem_edges_adj_of_subgraph hS q d hq

open Classical in
private theorem degree_subgraph_eq_filter {m n : ℕ} (G : SimpleGraph (Fin m))
    {edges : Fin n → Sym2 (Fin m)} (hinj : Function.Injective edges)
    (hmem : ∀ e, edges e ∈ G.edgeSet) (T : Finset (Fin n)) (v : Fin m) :
    (SimpleGraph.mk (Adj := fun a b => a ≠ b ∧ ∃ e ∈ T, edges e = s(a, b))
      { symm := fun _ _ ⟨hab, e, heT, he⟩ => ⟨hab.symm, e, heT, he.trans Sym2.eq_swap⟩ }
      { irrefl := fun _ ⟨h, _⟩ => h rfl }).degree v =
      (T.filter fun e => v ∈ edges e).card := by
  let H : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ∃ e ∈ T, edges e = s(a, b)
      symm := { symm := fun _ _ ⟨hab, e, heT, he⟩ => ⟨hab.symm, e, heT, he.trans Sym2.eq_swap⟩ }
      loopless := { irrefl := fun _ ⟨h, _⟩ => h rfl } }
  change H.degree v = _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z hz =>
    Classical.choose ((SimpleGraph.mem_neighborFinset H v z).mp hz).2) ?_ ?_ ?_
  · intro z hz
    have hspec := Classical.choose_spec ((SimpleGraph.mem_neighborFinset H v z).mp hz).2
    refine mem_filter.mpr ⟨hspec.1, ?_⟩
    rw [hspec.2]
    exact Sym2.mem_mk_left _ _
  · intro z₁ hz₁ z₂ hz₂ hchoose
    have hs₁ := (Classical.choose_spec ((SimpleGraph.mem_neighborFinset H v z₁).mp hz₁).2).2
    have hs₂ := (Classical.choose_spec ((SimpleGraph.mem_neighborFinset H v z₂).mp hz₂).2).2
    rw [hchoose, hs₂] at hs₁
    rcases Sym2.eq_iff.mp hs₁ with ⟨_, heq⟩ | ⟨_, hzv⟩
    · exact heq.symm
    · exact absurd hzv.symm ((SimpleGraph.mem_neighborFinset H v z₂).mp hz₂).1
  · intro e he
    have heT : e ∈ T := (mem_filter.mp he).1
    have hw_mem : v ∈ edges e := (mem_filter.mp he).2
    have hGe := hmem e
    obtain ⟨z, hz_eq⟩ : ∃ z, edges e = s(v, z) := by
      induction h' : edges e using Sym2.ind with
      | _ a b =>
        rw [h', Sym2.mem_iff] at hw_mem
        rcases hw_mem with rfl | rfl
        · exact ⟨b, rfl⟩
        · exact ⟨a, Sym2.eq_swap⟩
    have hwz : v ≠ z := fun h => by
      subst h
      rw [hz_eq] at hGe
      exact G.ne_of_adj hGe rfl
    have hadj : H.Adj v z := ⟨hwz, e, heT, hz_eq⟩
    refine ⟨z, (SimpleGraph.mem_neighborFinset H v z).mpr hadj, ?_⟩
    have hs' := (Classical.choose_spec hadj.2).2
    exact hinj (hs'.trans hz_eq.symm)

open Classical in
private theorem degree_induce_reachable_eq {m : ℕ} (H : SimpleGraph (Fin m)) (u₀ : Fin m)
    (w : {x : Fin m // x ∈ Finset.univ.filter fun y => H.Reachable u₀ y}) :
    H.degree w.val =
      (H.induce (Finset.univ.filter fun y => H.Reachable u₀ y : Set (Fin m))).degree w := by
  have hreach : H.Reachable u₀ w.val := (mem_filter.mp w.prop).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z hz => ⟨z, by
    rw [SimpleGraph.mem_neighborFinset] at hz
    exact mem_filter.mpr ⟨mem_univ _, hreach.trans hz.reachable⟩⟩) ?_ ?_ ?_
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz
  · intro z₁ _ z₂ _ h
    exact congrArg Subtype.val h
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    refine ⟨z.val, ?_, Subtype.ext rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hz

open Classical in
private theorem not_isAcyclic_of_even_deg {m n : ℕ} {G : SimpleGraph (Fin m)}
    {edges : Fin n → Sym2 (Fin m)} (hinj : Function.Injective edges)
    (hmem : ∀ e, edges e ∈ G.edgeSet) {T : Finset (Fin n)} (hne : T.Nonempty)
    (heul : IsEulerianEdgeSet edges T) :
    ¬ (SimpleGraph.mk (Adj := fun a b => a ≠ b ∧ ∃ e ∈ T, edges e = s(a, b))
        { symm := fun _ _ ⟨hab, e, heT, he⟩ => ⟨hab.symm, e, heT, he.trans Sym2.eq_swap⟩ }
        { irrefl := fun _ ⟨h, _⟩ => h rfl }).IsAcyclic := by
  let H : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ∃ e ∈ T, edges e = s(a, b)
      symm := { symm := fun _ _ ⟨hab, e, heT, he⟩ => ⟨hab.symm, e, heT, he.trans Sym2.eq_swap⟩ }
      loopless := { irrefl := fun _ ⟨h, _⟩ => h rfl } }
  intro hacyc
  obtain ⟨e₀, he₀⟩ := hne
  have hGe₀ := hmem e₀
  obtain ⟨u₀, v₀, hne_uv, heq⟩ : ∃ u₀ v₀, u₀ ≠ v₀ ∧ edges e₀ = s(u₀, v₀) := by
    induction h' : edges e₀ using Sym2.ind with
    | _ a b =>
      refine ⟨a, b, ?_, rfl⟩
      intro hab
      subst hab
      rw [h'] at hGe₀
      exact G.ne_of_adj hGe₀ rfl
  let S : Finset (Fin m) := Finset.univ.filter fun w => H.Reachable u₀ w
  have hu₀S : u₀ ∈ S := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl u₀⟩
  have huv_H : H.Adj u₀ v₀ := ⟨hne_uv, e₀, he₀, heq⟩
  let HS := H.induce (S : Set (Fin m))
  have hHS_acyc : HS.IsAcyclic := hacyc.induce _
  have : Nonempty S := ⟨⟨u₀, hu₀S⟩⟩
  have hbound : HS.edgeSet.ncard + 1 ≤ Nat.card S := hHS_acyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset HS, Set.ncard_coe_finset] at hbound
  have hdeg_HS : ∀ w : S, 2 ≤ HS.degree w := by
    intro w
    have hreach : H.Reachable u₀ w.val := (mem_filter.mp w.prop).2
    have hpos_deg : 1 ≤ H.degree w.val := by
      refine Nat.succ_le_of_lt ((SimpleGraph.degree_pos_iff_exists_adj H w.val).mpr ?_)
      by_cases heq_w : w.val = u₀
      · rw [heq_w]
        exact ⟨v₀, huv_H⟩
      · obtain ⟨qw⟩ := hreach.symm
        generalize hstart : w.val = w' at qw heq_w
        cases qw with
        | nil => exact absurd rfl heq_w
        | cons hadj' _ => exact ⟨_, hadj'⟩
    have heven : Even (H.degree w.val) := by
      rw [degree_subgraph_eq_filter G hinj hmem T w.val]
      exact heul w.val
    have h2 : 2 ≤ H.degree w.val := by rcases heven with ⟨k, hk⟩; omega
    exact h2.trans_eq (by convert degree_induce_reachable_eq H u₀ w)
  have hsum_deg : 2 * Fintype.card S ≤ ∑ w : S, HS.degree w := by
    calc
      2 * Fintype.card S = ∑ _w : S, 2 := by rw [sum_const, card_univ, smul_eq_mul]; ring
      _ ≤ ∑ w : S, HS.degree w := sum_le_sum fun w _ => hdeg_HS w
  have hhand := HS.sum_degrees_eq_twice_card_edges
  have heq_sum : ∑ w : S, HS.degree w = 2 * HS.edgeFinset.card := by
    convert hhand using 2
  omega

open Classical in
theorem not_isEulerian_of_card_lt_girth {m n g : ℕ} {G : SimpleGraph (Fin m)}
    (hcyc : (g : ℕ∞) ≤ G.egirth) {edges : Fin n → Sym2 (Fin m)} (hinj : Function.Injective edges)
    (hmem : ∀ e, edges e ∈ G.edgeSet) {T : Finset (Fin n)} (hne : T.Nonempty)
    (hlt : T.card < g) : ¬ IsEulerianEdgeSet edges T := by
  intro heul
  let H : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ∃ e ∈ T, edges e = s(a, b)
      symm := { symm := fun _ _ ⟨hab, e, heT, he⟩ => ⟨hab.symm, e, heT, he.trans Sym2.eq_swap⟩ }
      loopless := { irrefl := fun _ ⟨h, _⟩ => h rfl } }
  have hH_le : H ≤ G := fun a b ⟨_, e, _, he⟩ => by
    have hGe := hmem e
    rw [he] at hGe
    exact hGe
  have hnot_acyc := not_isAcyclic_of_even_deg hinj hmem hne heul
  simp only [SimpleGraph.isAcyclic_iff_forall_not_isCycle, not_forall, not_not] at hnot_acyc
  obtain ⟨u, c, hc⟩ := hnot_acyc
  have hc_edges : ∀ d ∈ c.edges, d ∈ (T.image edges : Set (Sym2 (Fin m))) :=
    mem_edges_adj_of_subgraph (H := H) (fun _ _ ⟨_, e, heT, heq⟩ =>
      mem_coe.mpr (mem_image.mpr ⟨e, heT, heq⟩)) c
  have hlen_le : c.length ≤ T.card := by
    have h1 : c.edges.length ≤ (T.image edges).card := by
      rw [← List.toFinset_card_of_nodup hc.isTrail.edges_nodup]
      exact card_le_card fun d hd => mem_coe.mp (hc_edges d (List.mem_toFinset.mp hd))
    have h2 : (T.image edges).card ≤ T.card := card_image_le
    rw [c.length_edges] at h1
    exact h1.trans h2
  have hG_cyc : (c.mapLe hH_le).IsCycle := hc.mapLe hH_le
  have hG_len := SimpleGraph.le_egirth.mp hcyc u (c.mapLe hH_le) hG_cyc
  simp only [SimpleGraph.Walk.length_mapLe] at hG_len
  have hG_len_nat : g ≤ c.length := by exact_mod_cast hG_len
  omega

open Classical in
private theorem eulerian_pairs_card_lower {m n k α : ℕ} (edges : Fin n → Sym2 (Fin m)) :
    (Finset.univ.filter fun U : Finset (Fin n) => U.card = k ∧ IsEulerianEdgeSet edges U).card *
        k.choose α ≤
      (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        p.1.card = k - α ∧ p.2.card = α ∧ Disjoint p.1 p.2 ∧
          IsEulerianEdgeSet edges (p.1 ∪ p.2)).card := by
  let E_k := Finset.univ.filter fun U : Finset (Fin n) => U.card = k ∧ IsEulerianEdgeSet edges U
  let Pairs := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    p.1.card = k - α ∧ p.2.card = α ∧ Disjoint p.1 p.2 ∧ IsEulerianEdgeSet edges (p.1 ∪ p.2)
  let P_expand : Finset (Finset (Fin n) × Finset (Fin n)) :=
    E_k.biUnion fun U => (U.powersetCard α).image fun S' => (U \ S', S')
  have hsub : P_expand ⊆ Pairs := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨U, hU, hp'⟩
    rcases mem_image.mp hp' with ⟨S', hS', rfl⟩
    rcases (mem_filter.mp hU).2 with ⟨hUk, hUeul⟩
    rcases mem_powersetCard.mp hS' with ⟨hsubU, hS'α⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, hS'α, disjoint_sdiff_self_left, ?_⟩
    · rw [card_sdiff_of_subset hsubU, hUk, hS'α]
    · rwa [sdiff_union_of_subset hsubU]
  have hcard_exp : P_expand.card = E_k.card * k.choose α := by
    rw [card_biUnion]
    · calc
        ∑ U ∈ E_k, ((U.powersetCard α).image fun S' => (U \ S', S')).card
          = ∑ _U ∈ E_k, k.choose α := by
            refine sum_congr rfl fun U hU => ?_
            rw [card_image_of_injOn (fun S₁ _ S₂ _ heq => congrArg Prod.snd heq),
              card_powersetCard, (mem_filter.mp hU).2.1]
        _ = E_k.card * k.choose α := by rw [sum_const, smul_eq_mul]
    · intro U₁ _ U₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases mem_image.mp hp₁ with ⟨S₁, hS₁, rfl⟩
      rcases mem_image.mp hp₂ with ⟨S₂, hS₂, heq⟩
      have hS₁₂ : S₂ = S₁ := congrArg Prod.snd heq
      have hdiff : U₂ \ S₂ = U₁ \ S₁ := congrArg Prod.fst heq
      subst hS₁₂
      exact hne (by rw [← sdiff_union_of_subset (mem_powersetCard.mp hS₁).1,
        ← sdiff_union_of_subset (mem_powersetCard.mp hS₂).1, hdiff])
  exact hcard_exp ▸ card_le_card hsub

open Classical in
private theorem eulerian_pairs_card_upper {m n g k α : ℕ} {G : SimpleGraph (Fin m)}
    (hcyc : (g : ℕ∞) ≤ G.egirth) {edges : Fin n → Sym2 (Fin m)} (hinj : Function.Injective edges)
    (hmem : ∀ e, edges e ∈ G.edgeSet) (hα_lt : 2 * α < g) :
    (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        p.1.card = k - α ∧ p.2.card = α ∧ Disjoint p.1 p.2 ∧
          IsEulerianEdgeSet edges (p.1 ∪ p.2)).card ≤ n.choose (k - α) := by
  let Pairs := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    p.1.card = k - α ∧ p.2.card = α ∧ Disjoint p.1 p.2 ∧ IsEulerianEdgeSet edges (p.1 ∪ p.2)
  let Bases := (Finset.univ : Finset (Fin n)).powersetCard (k - α)
  have hmap : ∀ p ∈ Pairs, p.1 ∈ Bases := fun p hp =>
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hp).2.1⟩
  have hinj_fst : ∀ p₁ ∈ Pairs, ∀ p₂ ∈ Pairs, p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases (mem_filter.mp hp₁).2 with ⟨_, hcard₁, hdisj₁, heul₁⟩
    rcases (mem_filter.mp hp₂).2 with ⟨_, hcard₂, hdisj₂, heul₂⟩
    rw [← hfst] at hdisj₂ heul₂
    by_contra hne
    have hdiff_ne : (symmDiff p₁.2 p₂.2).Nonempty :=
      Finset.symmDiff_nonempty.mpr fun h => hne (Prod.ext hfst h)
    have hdiff_eq : symmDiff (p₁.1 ∪ p₁.2) (p₁.1 ∪ p₂.2) = symmDiff p₁.2 p₂.2 := by
      ext e
      simp only [Finset.mem_symmDiff, mem_union]
      have he₁ : e ∈ p₁.1 → e ∉ p₁.2 := fun h => Finset.disjoint_left.mp hdisj₁ h
      have he₂ : e ∈ p₁.1 → e ∉ p₂.2 := fun h => Finset.disjoint_left.mp hdisj₂ h
      tauto
    have heul_diff : IsEulerianEdgeSet edges (symmDiff p₁.2 p₂.2) :=
      hdiff_eq ▸ isEulerian_symmDiff heul₁ heul₂
    have hcard_diff : (symmDiff p₁.2 p₂.2).card < g := by
      have : (symmDiff p₁.2 p₂.2).card ≤ p₁.2.card + p₂.2.card := by
        rw [symmDiff_eq_sup_sdiff_inf]
        exact (card_le_card sdiff_subset).trans (card_union_le _ _)
      omega
    exact not_isEulerian_of_card_lt_girth hcyc hinj hmem hdiff_ne hcard_diff heul_diff
  simpa [Bases, card_powersetCard] using Finset.card_le_card_of_injOn Prod.fst hmap hinj_fst

open Classical in
/-- CLY22 Lemma 3.3 double-counting bound: for `1 ≤ g ≤ k ≤ n` and `α = (g - 1) / 2`, the number
of Eulerian `k`-edge subsets `U` satisfies `|Euler_k| * (n - k + α).choose α ≤ n.choose k`. -/
theorem card_eulerian_subsets_le {m n g k : ℕ} {G : SimpleGraph (Fin m)}
    (hcyc : (g : ℕ∞) ≤ G.egirth) {edges : Fin n → Sym2 (Fin m)} (hinj : Function.Injective edges)
    (hmem : ∀ e, edges e ∈ G.edgeSet) (hg1 : 1 ≤ g) (hg : g ≤ k) (hk : k ≤ n) :
    (Finset.univ.filter fun U : Finset (Fin n) =>
        U.card = k ∧ IsEulerianEdgeSet edges U).card *
      (n - k + (g - 1) / 2).choose ((g - 1) / 2) ≤ n.choose k := by
  let α := (g - 1) / 2
  have hα_lt : 2 * α < g := by
    have : 2 * ((g - 1) / 2) ≤ g - 1 := Nat.mul_div_le (g - 1) 2
    omega
  have hα_le_k : α ≤ k := (Nat.div_le_self (g - 1) 2 |>.trans (Nat.sub_le g 1)).trans hg
  have hlow := eulerian_pairs_card_lower (k := k) (α := α) edges
  have hhigh := eulerian_pairs_card_upper (k := k) hcyc hinj hmem hα_lt
  have hbinom : n.choose (k - α) * (n - k + α).choose α = n.choose k * k.choose α := by
    have hA := Nat.choose_mul (n := n) (k := k) (s := k - α) (Nat.sub_le k α)
    have hsym : k.choose (k - α) = k.choose α := Nat.choose_symm hα_le_k
    have hdiff : k - (k - α) = α := Nat.sub_sub_self hα_le_k
    have hsub_eq : n - (k - α) = n - k + α := by omega
    rw [hsym, hdiff, hsub_eq] at hA
    exact hA.symm
  have hmul :
      (Finset.univ.filter fun U : Finset (Fin n) =>
          U.card = k ∧ IsEulerianEdgeSet edges U).card *
        (n - k + α).choose α * k.choose α ≤ n.choose k * k.choose α := by
    calc
      _ = ((Finset.univ.filter fun U : Finset (Fin n) =>
            U.card = k ∧ IsEulerianEdgeSet edges U).card * k.choose α) *
          (n - k + α).choose α := by ring
      _ ≤ _ * (n - k + α).choose α := Nat.mul_le_mul_right _ hlow
      _ ≤ n.choose (k - α) * (n - k + α).choose α := Nat.mul_le_mul_right _ hhigh
      _ = n.choose k * k.choose α := hbinom
  exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hα_le_k)

end EulerianDoubleCounting

section ModuloGroupSampling

/-- Residue class modulo `b` in `Fin n`. -/
def modGroup (n b : ℕ) (j : Fin b) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val % b = j.val

theorem modGroup_nonempty {n b : ℕ} (hbn : b ≤ n) (j : Fin b) : (modGroup n b j).Nonempty := by
  have hj : j.val < n := lt_of_lt_of_le j.isLt hbn
  refine ⟨⟨j.val, hj⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  exact Nat.mod_eq_of_lt j.isLt

theorem card_modGroup_mul_le {n b : ℕ} (hbn : b ≤ n) (j : Fin b) :
    (modGroup n b j).card * b ≤ 2 * n := by
  have hinj : (modGroup n b j).card ≤ n / b + 1 := by
    let f : {i : Fin n // i ∈ modGroup n b j} → Fin (n / b + 1) := fun i =>
      ⟨i.val.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.val.isLt))⟩
    have hf : Function.Injective f := by
      intro i₁ i₂ heq
      have hdiv : i₁.val.val / b = i₂.val.val / b := congrArg Fin.val heq
      have hm₁ : i₁.val.val % b = j.val := (mem_filter.mp i₁.prop).2
      have hm₂ : i₂.val.val % b = j.val := (mem_filter.mp i₂.prop).2
      apply Subtype.ext
      apply Fin.ext
      calc
        i₁.val.val = b * (i₁.val.val / b) + i₁.val.val % b := (Nat.div_add_mod i₁.val.val b).symm
        _ = b * (i₂.val.val / b) + i₂.val.val % b := by rw [hdiv, hm₁, hm₂]
        _ = i₂.val.val := Nat.div_add_mod i₂.val.val b
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  calc
    (modGroup n b j).card * b ≤ (n / b + 1) * b := by gcongr
    _ = (n / b) * b + b := by ring
    _ ≤ n + b := by gcongr; exact Nat.div_mul_le_self n b
    _ ≤ 2 * n := by omega

/-- Sampling one coordinate per modulo-`b` group in `Fin n` (CLY22 Lemma 3.1). -/
abbrev GroupSampleSeed (n b : ℕ) : Type :=
  ∀ j : Fin b, {i : Fin n // i ∈ modGroup n b j}

open Classical in
private theorem groupSample_single_miss_le {n b : ℕ} (hbn : b ≤ n) (hn : 1 ≤ n) (z : BitString n)
    (j : Fin b) :
    let good := Finset.univ.filter fun i : {i : Fin n // i ∈ modGroup n b j} => z i.val = false
    let ones := Finset.univ.filter fun i : {i : Fin n // i ∈ modGroup n b j} => z i.val = true
    (good.card : ℝ) / ((modGroup n b j).card : ℝ) ≤
      Real.exp (-((ones.card : ℝ) * b) / (2 * n)) := by
  intro good ones
  have hg_pos : (0 : ℝ) < (modGroup n b j).card :=
    Nat.cast_pos.mpr (modGroup_nonempty hbn j).card_pos
  have hsplit : good.card + ones.card = (modGroup n b j).card := by
    have hdisj : Disjoint good ones := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (mem_filter.mp hi1).2
      have h2 := (mem_filter.mp hi2).2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    have hunion : good ∪ ones = Finset.univ := by
      ext i
      simp only [mem_union, mem_univ, iff_true]
      cases hzi : z i.val <;> simp [good, ones, hzi]
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_coe]
  have h1sub : (good.card : ℝ) / ((modGroup n b j).card : ℝ) =
      1 - (ones.card : ℝ) / ((modGroup n b j).card : ℝ) := by
    field_simp
    cast_linarith [hsplit]
  rw [h1sub]
  refine (Real.add_one_le_exp (-((ones.card : ℝ) / ((modGroup n b j).card : ℝ))) |>.trans_eq'
    (by ring)).trans (Real.exp_le_exp.mpr ?_)
  have hgm : ((modGroup n b j).card : ℝ) * b ≤ 2 * n := by
    exact_mod_cast card_modGroup_mul_le hbn j
  have hn_pos : (0 : ℝ) < 2 * n := by positivity
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hn_pos hg_pos]
  calc
    (ones.card : ℝ) * b * ((modGroup n b j).card : ℝ)
      = (ones.card : ℝ) * (((modGroup n b j).card : ℝ) * b) := by ring
    _ ≤ (ones.card : ℝ) * (2 * n) := by gcongr

open Classical in
private theorem weight_eq_sum_filter_modGroup {n b : ℕ} (hb : 1 ≤ b) (z : BitString n) :
    weight z = ∑ j : Fin b,
        (Finset.univ.filter fun i : {i : Fin n // i ∈ modGroup n b j} => z i.val = true).card := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun i : Fin n => (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b))
    (s := Finset.univ.filter fun i : Fin n => z i = true) (t := Finset.univ)
    (fun _ _ => mem_univ _)
  rw [weight, hpart]
  refine sum_congr rfl fun j _ => ?_
  refine Finset.card_bij (fun i hi => ⟨i, mem_filter.mpr ⟨mem_univ _,
      congrArg Fin.val (mem_filter.mp hi).2⟩⟩)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hi).1).2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun i hi => ⟨i.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩,
      Fin.ext (mem_filter.mp i.prop).2⟩, Subtype.ext rfl⟩)

open Classical in
theorem groupSample_miss_prob_le {n b r : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (hn : 1 ≤ n)
    {z : BitString n} (hr : r ≤ weight z) :
    ((Finset.univ.filter fun w : GroupSampleSeed n b => ∀ j, z (w j).val = false).card : ℝ) /
        (Fintype.card (GroupSampleSeed n b) : ℝ) ≤
      Real.exp (-(b * r : ℝ) / (2 * n)) := by
  let good : ∀ j : Fin b, Finset {i : Fin n // i ∈ modGroup n b j} := fun j =>
    Finset.univ.filter fun i => z i.val = false
  let ones : ∀ j : Fin b, Finset {i : Fin n // i ∈ modGroup n b j} := fun j =>
    Finset.univ.filter fun i => z i.val = true
  have hpi_good :
      (Finset.univ.filter fun w : GroupSampleSeed n b => ∀ j, z (w j).val = false) =
        Fintype.piFinset good := by
    ext w
    simp [Fintype.mem_piFinset, good]
  rw [hpi_good, Fintype.card_piFinset, Fintype.card_pi]
  simp only [Fintype.card_coe]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hsum_ones : r ≤ ∑ j : Fin b, (ones j).card := by
    dsimp only [ones]
    rwa [← weight_eq_sum_filter_modGroup hb z]
  calc
    ∏ j : Fin b, ((good j).card : ℝ) / ((modGroup n b j).card : ℝ)
      ≤ ∏ j : Fin b, Real.exp (-(((ones j).card : ℝ) * b) / (2 * n)) :=
        by gcongr with j _; exact groupSample_single_miss_le hbn hn z j
    _ = Real.exp (∑ j : Fin b, -(((ones j).card : ℝ) * b) / (2 * n)) :=
        (Real.exp_sum Finset.univ _).symm
    _ ≤ Real.exp (-(b * r : ℝ) / (2 * n)) := by
        apply Real.exp_le_exp.mpr
        have hsum_r : (r : ℝ) ≤ ∑ j : Fin b, ((ones j).card : ℝ) := by exact_mod_cast hsum_ones
        simp_rw [neg_div]
        rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.sum_div, ← Finset.sum_mul,
          div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * n)]
        nlinarith [show (0 : ℝ) ≤ b by positivity]

end ModuloGroupSampling

section ModerateHash

/-- Equality of parity outputs and sampled coordinates tests the XOR difference. -/
private theorem append_parity_coord_eq_iff {n m b : ℕ} (rows : Fin m → Finset (Fin n))
    (w : Fin b → Fin n) (x y : BitString n) :
    (Fin.append (fun v => parityOn (rows v) x) (fun j => x (w j)) =
      Fin.append (fun v => parityOn (rows v) y) (fun j => y (w j))) ↔
    ((∀ v : Fin m, parityOn (rows v) (x + y) = false) ∧ (∀ j : Fin b, (x + y) (w j) = false)) := by
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun j => ?_⟩
    · have hv := h (Fin.castAdd b v)
      simp only [Fin.append_left] at hv
      rw [parityOn_add, hv, Bool.xor_self]
    · have hj := h (Fin.natAdd m j)
      simp only [Fin.append_right] at hj
      change x (w j) + y (w j) = false
      rw [hj, BooleanRing.add_self]
      rfl
  · rintro ⟨h1, h2⟩ idx
    cases idx using Fin.addCases with
    | left v =>
      simp only [Fin.append_left]
      have hv : parityOn (rows v) (x + y) = false := h1 v
      rw [parityOn_add] at hv
      cases hx : parityOn (rows v) x <;> cases hy : parityOn (rows v) y <;> simp_all
    | right j =>
      simp only [Fin.append_right]
      have hj : x (w j) + y (w j) = false := h2 j
      cases hxj : x (w j) <;> cases hyj : y (w j) <;> simp_all

/-- For any injective input labelling, a collision of the incidence detector with
appended coordinates means the labelled difference is Eulerian and misses the samples. -/
theorem incidence_coll_iff {n m b k : ℕ} (edgeMap : Fin k → Sym2 (Fin m))
    {label : Fin n → Fin k} (hinj : Function.Injective label)
    {rows : Fin m → Finset (Fin n)} {C : Circuit (fullSignature 2 Bool) n m}
    (hdet : C.Computes fullInterpretation (fun x v => parityOn (rows v) x))
    (hrows : ∀ v i, i ∈ rows v ↔ v ∈ edgeMap (label i))
    (x y : BitString n) (w : Fin b → Fin n) :
    (b2CircuitAppendCoords C w).eval fullInterpretation x =
        (b2CircuitAppendCoords C w).eval fullInterpretation y ↔
      IsEulerianEdgeSet edgeMap ((univ.filter fun i => (x + y) i = true).image label) ∧
        ∀ j, (x + y) (w j) = false := by
  rw [eval_b2CircuitAppendCoords, eval_b2CircuitAppendCoords, hdet x, hdet y,
    append_parity_coord_eq_iff]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  rw [filter_image, card_image_of_injective _ hinj, parityOn, decide_eq_false_iff_not,
    ← Nat.odd_iff, Nat.not_odd_iff_even]
  refine iff_of_eq (congrArg Even (congrArg Finset.card ?_))
  ext i
  simp [hrows, and_comm]

/-- Probability that a uniform permutation sends a nonempty support to an Eulerian set. -/
theorem perm_eulerian_prob_le {m n g r : ℕ} {G : SimpleGraph (Fin m)}
    (hcyc : (g : ℕ∞) ≤ G.egirth) {edgeMap : Fin n → Sym2 (Fin m)}
    (hinj : Function.Injective edgeMap)
    (hmem : ∀ e, edgeMap e ∈ G.edgeSet) {S_x : Finset (Fin n)}
    (hSx_ne : S_x.Nonempty) (hkr : S_x.card ≤ r) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        IsEulerianEdgeSet edgeMap (S_x.image (σ : Fin n → Fin n))).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) := by
  let D_set := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    IsEulerianEdgeSet edgeMap (S_x.image (σ : Fin n → Fin n))
  let k := S_x.card
  have hS_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hg : 3 ≤ g
  case neg =>
    rw [show (g - 1) / 2 = 0 by omega, Nat.choose_zero_right, Nat.cast_one, div_one,
      div_le_iff₀ hS_pos, one_mul]
    exact_mod_cast D_set.card_le_univ
  by_cases hkg : k < g
  · have hD_empty : D_set = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro σ hσ
      have hne_im : (S_x.image (σ : Fin n → Fin n)).Nonempty := Finset.Nonempty.image hSx_ne _
      have hcard_im : (S_x.image (σ : Fin n → Fin n)).card < g := by
        rw [card_image_of_injective _ σ.injective]
        exact hkg
      exact not_isEulerian_of_card_lt_girth hcyc hinj hmem hne_im hcard_im (mem_filter.mp hσ).2
    simp [D_set, hD_empty]
  · have hgk : g ≤ k := le_of_not_gt hkg
    have hk_le_n : k ≤ n := by simpa [k] using S_x.card_le_univ
    have hperm := perm_image_card_eq_subset_card_mul S_x (rfl : S_x.card = k)
      (IsEulerianEdgeSet edgeMap)
    have heul_le := card_eulerian_subsets_le hcyc hinj hmem (by omega) hgk hk_le_n
    have hchoose_r_pos : 0 < (n - r + (g - 1) / 2).choose ((g - 1) / 2) :=
      Nat.choose_pos (by omega)
    have hchoose_mono : (n - r + (g - 1) / 2).choose ((g - 1) / 2) ≤
        (n - k + (g - 1) / 2).choose ((g - 1) / 2) :=
      Nat.choose_le_choose _ (by omega)
    have hfact_eq : Fintype.card (Equiv.Perm (Fin n)) =
        n.choose k * (k.factorial * (n - k).factorial) := by
      rw [Fintype.card_perm, Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial hk_le_n]
      ring
    have hnat : D_set.card * (n - r + (g - 1) / 2).choose ((g - 1) / 2) ≤
        Fintype.card (Equiv.Perm (Fin n)) := by
      calc
        D_set.card * (n - r + (g - 1) / 2).choose ((g - 1) / 2)
          ≤ D_set.card * (n - k + (g - 1) / 2).choose ((g - 1) / 2) := by gcongr
        _ = (Finset.univ.filter fun U : Finset (Fin n) =>
                U.card = k ∧ IsEulerianEdgeSet edgeMap U).card *
              (n - k + (g - 1) / 2).choose ((g - 1) / 2) *
              (k.factorial * (n - k).factorial) := by
            dsimp only [D_set]
            rw [hperm]
            ring
        _ ≤ n.choose k * (k.factorial * (n - k).factorial) := by gcongr
        _ = Fintype.card (Equiv.Perm (Fin n)) := hfact_eq.symm
    rw [div_le_div_iff₀ hS_pos (by exact_mod_cast hchoose_r_pos), one_mul]
    exact_mod_cast hnat

/-- For any edge-labelling `edgeMap : Fin k → Sym2 (Fin m)` into `G.edgeSet` and any seed-indexed
assignment `label : ι → Fin n → Fin k` with `1 ≤ n`, the incidence-parity rows
`{i | v ∈ edgeMap (label σ i)}` admit a `B₂` circuit of size at most `2 * n`. -/
theorem exists_incidence_detCircuit_of_edgeMap {n m k : ℕ} {ι : Type}
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)}
    {edgeMap : Fin k → Sym2 (Fin m)} (hmem : ∀ e, edgeMap e ∈ G.edgeSet)
    (label : ι → Fin n → Fin k) (σ : ι) :
    ∃ c : Circuit (fullSignature 2 Bool) n m,
      c.Computes fullInterpretation
        (fun x v => parityOn (Finset.univ.filter fun i => v ∈ edgeMap (label σ i)) x) ∧
      c.size ≤ 2 * n := by
  classical
  let detRows : Fin m → Finset (Fin n) := fun v =>
    Finset.univ.filter fun i => v ∈ edgeMap (label σ i)
  have hrow_sum : ∑ v : Fin m, (detRows v).card = 2 * n := by
    simp only [detRows, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpt : ∀ i : Fin n, ∑ v : Fin m, (if v ∈ edgeMap (label σ i) then 1 else 0) = 2 := by
      intro i
      rw [← Finset.card_filter]
      have hGe := hmem (label σ i)
      rcases heq : edgeMap (label σ i) with ⟨a, b⟩
      rw [heq] at hGe
      have hpair : (Finset.univ.filter fun v : Fin m => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
      rw [hpair, card_pair (G.ne_of_adj hGe)]
    simp [hpt, Nat.mul_comm]
  have hrow_ne : ∃ v : Fin m, (detRows v).Nonempty := by
    let i₀ : Fin n := ⟨0, hn⟩
    rcases heq : edgeMap (label σ i₀) with ⟨a, b⟩
    exact ⟨a, i₀, mem_filter.mpr ⟨mem_univ _, by simp [heq]⟩⟩
  exact exists_b2Circuit_multiParity_le_of_sum_le detRows hrow_ne hrow_sum.le

/-- The incidence parity detector costs at most two gates per input, also when a
seed labels the inputs by a subset of the graph edges. -/
private theorem exists_incidence_detCircuit {n m k : ℕ} {ι : Type}
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] (hcard : G.edgeFinset.card = k) (label : ι → Fin n → Fin k) :
    ∃ (edgeMap : Fin k → Sym2 (Fin m)) (detRows : ι → Fin m → Finset (Fin n))
      (detCircuit : ι → Circuit (fullSignature 2 Bool) n m),
      Function.Injective edgeMap ∧ (∀ e, edgeMap e ∈ G.edgeSet) ∧
      (∀ σ v i, i ∈ detRows σ v ↔ v ∈ edgeMap (label σ i)) ∧
      (∀ σ, (detCircuit σ).Computes fullInterpretation (fun x v => parityOn (detRows σ v) x) ∧
        (detCircuit σ).size ≤ 2 * n) := by
  classical
  let edgeEquiv : Fin k ≃ G.edgeFinset :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hcard.symm)
  let edgeMap : Fin k → Sym2 (Fin m) := fun e => (edgeEquiv e).val
  have hinj : Function.Injective edgeMap := fun e₁ e₂ h => edgeEquiv.injective (Subtype.ext h)
  have hmem : ∀ e, edgeMap e ∈ G.edgeSet := fun e =>
    SimpleGraph.mem_edgeFinset.mp (edgeEquiv e).prop
  let detRows : ι → Fin m → Finset (Fin n) := fun σ v =>
    Finset.univ.filter fun i => v ∈ edgeMap (label σ i)
  have detExists : ∀ σ : ι,
      ∃ c : Circuit (fullSignature 2 Bool) n m,
        c.Computes fullInterpretation (fun x v => parityOn (detRows σ v) x) ∧ c.size ≤ 2 * n :=
    exists_incidence_detCircuit_of_edgeMap hn hmem label
  refine ⟨edgeMap, detRows, fun σ => Classical.choose (detExists σ), hinj, hmem,
    fun σ v i => by simp [detRows], fun σ => Classical.choose_spec (detExists σ)⟩

/-- Combine an incidence detector for small supports with independent coordinate
sampling for large supports. The two seed cardinalities multiply and the same error
budget suffices for both regimes. -/
theorem exists_incidenceHashB2 {n k m b r : ℕ} {ι κ : Type}
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card = k) (label : ι → Fin n → Fin k)
    (hinj : ∀ i, Function.Injective (label i)) (sample : κ → Fin b → Fin n) (ε : ℝ≥0)
    (hsmall : ∀ (edges : Fin k → Sym2 (Fin m)), Function.Injective edges →
      (∀ e, edges e ∈ G.edgeSet) → ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
        (#{i | IsEulerianEdgeSet edges (S.image (label i))} : ℝ) / Fintype.card ι ≤ ε)
    (hlarge : ∀ z : BitString n, r < weight z →
      (#{w | ∀ j, z (sample w j) = false} : ℝ) / Fintype.card κ ≤ ε) :
    ∃ H : AlmostUniversalHashB2 n (m + b) (2 * n) ε,
      @Fintype.card H.seed H.fintype = Fintype.card ι * Fintype.card κ := by
  obtain ⟨edges, rows, C, he, hm, hrows, hC⟩ := exists_incidence_detCircuit hn hcard label
  refine ⟨{
    seed := ι × κ
    circuit := fun s => b2CircuitAppendCoords (C s.1) (sample s.2)
    size_le := fun s => (size_b2CircuitAppendCoords _ _).symm ▸ (hC s.1).2
    universal := IsUniversalHash.of_card_div_le fun x y hxy => ?_ }, Fintype.card_prod _ _⟩
  let S := univ.filter fun i => (x + y) i = true
  let D := fun i => IsEulerianEdgeSet edges (S.image (label i))
  let W := fun w => ∀ j, (x + y) (sample w j) = false
  have heq : (univ.filter fun s : ι × κ =>
      (b2CircuitAppendCoords (C s.1) (sample s.2)).eval fullInterpretation x =
        (b2CircuitAppendCoords (C s.1) (sample s.2)).eval fullInterpretation y) =
      univ.filter fun s : ι × κ => D s.1 ∧ W s.2 := by
    refine filter_congr fun s _ => ?_
    exact incidence_coll_iff edges (hinj s.1) (hC s.1).1 (hrows s.1) x y (sample s.2)
  rw [← nnratCast_dens, heq, dens_filter_fst_and_snd D W]
  by_cases hr : #S ≤ r
  · refine (NNRat.cast_le.mpr (mul_le_of_le_one_right (by positivity) dens_le_one)).trans ?_
    rw [nnratCast_dens]
    exact hsmall edges he hm S (xorSupport_nonempty hxy) hr
  · refine (NNRat.cast_le.mpr (mul_le_of_le_one_left (by positivity) dens_le_one)).trans ?_
    rw [nnratCast_dens]
    exact hlarge (x + y) (lt_of_not_ge hr)

open Classical in
/-- Fixed-`n` nonuniform step after CLY22 Theorem 3.4: moderate-shrinkage `B₂` almost-universal
hash family of circuit size at most `2 * n` from a high-girth 1-detector combined with modulo-group
coordinate sampling. Because the conclusion is `Nonempty (AlmostUniversalHashB2 ...)` for fixed `n`
(constructed via `exists_highGirth_simpleGraph`, `Classical.choose`, and `Equiv.Perm (Fin n)`),
this theorem erases uniformity/explicitness, `𝔽₂`-linearity, and seed-cardinality bounds; see
`ExplicitHighGirth.lean` and `AsymptoticHash.lean` (`clyModerateHashB2` / `clyFinalHashB2`) for the
explicit binary-seeded families. Non-trivial shrinkage (`m + b < n`) with collision probability
strictly below `1` holds for instance at `n = 210, m = 42, b = 60, d = 10, g = 3, r = 10` (output
length `102 < 210`, collision probability `1 / 201 + exp (-10 / 7) < 1`). -/
theorem exists_moderateHashB2 {n m b d g r : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hg : 3 ≤ g) (hEdm : n ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) :
    Nonempty (AlmostUniversalHashB2 n (m + b) (2 * n)
      ⟨1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        Real.exp (-(b * r : ℝ) / (2 * n)), by positivity⟩) := by
  obtain ⟨G, hcard, _, hcyc⟩ := exists_highGirth_simpleGraph hg hball hEdm
  have _inst : ∀ j : Fin b, Nonempty {i : Fin n // i ∈ modGroup n b j} := fun j =>
    (modGroup_nonempty hbn j).to_subtype
  obtain ⟨H, _⟩ := exists_incidenceHashB2 (r := r) hn hcard
    (fun σ : Equiv.Perm (Fin n) => ⇑σ) (fun σ => σ.injective)
    (fun (w : GroupSampleSeed n b) j => (w j).val)
    ⟨1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
      Real.exp (-(b * r : ℝ) / (2 * n)), by positivity⟩
    (fun _ hi he _ hne hr => (perm_eulerian_prob_le hcyc hi he hne hr).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _)))
    (fun _ hr => (groupSample_miss_prob_le hb hbn hn hr.le).trans
      (le_add_of_nonneg_left (by positivity)))
  exact ⟨H⟩

end ModerateHash

end Cslib.MCSP.SharpMagnification
