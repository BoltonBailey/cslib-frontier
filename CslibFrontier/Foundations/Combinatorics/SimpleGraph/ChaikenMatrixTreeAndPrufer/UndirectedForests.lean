/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.AllMinors
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Undirected Kirchhoff–Chaiken `W`-Rooted Spanning-Forest Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
all-`CommRing` undirected Kirchhoff–Chaiken weighted `W`-rooted spanning-forest minor identity,
derived from `chaiken_principal_minor_inForest` by bijectively orienting every acyclic component
toward its unique root in `W`.

For single-root `W = {r}` on general vertex types, see
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree`
(`SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`).

## Main definitions

* `IsSpanningRootedForest`: `Prop`-valued structure characterizing undirected spanning `W`-rooted
  forests of a simple graph `G`.

## Main results

* `kirchhoff_chaiken_undirected_rootedForest`: for symmetric edge weights `wt : Sym2 (Fin n) → R`
  on `G`, `det (L|_{Wᶜ × Wᶜ})` equals the edge-weight sum over all edge subsets `E ⊆ G.edgeFinset`
  forming a spanning `W`-rooted forest of `G`.

## Implementation notes

The proof specializes `chaiken_principal_minor_inForest` to the symmetric weighted adjacency matrix
of `G`, filters to parent functions `f` whose arcs lie in `G`, and establishes a bijection
`f ↦ forestEdgeFinset W f` onto edge sets `E ⊆ G.edgeFinset` whose graph `SimpleGraph.fromEdgeSet E`
satisfies `IsSpanningRootedForest G W`:

* Acyclicity of `forestGraph W f` follows by considering a cycle vertex maximizing
  `rootStepDist W f`, forcing both incident cycle edges to point to its unique parent `f u`.
* Injectivity uses uniqueness of simple paths in an acyclic graph to recover `f i` as the second
  vertex on the path from `i` to its unique root in `W`.
* Surjectivity orients every non-root `i ∉ W` toward the second vertex on the unique path from `i`
  to its root in `W`, whose path length strictly decreases along `f`.

## References

* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* S. Chaiken and D. J. Kleitman, *Matrix tree theorems*, J. Combin. Theory Ser. A 24 (1978).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

universe u

/-- An undirected spanning `W`-rooted forest of `G`: an acyclic subgraph `F ≤ G` in which every
vertex reaches a unique root in `W`. -/
structure IsSpanningRootedForest {V : Type*} (G : SimpleGraph V)
    (W : Finset V) (F : SimpleGraph V) : Prop where
  /-- `F` is a subgraph of `G`. -/
  le : F ≤ G
  /-- `F` contains no cycles. -/
  isAcyclic : F.IsAcyclic
  /-- Every vertex `v` reaches a unique root `r ∈ W` in `F`. -/
  existsUnique_root : ∀ v : V, ∃! r : V, r ∈ W ∧ F.Reachable v r

private theorem edgesOfForest_injOn {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) :
    Set.InjOn (fun i : Fin n => s(i, f i)) ((Wᶜ : Finset (Fin n)) : Set (Fin n)) := by
  intro i hi j hj heq
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · have := h2 ▸ rootStepDist_step hf (Finset.mem_compl.mp hi)
    have := h1.symm ▸ rootStepDist_step hf (Finset.mem_compl.mp hj)
    omega

private theorem walk_snd_copy {V : Type*} {F : SimpleGraph V} {u v : V}
    (p : F.Walk u v) {u' v' : V} : ∀ (hu : u = u') (hv : v = v'), (p.copy hu hv).snd = p.snd
  | rfl, rfl => rfl

private theorem acyclic_path_eq_copy {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u v u' v' : V} {p : F.Walk u v} {q : F.Walk u' v'} (hp : p.IsPath) (hq : q.IsPath)
    (hu : u' = u) (hv : v' = v) : p = q.copy hu hv :=
  Subtype.mk.inj ((hF.subsingleton_path u v).elim ⟨p, hp⟩
    ⟨q.copy hu hv, (SimpleGraph.Walk.isPath_copy _ _ _).mpr hq⟩)

private def forestEdgeFinset {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Finset (Sym2 (Fin n)) :=
  Wᶜ.image fun i => s(i, f i)

private def forestGraph {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))

private theorem adj_forestGraph {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) (u v : Fin n) :
    (forestGraph W f).Adj u v ↔ (u ∉ W ∧ f u = v) ∨ (v ∉ W ∧ f v = u) := by
  simp only [forestGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, forestEdgeFinset,
    Finset.mem_image, Finset.mem_compl, Sym2.eq_iff]
  refine ⟨by rintro ⟨⟨_, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩ <;> simp [hi], ?_⟩
  rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨⟨u, h, .inl ⟨rfl, rfl⟩⟩, (hf.ne_self_of_notMem u h).symm⟩
  · exact ⟨⟨v, h, .inr ⟨rfl, rfl⟩⟩, hf.ne_self_of_notMem v h⟩

private theorem exists_path_to_root_of_rootedInForest {n : ℕ} {W : Finset (Fin n)}
    {f : Fin n → Fin n} (hf : IsRootedInForest W f) (i : Fin n) :
    ∃ p : (forestGraph W f).Walk i (f^[n] i), p.IsPath ∧ (i ∉ W → p.snd = f i) := by
  suffices ∀ (k : ℕ) (j : Fin n), rootStepDist W f j = k →
      ∃ p : (forestGraph W f).Walk j (f^[n] j), p.IsPath ∧
        (∀ x ∈ p.support, rootStepDist W f x ≤ k) ∧ (j ∉ W → p.snd = f j) by
    obtain ⟨p, hp, _, hsnd⟩ := this (rootStepDist W f i) i rfl
    exact ⟨p, hp, hsnd⟩
  intro k
  induction k with
  | zero =>
    intro j hdj
    have hjW : j ∈ W := by_contra fun h => by
      have := rootStepDist_step hf h
      omega
    exact ⟨SimpleGraph.Walk.nil.copy rfl (Function.iterate_fixed (hf.fixed_on_roots _ hjW) n).symm,
      by simp, by simp [hdj], fun h => absurd hjW h⟩
  | succ k ih =>
    intro j hdj
    have hj : j ∉ W := fun h => by
      have := rootStepDist_zero_of_mem hf h
      omega
    have hstep := rootStepDist_step hf hj
    obtain ⟨q, hq, hqle, _⟩ := ih (f j) (by omega)
    have hadj : (forestGraph W f).Adj j (f j) := (adj_forestGraph hf j (f j)).mpr (.inl ⟨hj, rfl⟩)
    refine ⟨(SimpleGraph.Walk.cons hadj q).copy rfl (hf.iterate_step j), ?_, ?_,
      fun _ => by rw [walk_snd_copy, SimpleGraph.Walk.snd_cons]⟩
    · refine (SimpleGraph.Walk.isPath_copy _ _ _).mpr
        ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, fun h => ?_⟩)
      have := hqle j h
      omega
    · intro x hx
      simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      exact hx.elim (fun h => h ▸ hdj.le) fun h => Nat.le_succ_of_le (hqle x h)

private theorem isSpanningRootedForest_of_rootedInForest {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} {f : Fin n → Fin n} (hf : IsRootedInForest W f)
    (hadjG : ∀ i ∈ Wᶜ, G.Adj i (f i)) :
    IsSpanningRootedForest G W (forestGraph W f) := by
  set F := forestGraph W f
  have hF_le : F ≤ G := fun u v huv => (adj_forestGraph hf u v).mp huv |>.elim
    (fun ⟨h, h'⟩ => h' ▸ hadjG u (Finset.mem_compl.mpr h))
    (fun ⟨h, h'⟩ => (h' ▸ hadjG v (Finset.mem_compl.mpr h)).symm)
  have hF_acyc : F.IsAcyclic := by
    by_contra hnot
    obtain ⟨v₀, c₀, hc₀⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image c₀.support.toFinset (rootStepDist W f)
      ⟨v₀, List.mem_toFinset.mpr c₀.start_mem_support⟩
    set c := c₀.rotate u (List.mem_toFinset.mp hu)
    have hc : c.IsCycle := hc₀.rotate _
    have hsnd_mem {a b} (p : F.Walk a b) (hp : ¬ p.Nil) : p.snd ∈ p.support := by
      cases p with
      | nil => exact absurd .nil hp
      | cons _ q => exact SimpleGraph.Walk.snd_cons .. ▸ List.mem_cons_of_mem _ q.start_mem_support
    have hforced {x} (hux : F.Adj u x) (hx : x ∈ c.support) : x = f u := by
      have hdx := hmax x <|
        List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff ..).mp hx)
      rcases (adj_forestGraph hf u x).mp hux with ⟨_, hfu⟩ | ⟨hxW, hfx⟩
      · exact hfu.symm
      · have := hfx ▸ rootStepDist_step hf hxW
        omega
    have hpen_mem : c.penultimate ∈ c.support := List.mem_reverse.mp <|
      SimpleGraph.Walk.support_reverse c ▸ SimpleGraph.Walk.snd_reverse c ▸
        hsnd_mem c.reverse hc.reverse.not_nil
    exact hc.snd_ne_penultimate <|
      (hforced (c.adj_snd hc.not_nil) (hsnd_mem c hc.not_nil)).trans
        (hforced (c.adj_penultimate hc.not_nil).symm hpen_mem).symm
  have hreach_inv {u v} : F.Reachable u v → f^[n] u = f^[n] v := fun ⟨p⟩ =>
    p.rec rfl fun {a b _} hab _ ih =>
      ((adj_forestGraph hf a b).mp hab |>.elim (fun ⟨_, h⟩ => h ▸ (hf.iterate_step a).symm)
        (fun ⟨_, h⟩ => h ▸ hf.iterate_step b)).trans ih
  exact ⟨hF_le, hF_acyc, fun v =>
    ⟨f^[n] v, ⟨hf.iterate_mem v, (exists_path_to_root_of_rootedInForest hf v).choose.reachable⟩,
      fun r ⟨hrW, hvr⟩ => by
        rw [hreach_inv hvr, Function.iterate_fixed (hf.fixed_on_roots _ hrW) n]⟩⟩

private theorem sum_forestArcWeight_adj_eq {R : Type u} [CommRing R] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → R) (W : Finset (Fin n)) :
    (∑ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0) W f) =
    ∑ f ∈ Finset.univ.filter (fun f => IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)),
      ∏ i ∈ Wᶜ, wt s(i, f i) := by
  symm
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h
  · exact Finset.prod_congr rfl fun i hi => (ite_eq_left (h i hi)).symm
  · push Not at h
    obtain ⟨i, hi, hnot⟩ := h
    exact (Finset.prod_eq_zero hi (ite_eq_right hnot)).symm

private theorem forestEdgeFinset_injOn {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    {f₁ f₂ : Fin n → Fin n} (hf₁ : IsRootedInForest W f₁) (hf₂ : IsRootedInForest W f₂)
    (hadj₁ : ∀ i ∈ Wᶜ, G.Adj i (f₁ i)) (heq : forestEdgeFinset W f₁ = forestEdgeFinset W f₂) :
    f₁ = f₂ := by
  have hF := isSpanningRootedForest_of_rootedInForest hf₁ hadj₁
  funext i
  by_cases hi : i ∈ W
  · rw [hf₁.fixed_on_roots i hi, hf₂.fixed_on_roots i hi]
  · obtain ⟨p₁, hp₁, hs₁⟩ := exists_path_to_root_of_rootedInForest hf₁ i
    have hFeq : forestGraph W f₂ = forestGraph W f₁ :=
      congrArg (SimpleGraph.fromEdgeSet ∘ SetLike.coe) heq.symm
    obtain ⟨p₂, hp₂, hs₂⟩ : ∃ p : (forestGraph W f₁).Walk i (f₂^[n] i),
        p.IsPath ∧ (i ∉ W → p.snd = f₂ i) := hFeq ▸ exists_path_to_root_of_rootedInForest hf₂ i
    rw [← hs₁ hi, ← hs₂ hi, acyclic_path_eq_copy hF.isAcyclic hp₁ hp₂ rfl
      ((hF.existsUnique_root i).unique ⟨hf₁.iterate_mem i, p₁.reachable⟩
        ⟨hf₂.iterate_mem i, p₂.reachable⟩).symm, walk_snd_copy]

/-- **Undirected Kirchhoff–Chaiken weighted `W`-rooted spanning-forest theorem:** for symmetric
edge weights `wt : Sym2 (Fin n) → R` on `G`, orienting every tree component toward its unique root
in `W` identifies `det (L|_{Wᶜ × Wᶜ})` (for the Laplacian of the weighted adjacency matrix) with
the edge-weight sum over all edge subsets `E ⊆ G.edgeFinset` forming a spanning `W`-rooted forest
of `G` (recovering Kirchhoff's weighted spanning-tree sum at `W = {r}`). -/
theorem kirchhoff_chaiken_undirected_rootedForest {R : Type u} [CommRing R] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → R)
    (W : Finset (Fin n))
    [DecidablePred fun E : Finset (Sym2 (Fin n)) =>
      IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))] :
    (finsetComplMinor
      (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0).laplacian W W rfl).det =
      ∑ E ∈ G.edgeFinset.powerset.filter (fun E : Finset (Sym2 (Fin n)) =>
          IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))),
        ∏ e ∈ E, wt e := by
  rw [chaiken_principal_minor_inForest, sum_forestArcWeight_adj_eq]
  refine Finset.sum_nbij (forestEdgeFinset W) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨_, hf, hadjG⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun i hi =>
        SimpleGraph.mem_edgeFinset.mpr (hadjG i hi)),
      isSpanningRootedForest_of_rootedInForest hf hadjG⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨_, hf₁, hadj₁⟩ := Finset.mem_filter.mp hf₁
    exact forestEdgeFinset_injOn hf₁ (Finset.mem_filter.mp hf₂).2.1 hadj₁ heq
  · intro E hE
    obtain ⟨hE_sub, hF⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hE)
    set F := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
    choose root hr huniq using hF.existsUnique_root
    choose path hpath using fun v => (hr v).2.exists_isPath
    let f v := if v ∈ W then v else (path v).snd
    have hne {i} (hi : i ∉ W) : ¬ (path i).Nil :=
      SimpleGraph.Walk.not_nil_of_ne fun h => hi (h ▸ (hr i).1)
    have hroot_adj {u v} (h : F.Adj u v) : root u = root v :=
      (huniq u (root v) ⟨(hr v).1, h.reachable.trans (hr v).2⟩).symm
    have hadj {i} (hi : i ∉ W) : F.Adj i (f i) :=
      (show (path i).snd = f i from (ite_eq_right hi).symm) ▸ (path i).adj_snd (hne hi)
    have hlen {i} (hi : i ∉ W) : (path (f i)).length + 1 = (path i).length := by
      rw [acyclic_path_eq_copy hF.isAcyclic (hpath _) (hpath i).tail
        (show (path i).snd = f i from (ite_eq_right hi).symm) (hroot_adj (hadj hi)),
        SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_tail_add_one (hne hi)]
    have hreach : ∀ k v, (path v).length ≤ k → f^[k] v ∈ W :=
      Nat.rec
        (fun v hv => by_contra fun h => absurd ((hlen h).trans_le hv) (Nat.not_succ_le_zero _))
        fun k ih v hv => if hvW : v ∈ W then
          (Function.iterate_fixed (show f v = v from ite_eq_left hvW) (k + 1)).symm ▸ hvW
        else Function.iterate_succ_apply f k v ▸
          ih (f v) (Nat.le_of_lt_succ ((hlen hvW).trans_le hv))
    refine ⟨f, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun _ h => ite_eq_left h, fun _ h => (hadj h).ne.symm, fun v => hreach n v
        (Nat.le_of_succ_le <| by simpa only [SimpleGraph.Walk.length_support, Fintype.card_fin]
          using (hpath v).support_nodup.length_le_card)⟩,
      fun _ h => hF.le (hadj (Finset.mem_compl.mp h))⟩), Finset.Subset.antisymm
      (Finset.image_subset_iff.mpr fun i hi =>
        ((SimpleGraph.fromEdgeSet_adj _).mp (hadj (Finset.mem_compl.mp hi))).1)
      fun e => Sym2.ind (fun u v he => ?_) e⟩
    have huv : F.Adj u v := (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨he, (SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hE_sub he)).ne⟩
    have horient {x y} (hxy : F.Adj x y) (hy : y ∈ (path x).support) :
        s(x, y) ∈ forestEdgeFinset W f := by
      have hx : x ∉ W := fun hxW => hxy.ne <| (List.mem_singleton.mp <| by
        simpa only [acyclic_path_eq_copy hF.isAcyclic (hpath x) .nil rfl (huniq x x ⟨hxW, .refl x⟩),
          SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil] using hy).symm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_compl.mpr hx, by
        simp [f, hx, hF.isAcyclic.eq_snd_of_adj_start (hpath x) hxy hy]⟩
    exact (em (v ∈ (path u).support)).elim (horient huv) fun hv => Sym2.eq_swap ▸
      horient huv.symm <| acyclic_path_eq_copy hF.isAcyclic (hpath v)
        ((SimpleGraph.Walk.cons_isPath_iff huv.symm (path u)).mpr ⟨hpath u, hv⟩) rfl
        (hroot_adj huv) ▸ by simp [SimpleGraph.Walk.support_copy]
  · exact fun f hf => (Finset.prod_image (edgesOfForest_injOn (Finset.mem_filter.mp hf).2.1)).symm

end Cslib.Combinatorics.ChaikenAndPrufer
