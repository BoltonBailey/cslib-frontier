/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
import Cslib.Foundations.Relation.Preserves
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Strongly connected components

Kosaraju's algorithm for the strongly connected components of a directed graph given by adjacency
lists `adj : V → List V`, together with their condensation topological order, following
[Cormen et al.][CLRS2009] (see also [Tarjan][Tarjan1972]). Linear-time iterative execution on the
standard-basis word RAM is proved in `CslibFrontier.Algorithms.WordRAM.DFS`.

From a vertex list `vs` covering `V`, `Cslib.Algorithms.Lean.DFS.sccs adj vs`:
1. computes the finishing order `ord = topologicalSort adj vs` of depth-first search on `adj`;
2. builds the transpose adjacency lists `transposeAdj adj vs` by scanning `vs` and `adj u`;
3. traverses `ord` in the transpose graph (`peelSCCs`), emitting each newly reached tree as one
   strongly connected component.

Because the component finishing lemma (`dfs_scc_finished_order`) places at least one vertex of
every upstream component before every vertex of a downstream component in `ord`, each root peeled
in `transposeAdj adj vs` sees no unvisited upstream vertices and visits its exact strongly
connected component. Moreover, emitted components appear in forward topological order of the
condensation DAG: every edge `u → v` goes from a component of index `i` to a component of index
`j` with `i ≤ j`.

## Main definitions

* `Cslib.Algorithms.Lean.DFS.IsSCCCondensation`: specification of a duplicate-free partition of `V`
  into nonempty `StronglyConnected` classes ordered topologically.
* `Cslib.Algorithms.Lean.DFS.transposeAdj`: transpose adjacency lists.
* `Cslib.Algorithms.Lean.DFS.peelSCCs`, `Cslib.Algorithms.Lean.DFS.sccs`: Kosaraju's second pass
  and two-pass SCC decomposition.
* `Cslib.Algorithms.Lean.DFS.indexComponentsAux`, `Cslib.Algorithms.Lean.DFS.indexComponents`: map
  each vertex to its component's topological index.

## Main results

* `Cslib.Algorithms.Lean.DFS.sum_length_transposeAdj`: total length of transpose adjacency lists
  equals `outDegreeSum adj vs`.
* `Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs`: when `vs` lists every vertex, `sccs adj vs`
  satisfies `IsSCCCondensation adj`.
* `Cslib.Algorithms.Lean.DFS.IsSCCCondensation.indexComponents_eq_iff`,
  `Cslib.Algorithms.Lean.DFS.IsSCCCondensation.indexComponents_le_of_edge`: component-index
  equivalence and condensation monotonicity.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
* [R. E. Tarjan, *Depth-first search and linear graph algorithms*][Tarjan1972]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.DFS

open scoped List

variable {V : Type*}

/-! ### Condensation specification -/

/-- A topological decomposition of `(V, adj)` into strongly connected components: nonempty lists
partitioning `V` without duplicates, each an equivalence class of `StronglyConnected adj`, ordered
so every edge `u → v` has `u`'s component index at most `v`'s. -/
structure IsSCCCondensation (adj : V → List V) (comps : List (List V)) : Prop where
  /-- Every component is nonempty. -/
  ne_nil : ∀ c ∈ comps, c ≠ []
  /-- Across all components, no vertex appears twice. -/
  nodup_flatten : comps.flatten.Nodup
  /-- Every vertex appears in some component. -/
  mem_flatten : ∀ v, v ∈ comps.flatten
  /-- Two vertices share a component if and only if they are mutually reachable. -/
  same_comp_iff : ∀ u v, (∃ c ∈ comps, u ∈ c ∧ v ∈ c) ↔ StronglyConnected adj u v
  /-- Every edge `u → v` goes from component `i` to component `j` with `i ≤ j`. -/
  condensation_le : ∀ {i j : ℕ} (hi : i < comps.length) (hj : j < comps.length) {u v : V},
    u ∈ comps[i] → v ∈ comps[j] → Edge adj u v → i ≤ j

/-! ### Transpose adjacency lists -/

/-- Reverse every adjacency-list arc emanating from `vs`. -/
def transposeAdj [DecidableEq V] (adj : V → List V) (vs : List V) : V → List V :=
  vs.foldl (fun rev u => (adj u).foldl (fun rev v => Function.update rev v (u :: rev v)) rev)
    (fun _ => [])

section Transpose

variable [DecidableEq V] {adj : V → List V}

private theorem foldl_transpose_mem (u : V) (l : List V) (rev : V → List V) (w x : V) :
    x ∈ (l.foldl (fun rev v => Function.update rev v (u :: rev v)) rev) w ↔
      x ∈ rev w ∨ (x = u ∧ w ∈ l) := by
  induction l generalizing rev <;> simp_all [Function.update_apply]
  grind

private theorem foldl_vs_transpose_mem (vs : List V) (rev : V → List V) (w x : V) :
    x ∈ (vs.foldl
        (fun rev u => (adj u).foldl (fun rev v => Function.update rev v (u :: rev v)) rev)
        rev) w ↔
      x ∈ rev w ∨ (x ∈ vs ∧ w ∈ adj x) := by
  induction vs generalizing rev <;> simp_all [foldl_transpose_mem]
  grind

theorem mem_transposeAdj {vs : List V} {w x : V} :
    x ∈ transposeAdj adj vs w ↔ x ∈ vs ∧ w ∈ adj x := by
  simpa [transposeAdj] using foldl_vs_transpose_mem (adj := adj) vs (fun _ => []) w x

theorem edge_transposeAdj_iff {vs : List V} (hvs : ∀ v, v ∈ vs) {u v : V} :
    Edge (transposeAdj adj vs) u v ↔ Edge adj v u := by
  simp [Edge, mem_transposeAdj, hvs v]

theorem reflTransGen_edge_transposeAdj_iff {vs : List V} (hvs : ∀ v, v ∈ vs) {u v : V} :
    Relation.ReflTransGen (Edge (transposeAdj adj vs)) u v ↔
      Relation.ReflTransGen (Edge adj) v u := by
  rw [show Edge (transposeAdj adj vs) = Function.swap (Edge adj) from
    funext₂ fun _ _ => propext (edge_transposeAdj_iff hvs), Relation.reflTransGen_swap]

omit [DecidableEq V] in
/-- Consing onto one adjacency-list entry increases the total adjacency-list length by `1`. -/
theorem sum_length_update_cons {α β : Type*} [DecidableEq α] [Fintype α] (f : α → List β)
    (u : α) (v : β) :
    (∑ w, (Function.update f u (v :: f u) w).length) = (∑ w, (f w).length) + 1 := by
  rw [Finset.sum_apply_update_of_mem (Finset.mem_univ u) (fun _ => List.length),
    ← Finset.add_sum_erase _ (fun w => (f w).length) (Finset.mem_univ u), List.length_cons]
  omega

private theorem sum_length_foldl_update [Fintype V] (u : V) (l : List V) (rev : V → List V) :
    (∑ w, ((l.foldl (fun rev v => Function.update rev v (u :: rev v)) rev) w).length) =
      (∑ w, (rev w).length) + l.length := by
  induction l generalizing rev <;> simp_all [sum_length_update_cons]
  omega

private theorem sum_length_foldl_vs [Fintype V] (vs : List V) (rev : V → List V) :
    (∑ w, ((vs.foldl
        (fun rev u => (adj u).foldl (fun rev v => Function.update rev v (u :: rev v)) rev)
        rev) w).length) =
      (∑ w, (rev w).length) + outDegreeSum adj vs := by
  induction vs generalizing rev <;> simp_all [sum_length_foldl_update, outDegreeSum]
  omega

theorem sum_length_transposeAdj [Fintype V] (adj : V → List V) (vs : List V) :
    (∑ w, (transposeAdj adj vs w).length) = outDegreeSum adj vs := by
  simpa [transposeAdj] using sum_length_foldl_vs (adj := adj) vs (fun _ => [])

end Transpose

/-- `outDegreeSum` is additive over list concatenation. -/
theorem outDegreeSum_append (g : V → List V) (a b : List V) :
    outDegreeSum g (a ++ b) = outDegreeSum g a + outDegreeSum g b := by
  simp [outDegreeSum, List.map_append, List.sum_append]

/-! ### Kosaraju's second pass -/

/-- Peel strongly connected components in `revAdj` along finishing order `rs`. -/
def peelSCCs [DecidableEq V] (revAdj : V → List V) (k : ℕ) :
    Finset V → List V → List (List V)
  | _, [] => []
  | vis, r :: rs =>
    let s := visit revAdj k r ⟨vis, []⟩
    if s.finished.isEmpty then peelSCCs revAdj k s.visited rs
    else s.finished :: peelSCCs revAdj k s.visited rs

/-- **Kosaraju's algorithm**: compute strongly connected components in condensation topological
order from a vertex list `vs`. -/
def sccs [DecidableEq V] (adj : V → List V) (vs : List V) : List (List V) :=
  peelSCCs (transposeAdj adj vs) vs.length ∅ (topologicalSort adj vs)

section KosarajuProof

variable [DecidableEq V] {adj : V → List V}

omit [DecidableEq V] in
private theorem reach_of_closed {g : V → List V} {vis : Finset V}
    (hcl : ∀ u ∈ vis, ∀ v ∈ g u, v ∈ vis) {u w : V} (hu : u ∈ vis)
    (h : Relation.ReflTransGen (Edge g) u w) : w ∈ vis :=
  (Relation.preserves_reflTransGen_iff (r := Edge g) (P := (· ∈ vis))).mpr
    (fun v x hvx hv => hcl v hv x hvx) h hu

private theorem visit_nil_spec [Fintype V] {g : V → List V} {k : ℕ}
    (hk : Fintype.card V ≤ k) {vis : Finset V} (hcl : ∀ u ∈ vis, ∀ v ∈ g u, v ∈ vis) (r : V) :
    (∀ w, w ∈ (visit g k r ⟨vis, []⟩).visited ↔
        w ∈ vis ∨ Relation.ReflTransGen (Edge g) r w) ∧
      (visit g k r ⟨vis, []⟩).finished.Nodup ∧
      (∀ w, w ∈ (visit g k r ⟨vis, []⟩).finished ↔
        w ∉ vis ∧ Relation.ReflTransGen (Edge g) r w) := by
  obtain ⟨hnd, hdis, hvf⟩ := visit_nil_struct g k r vis
  have hdv : (dfs g k vis.toList).visited = vis := Finset.ext fun w =>
    (mem_dfs_visited_iff hk _ w).trans ⟨fun ⟨_, hu, h⟩ =>
      reach_of_closed hcl (Finset.mem_toList.1 hu) h, (⟨w, Finset.mem_toList.2 ·, .refl⟩)⟩
  have hv : (dfs g k (vis.toList ++ [r])).visited = (visit g k r ⟨vis, []⟩).visited := by
    simpa only [dfs, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      (congrArg State.visited (visit_eq_of_nil (adj := g) k r (dfs g k vis.toList).visited
        (dfs g k vis.toList).finished)).trans (by rw [hdv])
  have hvis (w : V) : w ∈ (visit g k r ⟨vis, []⟩).visited ↔
      w ∈ vis ∨ Relation.ReflTransGen (Edge g) r w := by
    simp only [← hv, mem_dfs_visited_iff hk, List.mem_append, Finset.mem_toList, List.mem_singleton]
    exact ⟨fun ⟨_, hu, huw⟩ => hu.elim (.inl <| reach_of_closed hcl · huw) (.inr <| · ▸ huw),
      (·.elim (⟨w, .inl ·, .refl⟩) (⟨r, .inr rfl, ·⟩))⟩
  exact ⟨hvis, hnd, fun w => by grind⟩

private theorem peelSCCs_spec [Fintype V] {vs : List V} (hvs : ∀ v, v ∈ vs)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    ∀ (rs : List V) (vis : Finset V),
      rs.Nodup →
      (∀ u ∈ vis, ∀ v ∈ transposeAdj adj vs u, v ∈ vis) →
      (∀ r ∈ rs, ∀ w, Relation.ReflTransGen (Edge adj) w r →
        ¬ Relation.ReflTransGen (Edge adj) r w →
        w ∈ vis ∨ ∃ z ∈ rs, StronglyConnected adj w z ∧ [z, r] <+ rs) →
      let comps := peelSCCs (transposeAdj adj vs) k vis rs
      (∀ c ∈ comps, c ≠ []) ∧
        comps.flatten.Nodup ∧
        (∀ w, w ∈ comps.flatten ↔
          w ∉ vis ∧ ∃ r ∈ rs, Relation.ReflTransGen (Edge adj) w r) ∧
        (∀ c ∈ comps, ∃ r, ∀ w, w ∈ c ↔ StronglyConnected adj r w) ∧
        (∀ {i j : ℕ} (hi : i < comps.length) (hj : j < comps.length) {u v : V},
          u ∈ comps[i] → v ∈ comps[j] → Edge adj u v → i ≤ j)
  | [], _, _, _, _ => by simp [peelSCCs]
  | r :: rs, vis, hnd, hcl, hord => by
    obtain ⟨hr, hrs_nd⟩ := List.nodup_cons.1 hnd
    obtain ⟨hvis, hnd_s, hfin⟩ := visit_nil_spec (g := transposeAdj adj vs) hk hcl r
    set s := visit (transposeAdj adj vs) k r ⟨vis, []⟩
    simp only [reflTransGen_edge_transposeAdj_iff hvs] at hvis hfin
    obtain ⟨ih_ne, ih_nd, ih_mem, ih_scc, ih_cond⟩ := peelSCCs_spec hvs hk rs s.visited hrs_nd
      (fun u hu v huv => (hvis v).2 <|
        ((hvis u).1 hu).imp (hcl u · v huv) (.head ((edge_transposeAdj_iff hvs).1 huv)))
      (fun r' hr' w h1 h2 => (hord r' (List.mem_cons_of_mem r hr') w h1 h2).elim
        (by grind [hvis w]) fun ⟨_, _, _, h⟩ => by cases h <;> grind [hvis w, StronglyConnected])
    dsimp only [peelSCCs]
    split_ifs with he
    · have hnil := List.isEmpty_iff.1 he
      exact ⟨ih_ne, ih_nd, fun w => by grind [ih_mem w, hvis w, hfin w], ih_scc, ih_cond⟩
    · have hne : s.finished ≠ [] := by simpa using he
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      refine ⟨List.forall_mem_cons.2 ⟨hne, ih_ne⟩, List.nodup_append.2 ⟨hnd_s, ih_nd,
        fun w h₁ _ h₂ e => ((ih_mem w).1 (e ▸ h₂)).1 ((hvis w).2 (.inr ((hfin w).1 h₁).2))⟩,
        fun w => by grind [List.flatten_cons, hfin w, ih_mem w, hvis w],
        List.forall_mem_cons.2 ⟨⟨r, fun w => (hfin w).trans ⟨fun ⟨hnv, hwr⟩ =>
          ⟨Classical.byContradiction fun hnrw => (hord r List.mem_cons_self w hwr hnrw).elim hnv
          fun ⟨_, _, _, h⟩ => match h with | .cons _ h | .cons_cons _ h => hr (h.subset (by simp)),
            hwr⟩, fun ⟨hrw, hwr⟩ => ⟨fun hwv => ((hfin x).1 hx).1 (reach_of_closed hcl hwv
            ((reflTransGen_edge_transposeAdj_iff hvs).2 (((hfin x).1 hx).2.trans hrw))), hwr⟩⟩⟩,
          ih_scc⟩,
        fun {i j} hi hj {u v} hu hv huv => match i, j with
          | 0, _ => Nat.zero_le _
          | _ + 1, 0 => absurd ((hvis u).2 (.inr (.head huv ((hfin v).1 hv).2)))
              ((ih_mem u).1 (List.mem_flatten.2 ⟨_, List.getElem_mem _, hu⟩)).1
          | _ + 1, _ + 1 => Nat.succ_le_succ
              (ih_cond (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hu hv huv)⟩

/-- **Correctness of Kosaraju's algorithm** [Cormen et al.][CLRS2009]: when `vs` lists every
vertex of `V`, `sccs adj vs` partitions `V` into nonempty strongly connected components in forward
condensation topological order. -/
theorem isSCCCondensation_sccs {vs : List V} (hvs : ∀ v, v ∈ vs) :
    IsSCCCondensation adj (sccs adj vs) := by
  let _ : Fintype V := Fintype.ofList vs hvs
  have hmem := mem_topologicalSort (adj := adj) hvs
  obtain ⟨hne, hnd, hflat, hscc, hcond⟩ := peelSCCs_spec (adj := adj) hvs (card_le_length hvs)
    (topologicalSort adj vs) ∅ (nodup_topologicalSort hvs) (by simp) fun _ _ w hwr hnrw =>
      (dfs_scc_finished_order (card_le_length hvs) vs (hmem w) hwr hnrw).elim
        fun z ⟨hwz, hsub⟩ => .inr ⟨z, hmem z, hwz, hsub⟩
  have hcover v := (hflat v).2 ⟨Finset.notMem_empty v, v, hmem v, .refl⟩
  exact ⟨hne, hnd, hcover, fun u v =>
    ⟨fun ⟨c, hc, hu, hv⟩ => (hscc c hc).elim fun _ hr => ((hr u).1 hu).symm.trans ((hr v).1 hv),
     fun huv => (List.mem_flatten.1 (hcover u)).elim fun c ⟨hc, hu⟩ =>
       (hscc c hc).elim fun _ hr => ⟨c, hc, hu, (hr v).2 (((hr u).1 hu).trans huv)⟩⟩, hcond⟩

end KosarajuProof

/-! ### Component-index table -/

/-- Auxiliary pass assigning each vertex in `c` its component index `idx`. -/
def indexComponentsAux [DecidableEq V] : ℕ → List (List V) → (V → ℕ) → V → ℕ
  | _, [], f => f
  | idx, c :: cs, f =>
    indexComponentsAux (idx + 1) cs (c.foldl (fun f v => Function.update f v idx) f)

/-- Map every vertex to the topological index of its component in `comps`. -/
def indexComponents [DecidableEq V] (comps : List (List V)) : V → ℕ :=
  indexComponentsAux 0 comps (fun _ => 0)

section IndexComponents

variable [DecidableEq V] {adj : V → List V}

/-- Folding constant updates over `c` sets exactly the members of `c` to `idx`. -/
theorem foldl_update_const (idx : ℕ) :
    ∀ (c : List V) (f : V → ℕ) (u : V),
      (c.foldl (fun f v => Function.update f v idx) f) u = if u ∈ c then idx else f u
  | [], _, _ => rfl
  | v :: vs, f, u => by
    rw [List.foldl_cons, foldl_update_const, Function.update_apply]
    by_cases hu : u ∈ vs <;> by_cases huv : u = v <;> simp [hu, huv]

private theorem indexComponentsAux_notMem (idx : ℕ) (cs : List (List V)) (f : V → ℕ) {u : V}
    (hnu : u ∉ cs.flatten) : indexComponentsAux idx cs f u = f u := by
  induction cs generalizing idx f <;> simp_all [indexComponentsAux, foldl_update_const]

private theorem indexComponentsAux_getElem :
    ∀ (idx : ℕ) (cs : List (List V)) (f : V → ℕ),
      cs.flatten.Nodup →
      ∀ {i : ℕ} (hi : i < cs.length) {u : V}, u ∈ cs[i] →
        indexComponentsAux idx cs f u = idx + i
  | _, [], _, _, _, hi, _, _ => by simp at hi
  | idx, c :: cs, f, hnd, 0, _, u, hu => by
    simp [indexComponentsAux, indexComponentsAux_notMem _ _ _
      (fun h => (List.nodup_append.1 hnd).2.2 u hu u h rfl), foldl_update_const, show u ∈ c from hu]
  | idx, c :: cs, f, hnd, _ + 1, hi, u, hu =>
    (indexComponentsAux_getElem (idx + 1) cs _ (List.nodup_append.1 hnd).2.1
      (Nat.lt_of_succ_lt_succ hi) hu).trans (Nat.add_right_comm ..)

theorem indexComponents_eq_of_mem {comps : List (List V)} (hnd : comps.flatten.Nodup)
    {i : ℕ} (hi : i < comps.length) {u : V} (hu : u ∈ comps[i]) :
    indexComponents comps u = i := by
  simpa [indexComponents] using indexComponentsAux_getElem 0 comps (fun _ => 0) hnd hi hu

namespace IsSCCCondensation

omit [DecidableEq V] in
theorem length_flatten_eq_card [Fintype V] {comps : List (List V)}
    (h : IsSCCCondensation adj comps) : comps.flatten.length = Fintype.card V :=
  h.nodup_flatten.length_eq_card_of_forall_mem h.mem_flatten

omit [DecidableEq V] in
theorem length_le_card [Fintype V] {comps : List (List V)}
    (h : IsSCCCondensation adj comps) : comps.length ≤ Fintype.card V := by
  rw [← h.length_flatten_eq_card]
  have hne := h.ne_nil
  clear h
  induction comps <;> grind [List.length_pos_of_ne_nil]

theorem indexComponents_lt {comps : List (List V)} (h : IsSCCCondensation adj comps) (v : V) :
    indexComponents comps v < comps.length :=
  (List.mem_flatten.1 (h.mem_flatten v)).elim fun _ ⟨hc, hv⟩ => (List.getElem_of_mem hc).elim
    fun _ ⟨hi, e⟩ => (indexComponents_eq_of_mem h.nodup_flatten hi (e ▸ hv)).symm ▸ hi

theorem mem_getElem_indexComponents {comps : List (List V)} (h : IsSCCCondensation adj comps)
    (v : V) : v ∈ comps[indexComponents comps v]'(h.indexComponents_lt v) :=
  (List.mem_flatten.1 (h.mem_flatten v)).elim fun _ ⟨hc, hv⟩ => (List.getElem_of_mem hc).elim
    fun _ ⟨hi, e⟩ => by simpa [indexComponents_eq_of_mem h.nodup_flatten hi (e ▸ hv)] using e ▸ hv

theorem indexComponents_eq_iff {comps : List (List V)} (h : IsSCCCondensation adj comps)
    (u v : V) : indexComponents comps u = indexComponents comps v ↔ StronglyConnected adj u v :=
  ⟨fun heq => (h.same_comp_iff u v).1 ⟨_, List.getElem_mem (h.indexComponents_lt u),
      h.mem_getElem_indexComponents u, by simpa [← heq] using h.mem_getElem_indexComponents v⟩,
    fun h' => ((h.same_comp_iff u v).2 h').elim fun _ ⟨hc, hu, hv⟩ => (List.getElem_of_mem hc).elim
      fun _ ⟨hi, e⟩ => (indexComponents_eq_of_mem h.nodup_flatten hi (e ▸ hu)).trans
        (indexComponents_eq_of_mem h.nodup_flatten hi (e ▸ hv)).symm⟩

theorem indexComponents_le_of_edge {comps : List (List V)} (h : IsSCCCondensation adj comps)
    {u v : V} (huv : Edge adj u v) :
    indexComponents comps u ≤ indexComponents comps v :=
  h.condensation_le (h.indexComponents_lt u) (h.indexComponents_lt v)
    (h.mem_getElem_indexComponents u) (h.mem_getElem_indexComponents v) huv

theorem indexComponents_le_of_reach {comps : List (List V)} (h : IsSCCCondensation adj comps)
    {u v : V} (huv : Relation.ReflTransGen (Edge adj) u v) :
    indexComponents comps u ≤ indexComponents comps v := by
  simpa only [Relation.reflTransGen_eq_self] using
    huv.lift (p := (· ≤ ·)) (indexComponents comps) (fun _ _ he => h.indexComponents_le_of_edge he)

theorem indexComponents_lt_of_edge {comps : List (List V)} (h : IsSCCCondensation adj comps)
    {u v : V} (huv : Edge adj u v) (hn : ¬ StronglyConnected adj u v) :
    indexComponents comps u < indexComponents comps v :=
  lt_of_le_of_ne (h.indexComponents_le_of_edge huv) (hn <| (h.indexComponents_eq_iff u v).1 ·)

end IsSCCCondensation

end IndexComponents

end Cslib.Algorithms.Lean.DFS
