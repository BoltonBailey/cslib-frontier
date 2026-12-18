/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.ReachabilityCost
public import CslibFrontier.GameTheory.Network.TriggeringModel
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.ReadOnce
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Sampling triggering sets on first visit

The DFS samples a whole predecessor set only on discovering the vertex. A row can have
correlated entries. Each row is opened at most once.

## Main definitions

* `rrDraw` draws a uniform root and runs the reverse search.
* `rrHandler` supplies independent responses to the search requests.

## Main results

* `evalWith_rrDraw` identifies the output law with reverse reachability in a presampled graph.
* `cost_rrDraw` identifies the sum of padded row lengths with the RIS cost of the output.

## References

* [TangShiXiao2015], §§2.2–2.3, pp. 1540–1541.
-/

public section

namespace Cslib.GameTheory.Network.TriggeringModel

open Cslib.Algorithms.Lean Cslib.OracleComp Cslib.Probability Finset

variable {V : Type} (G : Digraph V)

variable [DecidableEq V] [Fintype V]

open Classical in
/-- Traverse live predecessors in the same order as the incoming slots. A padding
slot cannot contribute a predecessor to a legal reply on an empty row. -/
@[expose] noncomputable def liveRow (u : V) (r : Reply G u) :=
  (rrRow (fun v => (G.inNeighbors v).toList) u).filter fun v => decide (v ∈ r.val)

private theorem mem_liveRow (u v : V) (r : Reply G u) :
    v ∈ liveRow G u r ↔ v ∈ r.val := by
  classical
  rw [liveRow, List.mem_filter, decide_eq_true_iff]
  refine and_iff_right_of_imp fun hv => ?_
  have hm : v ∈ (G.inNeighbors u).toList := Finset.mem_toList.mpr
    (Digraph.mem_inNeighbors.mpr (r.property v hv))
  rwa [rrRow, ite_eq_right (List.ne_nil_of_mem hm)]

/-- Query the row only on the first visit, then traverse its live predecessors. -/
@[expose] noncomputable def rrVisit : ℕ → V → DFS.State V → OracleComp (Reply G) (DFS.State V)
  | 0, _, s => pure s
  | depth + 1, u, s => do
    if u ∈ s.visited then return s
    let row ← query (spec := Reply G) u
    let t ← (liveRow G u row).foldlM (fun t v => rrVisit depth v t) ⟨insert u s.visited, s.finished⟩
    return ⟨t.visited, u :: t.finished⟩

private theorem evalPure_rrVisit (rows : ∀ v, Reply G v) (depth : ℕ) (u : V) (s : DFS.State V) :
    evalPure rows (rrVisit G depth u s) =
      DFS.visit (fun v => liveRow G v (rows v)) depth u s := by
  induction depth generalizing u s with
  | zero => rfl
  | succ depth ih =>
    by_cases hu : u ∈ s.visited <;> simp [rrVisit, DFS.visit, hu, ih]

private theorem visit_budget (w : V) (depth : ℕ) (u : V) (s : DFS.State V)
    (f : DFS.State V → OracleComp (Reply G) (DFS.State V))
    (hf : ∀ t, s.visited ⊆ t.visited →
      IsCostBounded (fun v => if v = w then 1 else 0) (f t)
        (if w ∈ t.visited then 0 else 1)) :
    IsCostBounded (fun v => if v = w then 1 else 0) (rrVisit G depth u s >>= f)
      (if w ∈ s.visited then 0 else 1) := by
  induction depth generalizing u s f with
  | zero => simpa [rrVisit] using hf s (Subset.refl _)
  | succ depth ih =>
    by_cases hu : u ∈ s.visited
    · simpa [rrVisit, hu] using hf s (Subset.refl _)
    let finish (t : DFS.State V) := f ⟨t.visited, u :: t.finished⟩
    have row (l : List V) (t : DFS.State V) (ht : s.visited ⊆ t.visited) :
        IsCostBounded (fun v => if v = w then 1 else 0)
          (l.foldlM (fun t v => rrVisit G depth v t) t >>= finish)
          (if w ∈ t.visited then 0 else 1) := by
      induction l generalizing t with
      | nil => simpa [finish] using hf ⟨t.visited, u :: t.finished⟩ ht
      | cons v l il =>
        rw [List.foldlM_cons, bind_assoc]
        exact ih _ _ _ fun t' ht' => il t' (ht.trans ht')
    simp only [rrVisit, hu, ↓reduceIte, bind_assoc, pure_bind]
    have hcost : (if w ∈ s.visited then 0 else 1) =
        (if w ∈ insert u s.visited then 0 else 1) + (if u = w then 1 else 0) := by
      by_cases h : u = w
      · subst w; simp [hu]
      · simp [h, Ne.symm h]
    rw [hcost]
    exact .liftBind u _ _ fun r => row (liveRow G u r) _ (subset_insert _ _)

private theorem visit_cost {σ : Type} (incoming : V → List V)
    (oracle : (v : V) → StateT σ PMF (Reply G v)) (depth : ℕ) (u : V) (s : DFS.State V)
    {a b : σ} {l r : Transcript (Reply G)} {t : DFS.State V}
    (h : (t, b, r) ∈ ((interpret (withTranscript oracle) (rrVisit G depth u s)).run
      (a, l)).support) :
    (r.map fun e => (rrRow incoming e.1).length).sum + rrCost incoming s.visited =
      (l.map fun e => (rrRow incoming e.1).length).sum + rrCost incoming t.visited := by
  induction depth generalizing u s a b l r t with
  | zero =>
    supp_cases h [rrVisit, run_interpret_pure]
    rfl
  | succ depth ih =>
    by_cases hu : u ∈ s.visited
    · supp_cases h [rrVisit, hu, run_interpret_pure]
      rfl
    have row (xs : List V) (p q : DFS.State V) (x y : σ)
        (i j : Transcript (Reply G))
        (hr : (q, y, j) ∈ ((interpret (withTranscript oracle)
          (xs.foldlM (fun t v => rrVisit G depth v t) p)).run (x, i)).support) :
        (j.map fun e => (rrRow incoming e.1).length).sum + rrCost incoming p.visited =
          (i.map fun e => (rrRow incoming e.1).length).sum + rrCost incoming q.visited := by
      induction xs generalizing p x i with
      | nil =>
        supp_cases hr [List.foldlM_nil, run_interpret_pure]
        rfl
      | cons v xs rest =>
        supp_cases hr [List.foldlM_cons, run_interpret_bind] with
          ⟨⟨mid, z, seen⟩, hvisit, htail⟩
        have hv := ih _ _ hvisit
        have ht := rest mid z seen htail
        omega
    supp_cases h [rrVisit, hu, run_interpret_bind, run_interpret_query, run_interpret_pure] with
      ⟨⟨ans, w, log⟩, hfirst, ⟨mid, z, seen⟩, hrow, rfl, heq⟩
    cases heq
    supp_cases hfirst [withTranscript] with ⟨⟨reply, next⟩, -, rfl, rfl, rfl⟩
    have hr := row _ _ _ _ _ _ _ hrow
    simp only [List.map_cons, List.sum_cons, rrCost, sum_insert hu] at hr ⊢
    omega

variable [Nonempty V]

/-- Sample a uniform root and open only the triggering rows reached by the search. -/
@[expose] noncomputable def rrDraw : ProbOracleComp (Reply G) (Finset V) := do
  let u ← ProbOracleComp.sample (ProbComp.uniform V)
  let s ← liftRight (rrVisit G (Fintype.card V) u ⟨∅, []⟩)
  return s.visited

/-- On every supported run, the sum of the padded row lengths charged to the actual
requests equals the RIS cost of the returned set. For exact, duplicate-free
lists this charges each request by the padded indegree. This does not bound machine time. -/
theorem cost_rrDraw {σ : Type} (incoming : V → List V)
    (oracle : (v : V) → StateT σ PMF (Reply G v)) {a b : σ}
    {r : Transcript (Reply G)} {R : Finset V}
    (h : (R, b, r) ∈ (ProbOracleComp.runWith (withTranscript oracle) (rrDraw G) (a, [])).support) :
    (r.map fun e => (rrRow incoming e.1).length).sum = rrCost incoming R := by
  rw [rrDraw, ProbOracleComp.runWith_sample_bind] at h
  supp_cases h [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_liftRight] with
    ⟨u, ⟨s, x, log⟩, hvisit, rfl, heq⟩
  cases heq
  rw [runWith_eq_run_interpret] at hvisit
  simpa [rrCost] using visit_cost G incoming oracle _ _ _ hvisit

variable {G} (M : TriggeringModel G)

/-- Private uniform choices and fresh independent triggering responses. -/
@[expose] noncomputable def rrHandler :
    (q : ℕ ⊕ V) → PMF (probOracleSpec (Reply G) q) :=
  sumHandler ProbComp.unifOracle M.trigger

/-- Lazy sampling of each row on first visit realizes the reverse reachability law. -/
theorem evalWith_rrDraw : evalWith M.rrHandler (rrDraw G) = M.rrLaw := by
  have hb (u w : V) :
      IsCostBounded (fun v => if v = w then 1 else 0)
        (rrVisit G (Fintype.card V) u ⟨∅, []⟩) 1 := by
    simpa using visit_budget G w (Fintype.card V) u ⟨∅, []⟩ pure (fun t _ => .pure t _)
  simp only [rrDraw, rrHandler, evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbComp.eval_uniform, evalWith_sumHandler_liftRight, evalWith_pure,
    evalWith_eq_pi_map_of_isCostBounded M.trigger _ (hb _), PMF.bind_map,
    Function.comp_def, evalPure_rrVisit]
  simp only [rrLaw, liveGraphLaw, PMF.bind_map, Function.comp_def]
  pmf_swap with rows u
  apply congrArg PMF.pure
  let adj (v : V) := liveRow G v (rows v)
  change (DFS.dfs adj (Fintype.card V) [u]).visited = _
  have hadj : DFS.Edge adj = (graph rows).reverse.Adj := by
    funext v w
    exact propext (mem_liveRow G v w (rows v))
  ext v
  rw [DFS.mem_dfs_visited_iff le_rfl, hadj, mem_liveReachableFrom]
  simp

end Cslib.GameTheory.Network.TriggeringModel
